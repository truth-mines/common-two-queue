module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

/-!
# Allocating occurrences to removal numbers

This is the item selection step of the Common₂ queue problem
([OPODIS 2015, paper 31](https://doi.org/10.4230/LIPIcs.OPODIS.2015.31)).
An occurrence is a fresh natural number, even for equal payloads.

A caller with removal number r sees an unordered collection of prefixes of an
unknown list. It keeps all occurrences that agree with the position r on
membership in every visible prefix. On losing a test-and-set, it adds the
pools advertised for that occurrence. The winning caller must have advertised
its pool before competing. The loser needs neither the winner's identity nor
the order of the prefixes' publication.

The progress argument uses a partial matching. Each lost test supplies a
distinct representative in the current pool, in addition to the caller's
own representative. All these witnesses are for the proof only.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

abbrev Pool := Finset ℕ
abbrev Views := Finset Pool

/-- All occurrences consistent with a zero-based removal number. -/
def candidates (v : Views) (r : ℕ) : Pool :=
  (v.biUnion id).filter fun x => ∀ s ∈ v, x ∈ s ↔ r < s.card

/-- State local to a single removal. -/
structure Search where
  pool : Pool
  tried : Pool
  deriving DecidableEq

namespace Search

def start (v : Views) (r : ℕ) : Search := ⟨candidates v r, ∅⟩

/-- The fallback is unreachable on a valid search. -/
def next (s : Search) : ℕ :=
  if h : (s.pool \ s.tried).Nonempty then (s.pool \ s.tried).min' h else 0

def lose (s : Search) (p : Pool) : Search :=
  ⟨s.pool ∪ p, insert s.next s.tried⟩

/-- In the proof, 'win x y' means that the winner on x has hidden
representative y. The implementation uses only the fields of 'Search'. -/
structure Valid (win : ℕ → ℕ → Prop) (batch : Pool) (mine : ℕ) (s : Search) : Prop where
  contains : mine ∈ s.pool
  within : s.pool ⊆ batch
  lost : ∀ x ∈ s.tried, ∃ y ∈ s.pool, win x y

variable {win win' : ℕ → ℕ → Prop} {batch : Pool} {mine : ℕ} {s : Search}

/-- Both activation boundaries are visible. Intermediate prefixes may
also be visible and need not be the same at different callers. -/
theorem valid_start {v : Views} {lo hi : Pool} {r : ℕ}
    (l : lo ∈ v) (u : hi ∈ v) (a : lo.card ≤ r) (b : r < hi.card)
    (match_mem : ∀ t ∈ v, mine ∈ t ↔ r < t.card) :
    Valid win (hi \ lo) mine (start v r) := by
  refine ⟨?_, ?_, by simp [start]⟩
  · exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨hi, u, (match_mem hi u).mpr b⟩, match_mem⟩
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_sdiff.mpr ⟨(h hi u).mpr b, fun e => (Nat.not_lt.mpr a) ((h lo l).mp e)⟩

theorem Valid.extend (h : Valid win batch mine s)
    (g : ∀ x y, win x y → win' x y) : Valid win' batch mine s := by
  refine ⟨h.contains, h.within, fun x hx => ?_⟩
  obtain ⟨y, hy, w⟩ := h.lost x hx
  exact ⟨y, hy, g x y w⟩

/-- A failure makes the representative of the winner available for
future attempts. There is no requirement to identify it in the pool. -/
theorem Valid.lose (h : Valid win batch mine s) {p : Pool}
    (hp : p ⊆ batch) (w : ∃ y ∈ p, win s.next y) :
    Valid win batch mine (s.lose p) := by
  refine ⟨mem_union_left _ h.contains, union_subset h.within hp, fun x hx => ?_⟩
  rcases mem_insert.mp hx with rfl | old
  · obtain ⟨y, hy, hw⟩ := w
    exact ⟨y, mem_union_right _ hy, hw⟩
  · obtain ⟨y, hy, hw⟩ := h.lost x old
    exact ⟨y, mem_union_left _ hy, hw⟩

/-- A process that has not won has more candidates than failed probes. -/
theorem Valid.more (h : Valid win batch mine s)
    (once : ∀ x z y, win x y → win z y → x = z)
    (pending : ∀ x, ¬ win x mine) :
    s.tried.card < s.pool.card := by
  choose! f hf hw using h.lost
  have maps : Set.MapsTo f (↑s.tried) (↑(s.pool.erase mine)) := by
    intro x hx
    refine mem_erase.mpr ⟨?_, hf x hx⟩
    exact fun e => pending x (e ▸ hw x hx)
  have inj : Set.InjOn f (↑s.tried) := by
    intro x hx z hz e
    exact once x z (f z) (e ▸ hw x hx) (hw z hz)
  exact lt_of_le_of_lt (card_le_card_of_injOn f maps inj)
    (card_erase_lt_of_mem h.contains)

theorem Valid.next_mem (h : Valid win batch mine s)
    (once : ∀ x z y, win x y → win z y → x = z)
    (pending : ∀ x, ¬ win x mine) :
    s.next ∈ s.pool ∧ s.next ∉ s.tried := by
  have hn : (s.pool \ s.tried).Nonempty := by
    by_contra he
    have le : s.pool ⊆ s.tried := fun x hx =>
      by_contra fun nx => he ⟨x, mem_sdiff.mpr ⟨hx, nx⟩⟩
    exact (h.more once pending).not_ge (card_le_card le)
  rw [next, dite_eq_left hn]
  exact mem_sdiff.mp (min'_mem _ hn)

/-- The decreasing measure uses a fixed bound even if losses expand the pool. -/
theorem Valid.decrease (h : Valid win batch mine s)
    (once : ∀ x z y, win x y → win z y → x = z)
    (pending : ∀ x, ¬ win x mine) {fuel : ℕ} (bound : batch.card ≤ fuel) (p : Pool) :
    fuel - (s.lose p).tried.card < fuel - s.tried.card := by
  have lt := lt_of_lt_of_le (h.more once pending) ((card_le_card h.within).trans bound)
  simp only [Search.lose, card_insert_of_notMem (h.next_mem once pending).2]
  omega

end Search
end CommonTwoQueueImpl
