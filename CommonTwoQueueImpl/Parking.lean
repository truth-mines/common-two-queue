module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Find

/-!
# Insertion of a delayed request

A request specifies an interval of zero-based removal numbers. Replay the
published requests in order of enrollment. At each request occupy the least
free number in its interval, if one exists.

A newly published request can go anywhere in this replay. The occupied set
either stays unchanged or gains the first previously free number at or
above the new lower bound. The number gained can exceed the new upper
bound, because replay can displace an old request to a later number.

Consequently comparing the two sets suffices to allocate a unique number.
No thread needs to learn the order in which the other requests were posted.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

/-- A half-open interval of removal numbers. -/
structure Bid where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

namespace Parking

abbrev Slots := Finset ℕ

theorem exists_free (s : Slots) (l : ℕ) : ∃ r, l ≤ r ∧ r ∉ s := by
  by_cases h : s.Nonempty
  · refine ⟨l + s.max' h + 1, by omega, fun e => ?_⟩
    have := le_max' s _ e
    omega
  · exact ⟨l, le_rfl, fun e => h ⟨_, e⟩⟩

def free (s : Slots) (l : ℕ) : ℕ := Nat.find (exists_free s l)

theorem lower_le (s : Slots) (l : ℕ) : l ≤ free s l :=
  (Nat.find_spec (exists_free s l)).1

theorem unused (s : Slots) (l : ℕ) : free s l ∉ s :=
  (Nat.find_spec (exists_free s l)).2

variable {s t : Slots} {l r : ℕ}

theorem first (h : l ≤ r) (e : r ∉ s) : free s l ≤ r :=
  Nat.find_min' (exists_free s l) ⟨h, e⟩

theorem covered (a : l ≤ r) (b : r < free s l) : r ∈ s := by
  by_contra e
  exact b.not_ge (first a e)

def put (s : Slots) (b : Bid) : Slots :=
  if free s b.lower < b.upper then insert (free s b.lower) s else s

/-- Effect of an insertion observed after replaying some suffix. -/
def Delta (l : ℕ) (s t : Slots) : Prop :=
  t = s ∨ t = insert (free s l) s

theorem delta_put (s : Slots) (b : Bid) : Delta b.lower s (put s b) := by
  unfold put
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem Delta.subset (h : Delta l s t) : s ⊆ t := by
  rcases h with rfl | rfl
  · exact Subset.refl _
  · exact subset_insert _ _

theorem Delta.card (h : Delta l s t) : t.card ≤ s.card + 1 := by
  rcases h with rfl | rfl
  · exact Nat.le_succ _
  · exact (card_insert_of_notMem (unused _ _)).le

/-- Inserting a number distinct from the first free one leaves the latter free. -/
private theorem free_insert (ne : free s l ≠ r) : free (insert r s) l = free s l := by
  apply le_antisymm
  · exact first (lower_le _ _) (by simp [ne, unused])
  · apply first (lower_le _ _)
    exact fun h => unused (insert r s) l (mem_insert_of_mem h)

/-- When two searches meet, their next free numbers also coincide. -/
private theorem catch_up {k : ℕ} (e : free s l = free s k) :
    free (insert (free s l) s) l = free (insert (free s l) s) k := by
  have step (i : ℕ) (hi : free s i = free s l) :
      free s l < free (insert (free s l) s) i := by
    have a := lower_le (insert (free s l) s) i
    have b := unused (insert (free s l) s) i
    have le := first a (fun h => b (mem_insert_of_mem h))
    have ne : free (insert (free s l) s) i ≠ free s l :=
      fun x => b (mem_insert.mpr (Or.inl x))
    omega
  apply le_antisymm
  · exact first ((lower_le s l).trans (step k e.symm).le) (unused _ _)
  · exact first ((lower_le s k).trans (by rw [← e]; exact (step l rfl).le)) (unused _ _)

/-- The extra slot can propagate to the right, or disappear at a full
interval. This argument needs no order assumptions on interval endpoints. -/
theorem Delta.replay (h : Delta l s t) (b : Bid) : Delta l (put s b) (put t b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  by_cases eq : free s l = free s b.lower
  · have nxt := catch_up eq
    have le : free s l ≤ free (insert (free s l) s) b.lower := by
      rw [← nxt]
      exact first (lower_le _ _) (fun e => unused _ _ (mem_insert_of_mem e))
    unfold put
    rw [← eq, ← nxt]
    rw [← nxt] at le
    split
    · split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [ite_eq_right (by omega)]
      exact Or.inr rfl
  · unfold put
    rw [free_insert (Ne.symm eq)]
    split
    · right
      rw [free_insert eq, insert_comm]
    · exact Or.inr rfl

/-- The table is indexed by enrollment number, with a missing entry for
a private request whose second shared step has not occurred yet. -/
abbrev Table := ℕ → Option Bid

def occupied (p : Table) : ℕ → Slots
  | 0 => ∅
  | i + 1 =>
    let s := occupied p i
    match p i with
    | none => s
    | some b => put s b

theorem occupied_congr {p q : Table} {c : ℕ} (e : ∀ i < c, p i = q i) :
    occupied p c = occupied q c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [occupied, occupied, ih (fun i hi => e i (by omega)), e c (by omega)]

theorem insert_post {p q : Table} {i c : ℕ} {b : Bid}
    (lt : i < c) (before : p i = none) (after : q i = some b)
    (same : ∀ j, j ≠ i → p j = q j) :
    Delta b.lower (occupied p c) (occupied q c) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : c = i
    · subst c
      rw [occupied, occupied, before, after,
        occupied_congr (p := q) (q := p) (c := i) (fun j hj => (same j (by omega)).symm)]
      exact delta_put _ _
    · rw [occupied, occupied, same c e]
      have h := ih (by omega)
      cases q c with
      | none => exact h
      | some a => exact h.replay a

end Parking
end CommonTwoQueueImpl
