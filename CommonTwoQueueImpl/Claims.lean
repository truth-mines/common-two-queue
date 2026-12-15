module

public import CommonTwoQueueImpl.Allocation

/-!
# Shared state of the item allocation algorithm

For each item there is one test-and-set and one advertisement register per
process. A process accumulates the union of its advertisements for an item
in its own register. Processes are sequential, so the writer may keep a local
copy of its last write. Only the occupied bit of 'owner' is visible to the
code. The two numbers in a nonempty entry identify the process and a hidden
representative, for the proof.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

/-- Batches are labelled by their members. Only the consistency of
intersecting labels is needed, including on partial finite executions. -/
def Consistent (batch : ℕ → Pool) : Prop :=
  ∀ x y, y ∈ batch x → batch y = batch x

structure Board (n : ℕ) where
  ad : ℕ → Fin n → Pool
  owner : ℕ → Option (Fin n × ℕ)

namespace Board

variable {n : ℕ}

def init : Board n := ⟨fun _ _ => ∅, fun _ => none⟩

def won (b : Board n) (x y : ℕ) : Prop := ∃ i, b.owner x = some (i, y)

def pending (b : Board n) (y : ℕ) : Prop := ∀ x, ¬ b.won x y

def announce (b : Board n) (x : ℕ) (i : Fin n) (u : Pool) : Board n :=
  { b with ad := fun z j => if z = x ∧ j = i then b.ad x i ∪ u else b.ad z j }

def claim (b : Board n) (x : ℕ) (i : Fin n) (y : ℕ) : Board n :=
  { b with owner := fun z => if z = x then some (i, y) else b.owner z }

structure Valid (batch : ℕ → Pool) (b : Board n) : Prop where
  confined : ∀ x i, b.ad x i ⊆ batch x
  posted : ∀ x i y, b.owner x = some (i, y) → y ∈ b.ad x i
  once : ∀ x z y, b.won x y → b.won z y → x = z

/-- What a paused caller may rely on, across an arbitrary number of
interleaved steps by others. -/
structure Extends (b' b : Board n) : Prop where
  grows : ∀ x i, b.ad x i ⊆ b'.ad x i
  keeps : ∀ x i y, b.owner x = some (i, y) → b'.owner x = some (i, y)

variable {batch : ℕ → Pool} {b b' : Board n} {x y : ℕ} {u : Pool} {i : Fin n}

theorem init_valid : Valid batch (init : Board n) := by
  constructor <;> simp [init, won]

theorem Extends.refl (c : Board n) : c.Extends c :=
  ⟨fun _ _ => Subset.refl _, fun _ _ _ a => a⟩

theorem Extends.won (h : b'.Extends b) (w : b.won x y) : b'.won x y := by
  obtain ⟨j, a⟩ := w
  exact ⟨j, h.keeps x j y a⟩

theorem announce_extends : (b.announce x i u).Extends b := by
  refine ⟨fun z j => ?_, fun _ _ _ a => a⟩
  simp only [announce]
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact subset_union_left
  · exact Subset.refl _

theorem mem_announce (hy : y ∈ u) : y ∈ (b.announce x i u).ad x i := by
  simp [announce, hy]

theorem Valid.announce (h : Valid batch b) (hu : u ⊆ batch x) :
    Valid batch (b.announce x i u) := by
  refine ⟨fun z j => ?_, fun z j r a =>
    (announce_extends.grows z j) (h.posted z j r a), h.once⟩
  simp only [Board.announce]
  split
  · next e =>
      obtain ⟨rfl, rfl⟩ := e
      exact union_subset (h.confined _ _) hu
  · exact h.confined z j

theorem claim_extends (a : b.owner x = none) : (b.claim x i y).Extends b := by
  refine ⟨fun _ _ => Subset.refl _, fun z j r e => ?_⟩
  have ne : z ≠ x := by rintro rfl; simp [a] at e
  simpa [claim, ne] using e

theorem won_claim_iff {z r : ℕ} (a : b.owner x = none) :
    (b.claim x i y).won z r ↔ (z = x ∧ r = y) ∨ b.won z r := by
  by_cases eq : z = x
  · subst z
    simp [won, claim, a, eq_comm]
  · simp [won, claim, eq]

theorem claim_pending {r : ℕ} (a : b.owner x = none) (hr : b.pending r)
    (ne : r ≠ y) : (b.claim x i y).pending r := by
  intro z w
  rcases (won_claim_iff a).mp w with h | h
  · exact ne h.2
  · exact hr z h

theorem Valid.claim (h : Valid batch b) (a : b.owner x = none)
    (hy : y ∈ b.ad x i) (hp : b.pending y) : Valid batch (b.claim x i y) := by
  refine ⟨h.confined, fun z j r e => ?_, fun z t r hz ht => ?_⟩
  · by_cases eq : z = x
    · subst z
      simp [Board.claim] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hy
    · exact h.posted z j r (by simpa [Board.claim, eq] using e)
  · rcases (won_claim_iff a).mp hz with ⟨rfl, rfl⟩ | wz
    · rcases (won_claim_iff a).mp ht with ⟨e, _⟩ | wt
      · exact e.symm
      · exact False.elim (hp t wt)
    · rcases (won_claim_iff a).mp ht with ⟨_, rfl⟩ | wt
      · exact False.elim (hp z wz)
      · exact h.once z t r wz wt

end Board
end CommonTwoQueueImpl
