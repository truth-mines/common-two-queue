module

public import CommonTwoQueueImpl.Effective.Sets
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Bounded operations on representations

The log and its clients project individual records, perform bounded
logical tests, and combine finite pools. All are primitive recursive
with parameters.
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

variable {α β X : Type} [Primcodable α] [DecidableEq α] [Primcodable X]
  {s : X → Finset α}

theorem nonempty : PrimrecPred (fun s : Finset α => s.Nonempty) :=
  (nat_lt.comp (const 0) card).of_eq fun _ => Finset.card_pos

theorem allMem {r : X → α → Prop} (hs : Primrec s) (hr : PrimrecRel r) :
    PrimrecPred (fun x => ∀ a ∈ s x, r x a) :=
  (hr.swap.forall_mem_list.comp (elements.comp hs) Primrec.id).of_eq fun _ =>
    by simp [Function.swap]

theorem someMem {r : X → α → Prop} (hs : Primrec s) (hr : PrimrecRel r) :
    PrimrecPred (fun x => ∃ a ∈ s x, r x a) :=
  (hr.swap.exists_mem_list.comp (elements.comp hs) Primrec.id).of_eq fun _ =>
    by simp [Function.swap]

theorem filter {r : X → α → Prop} [DecidableRel r] (hs : Primrec s) (hr : PrimrecRel r) :
    Primrec (fun x => (s x).filter (r x)) := by
  let : DecidableRel (Function.swap r) := fun b a => inferInstanceAs (Decidable (r a b))
  apply (toSet.comp (hr.swap.listFilter.comp (elements.comp hs) Primrec.id)).of_eq
  intro x
  ext
  simp [Function.swap]

theorem erase : Primrec₂ (fun (s : Finset α) (a : α) => s.erase a) := by
  apply Primrec₂.mk
  apply (filter fst (Primrec.eq.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left)).not).of_eq
  intro x
  ext a
  simp [and_comm]

theorem diff : Primrec₂ ((· \ ·) : Finset α → Finset α → Finset α) := by
  apply Primrec₂.mk
  apply (filter fst (mem.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left)).not).of_eq
  exact fun _ => (Finset.sdiff_eq_filter _ _).symm

theorem sup {f : X → α → ℕ} (hs : Primrec s) (hf : Primrec₂ f) :
    Primrec fun x => (s x).sup (f x) := by
  apply (list_foldr (elements.comp hs) (const 0) (nat_max.comp₂
    (hf.comp₂ Primrec₂.left (fst.comp₂ Primrec₂.right)) (snd.comp₂ Primrec₂.right))).of_eq
  intro x
  conv => rhs; rw [← listing_toFinset (s x)]
  induction listing (s x) with
  | nil => simp
  | cons a l ih => simp [Finset.sup_insert, ih]

variable [Primcodable β] [DecidableEq β]

theorem image {f : X → α → β} (hs : Primrec s) (hf : Primrec₂ f) :
    Primrec fun x => (s x).image (f x) := by
  apply (toSet.comp (list_map (elements.comp hs) hf)).of_eq
  intro x
  ext
  simp

theorem combine {f : X → α → Finset β} (hs : Primrec s) (hf : Primrec₂ f) :
    Primrec fun x => (s x).biUnion (f x) := by
  apply (toSet.comp (list_flatMap (elements.comp hs) (elements.comp₂ hf))).of_eq
  intro x
  ext
  simp

theorem minimum [LinearOrder α] (le : PrimrecRel ((· ≤ ·) : α → α → Prop)) :
    Primrec fun s : Finset α => if h : s.Nonempty then some (s.min' h) else none := by
  apply (list_head?.comp (sort le)).of_eq
  intro s
  split
  · next h =>
    have pos := Finset.card_pos.mpr h
    have lt : 0 < (s.sort (· ≤ ·)).length := by simpa
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem lt, Finset.sorted_zero_eq_min']
  · next h =>
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

end CommonTwoQueueImpl.Effective
