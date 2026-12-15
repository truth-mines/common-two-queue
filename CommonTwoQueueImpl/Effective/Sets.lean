module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Sort

/-!
# Effective finite sets

For the computability proof only, choose a canonical list representation
for each finite set. Normalizing a list by deduplication and insertion
sort is primitive recursive. This auxiliary representation does not
affect the wire format or the executable algorithm.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

variable {α β : Type} [Primcodable α]

/-- Code a retract using its normal forms. -/
@[instance_reducible] def retract (f : β → α) (g : α → β) (inv : ∀ b, g (f b) = b)
    (norm : Primrec fun a => f (g a)) : Primcodable β where
  toEncodable := Encodable.ofLeftInverse f g inv
  prim := by
    have pr := Primrec.encode_iff.mpr ((Primrec.option_map₁ norm).comp Primrec.decode)
    exact (Primrec.nat_iff.mp pr).of_eq fun n => by
      let := Encodable.ofLeftInverse f g inv
      change _ = Encodable.encode ((Encodable.decode (α := α) n).bind (some ∘ g))
      cases Encodable.decode (α := α) n <;> rfl

theorem project {f : β → α} {g : α → β} {inv : ∀ b, g (f b) = b}
    {norm : Primrec fun a => f (g a)} :
    letI := retract f g inv norm
    Primrec f :=
  letI := retract f g inv norm
  Primrec.encode_iff.mp Primrec.encode

theorem inject {f : β → α} {g : α → β} {inv : ∀ b, g (f b) = b}
    {norm : Primrec fun a => f (g a)} :
    letI := retract f g inv norm
    Primrec g :=
  letI := retract f g inv norm
  Primrec.encode_iff.mp ((Primrec.encode_iff (f := fun a => f (g a))).mpr norm)

open Primrec

theorem listMem [DecidableEq α] : PrimrecRel (fun (x : α) (l : List α) => x ∈ l) :=
  (nat_lt.comp₂ list_idxOf (list_length.comp₂ Primrec₂.right)).of_eq
    fun _ _ => List.idxOf_lt_length_iff

theorem dedup [DecidableEq α] : Primrec (@List.dedup α _) := by
  let step (u : α × List α × List α) :=
    if u.1 ∈ u.2.1 then u.2.2 else u.1 :: u.2.2
  have p : Primrec step := ite (listMem.comp fst (fst.comp snd)) (snd.comp snd)
    (list_cons.comp fst (snd.comp snd))
  apply (list_rec (@Primrec.id (List α) _) (const []) (p.comp₂ Primrec₂.right)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    refine (congrArg (fun t => step (a, l, t)) ih).trans ?_
    by_cases h : a ∈ l <;>
      simp [step, h, List.dedup_cons_of_mem, List.dedup_cons_of_notMem]

theorem orderedInsert {r : α → α → Prop} [DecidableRel r] (hr : PrimrecRel r) :
    Primrec₂ (List.orderedInsert r) := by
  let step (x : α) (u : α × List α × List α) :=
    if r x u.1 then x :: u.1 :: u.2.1 else u.1 :: u.2.2
  have p : Primrec₂ step := Primrec₂.mk <|
    ite (hr.comp fst (fst.comp snd))
      (list_cons.comp fst (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))
  apply Primrec₂.mk
  apply (list_rec (snd (α := α) (β := List α)) (list_cons.comp fst (const []))
    (p.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  rintro ⟨x, l⟩
  induction l with
  | nil => simp
  | cons b l ih =>
    refine (congrArg (fun t => step x (b, l, t)) ih).trans ?_
    exact (List.orderedInsert_cons r x b l).symm

theorem insertionSort {r : α → α → Prop} [DecidableRel r] (hr : PrimrecRel r) :
    Primrec (List.insertionSort r) := by
  apply (list_foldr (@Primrec.id (List α) _) (const [])
    (Primrec.comp₂ (Primrec₂.uncurry.mpr (orderedInsert hr)) Primrec₂.right)).of_eq
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    exact (congrArg (List.orderedInsert r a) ih).trans (List.insertionSort_cons r a l).symm

theorem sortList {r : α → α → Prop} [DecidableRel r] [IsTrans α r]
    [Std.Antisymm r] [Std.Total r] [DecidableEq α] (hr : PrimrecRel r) :
    Primrec (fun l : List α => l.toFinset.sort r) := by
  apply ((insertionSort hr).comp dedup).of_eq
  intro l
  rw [← Finset.sort_val, List.toFinset_val, Multiset.coe_sort, List.mergeSort_eq_insertionSort]

def listing (s : Finset α) : List α :=
  let : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  s.sort (· ≤ ·)

@[simp] theorem listing_toFinset [DecidableEq α] (s : Finset α) : (listing s).toFinset = s :=
  Finset.sort_toFinset _ _

@[simp] theorem mem_listing {s : Finset α} {x : α} : x ∈ listing s ↔ x ∈ s :=
  Finset.mem_sort _

@[simp] theorem length_listing (s : Finset α) : (listing s).length = s.card :=
  Finset.length_sort _

variable [DecidableEq α]

theorem normalize : Primrec fun l : List α => listing l.toFinset := by
  let : LinearOrder α := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  have cmp : PrimrecRel ((· ≤ ·) : α → α → Prop) :=
    nat_le.comp₂ (Primrec.encode.comp₂ Primrec₂.left) (Primrec.encode.comp₂ Primrec₂.right)
  exact sortList cmp

scoped instance finset : Primcodable (Finset α) :=
  retract listing List.toFinset listing_toFinset normalize

theorem elements : Primrec (listing (α := α)) :=
  project (inv := listing_toFinset) (norm := normalize)

theorem toSet : Primrec (List.toFinset (α := α)) :=
  inject (inv := listing_toFinset) (norm := normalize)

theorem sort {r : α → α → Prop} [DecidableRel r] [IsTrans α r]
    [Std.Antisymm r] [Std.Total r] (hr : PrimrecRel r) :
    Primrec (fun s : Finset α => s.sort r) :=
  ((sortList hr).comp elements).of_eq fun _ => by rw [listing_toFinset]

theorem card : Primrec (Finset.card (α := α)) :=
  (list_length.comp elements).of_eq length_listing

theorem mem : PrimrecRel (fun (x : α) (s : Finset α) => x ∈ s) :=
  (listMem.comp₂ Primrec₂.left (elements.comp₂ Primrec₂.right)).of_eq fun _ _ => mem_listing

theorem ins : Primrec₂ (fun (x : α) (s : Finset α) => insert x s) :=
  (toSet.comp₂ (list_cons.comp₂ Primrec₂.left (elements.comp₂ Primrec₂.right))).of_eq
    fun _ _ => by simp

theorem union : Primrec₂ ((· ∪ ·) : Finset α → Finset α → Finset α) :=
  (toSet.comp₂ (list_append.comp₂ (elements.comp₂ Primrec₂.left)
    (elements.comp₂ Primrec₂.right))).of_eq fun _ _ => by simp

end CommonTwoQueueImpl.Effective
