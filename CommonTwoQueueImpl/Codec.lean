module

public import CommonTwoQueueImpl.Binary
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex

/-!
# Self-delimiting binary data

A decoder returns a value and the remaining suffix. The round-trip
law holds with any suffix, making encodings compositional. Lists use
one marker per element and a final stop bit. Finite sets are serialized
in lexicographic order of the element codes.
-/

@[expose] public section

namespace CommonTwoQueueImpl

class Codec (α : Type) where
  emit : α → Bits
  read : Bits → Option (α × Bits)
  recover (x : α) (s : Bits) : read (emit x ++ s) = some (x, s)

namespace Codec

variable {α β : Type}

theorem injective [Codec α] : Function.Injective (emit (α := α)) := by
  intro x y eq
  have a := recover x []
  rw [eq, recover y] at a
  exact (Prod.mk.inj (Option.some.inj a)).1.symm

@[instance_reducible] def lift [Codec β] (pack : α → β) (unpack : β → Option α)
    (inv : ∀ x, unpack (pack x) = some x) : Codec α where
  emit x := emit (pack x)
  read s := do
    let (b, r) ← read s
    let x ← unpack b
    return (x, r)
  recover x s := by simp [recover, inv]

instance : Codec Unit where
  emit _ := []
  read s := some ((), s)
  recover x s := by cases x; rfl

instance : Codec Bool where
  emit x := [x]
  read
    | [] => none
    | x :: r => some (x, r)
  recover _ _ := rfl

instance [Codec α] [Codec β] : Codec (α × β) where
  emit x := emit x.1 ++ emit x.2
  read s := do
    let (a, u) ← read s
    let (b, r) ← read u
    return ((a, b), r)
  recover x s := by simp [recover]

instance [Codec α] [Codec β] : Codec (α ⊕ β) where
  emit
    | .inl a => false :: emit a
    | .inr b => true :: emit b
  read
    | [] => none
    | false :: s => (read s).map fun (a, t) => (.inl a, t)
    | true :: s => (read s).map fun (b, t) => (.inr b, t)
  recover x s := by cases x <;> simp [recover]

def putList [Codec α] : List α → Bits
  | [] => [false]
  | x :: xs => true :: (emit x ++ putList xs)

def getList [Codec α] : ℕ → Bits → Option (List α × Bits)
  | 0, _ | _, [] => none
  | _ + 1, false :: r => some ([], r)
  | k + 1, true :: s => do
    let (a, u) ← read s
    let (as, r) ← getList k u
    return (a :: as, r)

theorem list_length [Codec α] (xs : List α) : xs.length < (putList xs).length := by
  induction xs with
  | nil => simp [putList]
  | cons a xs ih => simp only [putList, List.length_cons, List.length_append]; omega

theorem list_recover [Codec α] (xs : List α) (s : Bits) {k : ℕ} (h : xs.length < k) :
    getList k (putList xs ++ s) = some (xs, s) := by
  induction xs generalizing k with
  | nil => cases k <;> simp_all [putList, getList]
  | cons a xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      have lt : xs.length < k := Nat.lt_of_succ_lt_succ h
      simp [putList, getList, recover, ih lt]

instance [Codec α] : Codec (List α) where
  emit := putList
  read s := getList s.length s
  recover x s := list_recover _ _ (by
    rw [List.length_append]
    exact (list_length x).trans_le (Nat.le_add_right _ _))

instance : Codec ℕ := lift Nat.bits (fun b => some (b.foldr Nat.bit 0)) (by
  intro n
  apply congrArg some
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n nz ih => rw [Nat.bits_append_bit n b nz, List.foldr_cons, ih])

instance {n : ℕ} : Codec (Fin n) :=
  lift Fin.val (fun k => if h : k < n then some ⟨k, h⟩ else none)
    (fun i => by simp [i.isLt])

instance [Codec α] [DecidableEq α] : Codec (Finset α) :=
  let : LinearOrder α := LinearOrder.lift' emit injective
  lift (fun s : Finset α => s.sort (· ≤ ·)) (fun l => some l.toFinset)
    (fun _ => by rw [Finset.sort_toFinset])

end Codec
end CommonTwoQueueImpl
