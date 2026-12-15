module

public import Mathlib.Data.Nat.Bits

/-!
# Finite values

Encode a queue payload as one natural number with a high sentinel bit.
The sentinel distinguishes arbitrary strings including trailing zeros
and the empty string. The encoding adds just one bit.
-/

@[expose] public section

namespace CommonTwoQueueImpl

abbrev Bits := List Bool

namespace Binary

def number (v : Bits) := v.foldr Nat.bit 1

theorem number_ne_zero (v : Bits) : number v ≠ 0 := by
  induction v with
  | nil => exact Nat.one_ne_zero
  | cons b _ ih => exact Nat.bit_ne_zero b ih

theorem bits_number (v : Bits) : (number v).bits = v ++ [true] := by
  induction v with
  | nil => exact Nat.one_bits
  | cons b s ih =>
    change (Nat.bit b (number s)).bits = _
    rw [Nat.bits_append_bit _ _ (fun h => False.elim (number_ne_zero s h)), ih]
    rfl

theorem recover (v : Bits) : (number v).bits.dropLast = v := by
  rw [bits_number]
  simp

theorem number_inj : Function.Injective number := Function.LeftInverse.injective
  (g := fun n : ℕ => n.bits.dropLast) recover

end Binary
end CommonTwoQueueImpl
