module

public import CommonTwoQueueImpl.Records
public import CommonTwoQueueImpl.Codec

/-!
# Queue records and register addresses on the wire

The shared cells contain no data other than finite sets of messages
and reports. Encode them as products, sums and finite sets. Use disjoint
numeric tags for the three kinds of register. Test-and-set bits have
their own address space.
-/

@[expose] public section

namespace CommonTwoQueueImpl

variable {n : ℕ}

namespace Message

abbrev Data (n : ℕ) :=
  ℕ ⊕ (ℕ × Pool) ⊕ Unit ⊕ (ℕ × ℕ × Pool) ⊕ (ℕ × Fin n × Pool) ⊕ ℕ ⊕ Unit

def pack : Message n → Data n
  | .put x => .inl x
  | .certify i u => .inr (.inl (i, u))
  | .enroll => .inr (.inr (.inl ()))
  | .post i g u => .inr (.inr (.inr (.inl (i, g, u))))
  | .offer x p u => .inr (.inr (.inr (.inr (.inl (x, p, u)))))
  | .test x => .inr (.inr (.inr (.inr (.inr (.inl x)))))
  | .read => .inr (.inr (.inr (.inr (.inr (.inr ())))))

def unpack : Data n → Message n
  | .inl x => .put x
  | .inr (.inl (i, u)) => .certify i u
  | .inr (.inr (.inl ())) => .enroll
  | .inr (.inr (.inr (.inl (i, g, u)))) => .post i g u
  | .inr (.inr (.inr (.inr (.inl (x, p, u))))) => .offer x p u
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .test x
  | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .read

instance : Codec (Message n) :=
  Codec.lift pack (fun d => some (unpack d)) (fun x => by cases x <;> rfl)

end Message

namespace Log

instance {M : Type} [DecidableEq M] [Codec M] : Codec (Cell n M) :=
  Codec.lift (fun c => (c.now, c.help, c.reports))
    (fun t => some ⟨t.1, t.2.1, t.2.2⟩) (fun _ => rfl)

def location : Address n → ℕ
  | .news i => Nat.pair 0 i.val
  | .level k => Nat.pair 1 k
  | .mark k l i => Nat.pair 2 (Nat.pair (Nat.pair k l) i.val)

theorem location_injective : Function.Injective (location (n := n)) := by
  intro x y
  cases x <;> cases y <;> simp [location, Nat.pair_eq_pair, Fin.ext_iff, and_assoc]

def index (k : Bit) : ℕ := Nat.pair k.1 k.2

theorem index_injective : Function.Injective index := by
  intro x y e
  exact Prod.ext (Nat.pair_eq_pair.mp e).1 (Nat.pair_eq_pair.mp e).2

end Log
end CommonTwoQueueImpl
