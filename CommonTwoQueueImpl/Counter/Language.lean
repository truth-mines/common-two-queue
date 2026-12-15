module

public import Mathlib.Computability.Primrec.List

/-!
# A finite language for the private computation

The counters in this section are local natural numbers, unrelated to
the shared registers. Each source term mentions only finitely many of
them. The two loops consume a counter or a bit of input at their head.
A loop body may modify the counter, so termination needs a proof.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

@[ext] structure Store where
  cell : ℕ → ℕ
  input : List Bool
  outRev : List Bool

namespace Store

def set (s : Store) (i a : ℕ) : Store := {s with cell := Function.update s.cell i a}

def inc (s : Store) (i : ℕ) : Store := s.set i (s.cell i + 1)

def dec (s : Store) (i : ℕ) : Store := s.set i (s.cell i - 1)

def send (s : Store) (b : Bool) : Store := {s with outRev := b :: s.outRev}

def drop (s : Store) : Store := {s with input := s.input.tail}

@[simp] theorem get_set (s : Store) (i a : ℕ) : (s.set i a).cell i = a := by
  simp [set]

@[simp] theorem get_other (s : Store) {i j : ℕ} (a : ℕ) (ne : j ≠ i) :
    (s.set i a).cell j = s.cell j := by simp [set, ne]

end Store

inductive Cmd where
  | skip
  | add (i : ℕ)
  | seq (p q : Cmd)
  | loop (i : ℕ) (p : Cmd)
  | branch (i : ℕ) (zero pos : Cmd)
  | scan (p : Bool → Cmd)
  | emit (b : Bool)

inductive Run : Cmd → Store → Store → Prop where
  | skip (s) : Run .skip s s
  | add (s i) : Run (.add i) s (s.inc i)
  | seq {s t u p q} : Run p s t → Run q t u → Run (.seq p q) s u
  | stop {s : Store} {i p} : s.cell i = 0 → Run (.loop i p) s s
  | more {s : Store} {t u i p} : s.cell i ≠ 0 → Run p (s.dec i) t →
      Run (.loop i p) t u → Run (.loop i p) s u
  | zero {s : Store} {t i p q} : s.cell i = 0 → Run p s t → Run (.branch i p q) s t
  | pos {s : Store} {t i p q} : s.cell i ≠ 0 → Run q s t → Run (.branch i p q) s t
  | eof {s : Store} {p} : s.input = [] → Run (.scan p) s s
  | bit {s : Store} {t u p b bs} : s.input = b :: bs → Run (p b) s.drop t →
      Run (.scan p) t u → Run (.scan p) s u
  | emit (s b) : Run (.emit b) s (s.send b)

/-- A computation in registers at and above d leaves the lower
registers and both streams alone. -/
structure Keeps (s t : Store) (d : ℕ) : Prop where
  below : ∀ i < d, t.cell i = s.cell i
  input : t.input = s.input
  output : t.outRev = s.outRev

namespace Keeps

variable {s t u : Store} {d e : ℕ}

theorem refl (s : Store) (d : ℕ) : Keeps s s d := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem trans (h : Keeps s t d) (k : Keeps t u d) : Keeps s u d :=
  ⟨fun i a => (k.below i a).trans (h.below i a),
    k.input.trans h.input, k.output.trans h.output⟩

theorem mono (h : Keeps s t d) (le : e ≤ d) : Keeps s t e :=
  ⟨fun i hi => h.below i (hi.trans_le le), h.input, h.output⟩

theorem set (s : Store) {i d : ℕ} (a : ℕ) (le : d ≤ i) : Keeps s (s.set i a) d :=
  ⟨fun _ h => Store.get_other _ _ (h.trans_le le).ne, rfl, rfl⟩

end Keeps

end CommonTwoQueueImpl.Counter
