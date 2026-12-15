module

public import CommonTwoQueueImpl.Program

/-!
# Atomic steps

The only physical commands are an ordinary read, an ordinary write,
and an unconditional test-and-set returning the previous bit. The proof
uses separate address spaces. The clock may also advance without a
hardware action, for example on a new invocation.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

structure Device (Q R M : Type) where
  init : M
  action : M → Q → M × R

/-- State at time t is just before step t. Outside the finite set of
hardware steps the memory remains constant. -/
structure Trace {Q R M : Type} (D : Device Q R M) (S : Finset ℕ) (T : Tape Q R) where
  state : ℕ → M
  initial : state 0 = D.init
  act : ∀ t ∈ S, D.action (state t) (T.query t) = (state (t + 1), T.reply t)
  idle : ∀ t ∉ S, state (t + 1) = state t

namespace RAM

inductive Op (L K V : Type) where
  | read (address : L)
  | write (address : L) (word : V)
  | test (index : K)
  deriving DecidableEq

structure Memory (L K V : Type) where
  reg : L → V
  bit : K → Bool

variable {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V]

def hardware : Device (Op L K V) (V × Bool) (Memory L K V) where
  init := ⟨fun _ => default, fun _ => false⟩
  action m
    | .read r => (m, m.reg r, false)
    | .write r v => ({m with reg := Function.update m.reg r v}, default, false)
    | .test k => ({m with bit := Function.update m.bit k true}, default, m.bit k)

abbrev Run (S : Finset ℕ) (T : Tape (Op L K V) (V × Bool)) := Trace hardware S T

variable {S : Finset ℕ} {T : Tape (Op L K V) (V × Bool)} (m : Run S T)

theorem read_eq {t : ℕ} {r : L} (ht : t ∈ S) (q : T.query t = .read r) :
    (T.reply t).1 = (m.state t).reg r := by
  have h := m.act _ ht
  rw [q] at h
  exact congrArg Prod.fst (Prod.mk.inj h).2.symm

theorem write_eq {t : ℕ} {r : L} {v : V} (ht : t ∈ S) (q : T.query t = .write r v) :
    (m.state (t + 1)).reg r = v := by
  have h := m.act _ ht
  rw [q] at h
  rw [← (Prod.mk.inj h).1]
  exact Function.update_self _ _ _

theorem test_eq {t : ℕ} {k : K} (ht : t ∈ S) (q : T.query t = .test k) :
    (T.reply t).2 = (m.state t).bit k ∧ (m.state (t + 1)).bit k = true := by
  have h := m.act _ ht
  rw [q] at h
  refine ⟨congrArg Prod.snd (Prod.mk.inj h).2.symm, ?_⟩
  rw [← (Prod.mk.inj h).1]
  exact Function.update_self _ _ _

theorem unchanged {t : ℕ} {r : L} (h : t ∈ S → ∀ v, T.query t ≠ .write r v) :
    (m.state (t + 1)).reg r = (m.state t).reg r := by
  by_cases ht : t ∈ S
  · have a := m.act _ ht
    cases q : T.query t with
    | read l | test l =>
      rw [q] at a
      rw [← (Prod.mk.inj a).1]
    | write l v =>
      have ne : r ≠ l := fun e => h ht v (e.symm ▸ q)
      rw [q] at a
      rw [← (Prod.mk.inj a).1]
      exact Function.update_of_ne ne _ _
  · rw [m.idle _ ht]

theorem constant {l u : ℕ} {r : L} (le : l ≤ u)
    (h : ∀ t ∈ S, l ≤ t → t < u → ∀ v, T.query t ≠ .write r v) :
    (m.state u).reg r = (m.state l).reg r := by
  induction u, le using Nat.le_induction with
  | base => rfl
  | succ u lu ih =>
    rw [unchanged m (fun ht => h _ ht lu (Nat.lt_succ_self _))]
    exact ih fun t ht lt tu => h t ht lt (Nat.lt_succ_of_lt tu)

/-- A read of any noninitial value must have a source write. -/
theorem source (r : L) (t : ℕ) :
    (m.state t).reg r = default ∨
    ∃ u ∈ S, u < t ∧ T.query u = .write r ((m.state t).reg r) := by
  induction t with
  | zero => rw [m.initial]; exact .inl rfl
  | succ t ih =>
    by_cases h : ∃ v, t ∈ S ∧ T.query t = .write r v
    · obtain ⟨v, ht, q⟩ := h
      rw [write_eq m ht q]
      exact .inr ⟨t, ht, Nat.lt_succ_self _, q⟩
    · rw [unchanged m (fun ht v hv => h ⟨v, ht, hv⟩)]
      exact ih.imp_right fun ⟨u, hu, lt, q⟩ => ⟨_, hu, Nat.lt_succ_of_lt lt, q⟩

/-- The state after a write is permanent if every later store to that
address writes the same value. -/
theorem persistent {l u : ℕ} {r : L} {v : V} (hl : l ∈ S)
    (q : T.query l = .write r v) (lt : l < u)
    (same : ∀ t ∈ S, l < t → t < u → ∀ w, T.query t = .write r w → w = v) :
    (m.state u).reg r = v := by
  induction u, lt using Nat.le_induction with
  | base => exact write_eq m hl q
  | succ t lt ih =>
    by_cases h : ∃ w, t ∈ S ∧ T.query t = .write r w
    · obtain ⟨w, ht, hw⟩ := h
      exact (write_eq m ht hw).trans (same t ht lt (Nat.lt_succ_self _) w hw)
    · rw [unchanged m (fun ht w hw => h ⟨w, ht, hw⟩)]
      exact ih fun u hu lu ut => same u hu lu (Nat.lt_succ_of_lt ut)

theorem bit_iff (k : K) (t : ℕ) :
    (m.state t).bit k = true ↔ ∃ u ∈ S, u < t ∧ T.query u = .test k := by
  induction t with
  | zero => simp [m.initial, hardware]
  | succ t ih =>
    by_cases h : t ∈ S ∧ T.query t = .test k
    · rw [(test_eq m h.1 h.2).2]
      exact iff_of_true rfl ⟨t, h.1, Nat.lt_succ_self _, h.2⟩
    have e : (m.state (t + 1)).bit k = (m.state t).bit k := by
      by_cases ht : t ∈ S
      · have a := m.act _ ht
        cases q : T.query t with
        | read r | write r v =>
          rw [q] at a
          rw [← (Prod.mk.inj a).1]
        | test l =>
          have ne : k ≠ l := fun e => h ⟨ht, e.symm ▸ q⟩
          rw [q] at a
          rw [← (Prod.mk.inj a).1]
          exact Function.update_of_ne ne _ _
      · rw [m.idle _ ht]
    rw [e, ih]
    constructor
    · rintro ⟨u, hu, lt, q⟩
      exact ⟨u, hu, Nat.lt_succ_of_lt lt, q⟩
    · rintro ⟨u, hu, lt, q⟩
      exact ⟨u, hu, lt_of_le_of_ne (Nat.le_of_lt_succ lt)
        (by rintro rfl; exact h ⟨hu, q⟩), q⟩

end RAM
end CommonTwoQueueImpl
