module

public import CommonTwoQueueImpl.Freedom

/-!
# Completing any finite prefix

Keep the given schedule unchanged up to the cut. In the proof only,
follow it by round-robin ticks with no invocations. Every call from
the prefix then returns. Take the maximum of their finitely many return
times. The actual schedule, including one with crashes, is unrestricted.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

open Finset

variable {Q R M : Type} {n : ℕ} {a b : Execution n Q R M}
  {l t u : ℕ} {p : Protocol n Q R}

def Closed (a : Execution n Q R M) (l : ℕ) : Prop :=
  ∀ s < l, ∀ j x, a.event s = .start j x → ∃ t < l, ∃ y, a.event t = .finish j y

structure Extends (a b : Execution n Q R M) (l u : ℕ) : Prop where
  le : l ≤ u
  agree : ∀ t < l, a.event t = b.event t
  no_new : ∀ t, l ≤ t → t < u → ∀ j x, b.event t ≠ .start j x

def drain (a : Execution n Q R M) (l : ℕ) (h : 0 < n) : Execution n Q R M :=
  {a with schedule := fun t =>
    if t < l then a.schedule t else .tick ⟨t % n, Nat.mod_lt _ h⟩}

theorem drain_config (a : Execution n Q R M) (h : 0 < n) (le : t ≤ l) :
    (a.drain l h).config t = a.config t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have early : (a.drain l h).schedule t = a.schedule t := ite_eq_left le
    rw [config, config, ih (by omega), early]
    rfl

theorem drain_agrees (a : Execution n Q R M) (h : 0 < n) (lt : t < l) :
    a.event t = (a.drain l h).event t := by
  have early : (a.drain l h).schedule t = a.schedule t := ite_eq_left lt
  rw [event, event, a.drain_config h lt.le, early]
  rfl

theorem no_start (a : Execution n Q R M) (h : 0 < n) (le : l ≤ t)
    (j : Job n) (x : Request) : (a.drain l h).event t ≠ .start j x := by
  have tick : (a.drain l h).schedule t = .tick ⟨t % n, Nat.mod_lt _ h⟩ := ite_eq_right le.not_gt
  simp only [event, tick, System.issue]
  split
  · simp
  · split <;> simp

theorem drain_continues (a : Execution n Q R M) (l : ℕ) (h : 0 < n) (i : Fin n) :
    Continues (a.drain l h).schedule i := by
  intro m
  have le : m + l ≤ (m + l) * n := Nat.le_mul_of_pos_right _ h
  refine ⟨i.val + (m + l) * n, by omega, ?_⟩
  have late : ¬ i.val + (m + l) * n < l := by omega
  simp [drain, late, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

theorem completion (code : a.next = driver p) (h : 0 < n) (l : ℕ) :
    ∃ (b : Execution n Q R M) (u : ℕ), b.device = a.device ∧ b.next = a.next ∧
      Extends a b l u ∧ b.Closed u := by
  let b := a.drain l h
  have wf : b.WaitFree := wait_free (a := b) (p := p) code
  have bound : ∀ s, ∃ t, ∀ j x, b.event s = .start j x →
      ∃ y, b.event t = .finish j y := by
    intro s
    cases e : b.event s with
    | start j x =>
      obtain ⟨t, _, y, g⟩ := wf s j x e (a.drain_continues l h _)
      refine ⟨t, ?_⟩
      rintro i w eq
      cases eq
      exact ⟨y, g⟩
    | _ => exact ⟨0, fun _ _ e => by contradiction⟩
  choose time finish using bound
  let u := max l ((range l).sup time + 1)
  refine ⟨b, u, rfl, rfl, ⟨le_max_left _ _, fun _ lt => a.drain_agrees h lt,
    fun _ le _ => a.no_start h le⟩, ?_⟩
  intro s _ j x start
  have lt : s < l := lt_of_not_ge fun le => a.no_start h le _ _ start
  have le := Finset.le_sup (f := time) (mem_range.mpr lt)
  exact ⟨time s, (Nat.succ_le_succ le).trans (le_max_right _ _), finish s j x start⟩

end CommonTwoQueueImpl.Execution
