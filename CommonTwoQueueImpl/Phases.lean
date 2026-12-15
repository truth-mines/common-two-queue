module

public import CommonTwoQueueImpl.Events

/-!
# Invocation and return boundaries

A thread's phase is twice its serial number plus one if busy. It
advances exactly once on invocation and once on response. In particular
a busy thread cannot be replaced by a newly invoked operation.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

variable {Q R M : Type} {n : ℕ} {a : Execution n Q R M}
  {l t u : ℕ} {j : Job n} {x : Request} {y : Answer} {q : Q} {r : R}

theorem phase_start (h : a.event t = .start j x) :
    a.phase t j.1 = 2 * j.2 ∧ a.phase (t + 1) j.1 = 2 * j.2 + 1 := by
  obtain ⟨p, f⟩ := started h
  simp [phase, p, f, Thread.phase]

theorem phase_finish (h : a.event t = .finish j y) :
    a.phase t j.1 = 2 * j.2 + 1 ∧ a.phase (t + 1) j.1 = 2 * j.2 + 2 := by
  obtain ⟨⟨_, _, p, _⟩, f⟩ := finished h
  simp [phase, p, f, Thread.phase, Nat.mul_add]

theorem phase_use (h : a.event t = .use j q r) :
    a.phase t j.1 = 2 * j.2 + 1 ∧ a.phase (t + 1) j.1 = 2 * j.2 + 1 := by
  obtain ⟨⟨_, _, p, _, f⟩, _⟩ := used h
  simp [phase, p, f, Thread.phase]

theorem phase_step (a : Execution n Q R M) (i : Fin n) (t : ℕ) :
    a.phase (t + 1) i = a.phase t i ∨
    a.phase (t + 1) i = a.phase t i + 1 ∧
      ((∃ k x, a.phase t i = 2 * k ∧ a.event t = .start (i, k) x) ∨
       (∃ k y, a.phase t i = 2 * k + 1 ∧ a.event t = .finish (i, k) y)) := by
  by_cases same : a.localAt (t + 1) i = a.localAt t i
  · exact .inl (congrArg Thread.phase same)
  cases eq : a.event t with
  | idle => exact False.elim (same (unchanged i (by rw [eq]; trivial)))
  | start j x =>
    have e : i = j.1 := by_contra fun ne => same (unchanged i (by rw [eq]; exact ne))
    subst i
    obtain ⟨p, f⟩ := phase_start eq
    exact .inr ⟨by omega, .inl ⟨j.2, x, p, rfl⟩⟩
  | finish j y =>
    have e : i = j.1 := by_contra fun ne => same (unchanged i (by rw [eq]; exact ne))
    subst i
    obtain ⟨p, f⟩ := phase_finish eq
    exact .inr ⟨by omega, .inr ⟨j.2, y, p, rfl⟩⟩
  | use j q r =>
    have e : i = j.1 := by_contra fun ne => same (unchanged i (by rw [eq]; exact ne))
    subst i
    obtain ⟨p, f⟩ := phase_use eq
    exact .inl (f.trans p.symm)

theorem phase_mono (a : Execution n Q R M) (i : Fin n) : Monotone (fun t => a.phase t i) := by
  intro l t le
  induction t, le using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rcases a.phase_step i t with eq | ⟨eq, _⟩
    · exact ih.trans_eq eq.symm
    · exact ih.trans ((Nat.le_succ _).trans_eq eq.symm)

theorem phase_before {i : Fin n} (lt : a.phase l i < a.phase u i) : l < u :=
  lt_of_not_ge fun le => lt.not_ge (a.phase_mono i le)

private theorem boundary {i : Fin n} {v : ℕ} (h : v < a.phase t i) :
    ∃ k < t, a.phase k i = v ∧ a.phase (k + 1) i = v + 1 := by
  induction t with
  | zero => exact False.elim (Nat.not_lt_zero v h)
  | succ t ih =>
    by_cases small : v < a.phase t i
    · obtain ⟨k, lt, p, q⟩ := ih small
      exact ⟨_, Nat.lt_succ_of_lt lt, p, q⟩
    rcases a.phase_step i t with e | ⟨e, _⟩
    · omega
    · exact ⟨t, Nat.lt_succ_self _, by omega, by omega⟩

theorem invocation (h : 2 * j.2 < a.phase t j.1) :
    ∃ k < t, ∃ x, a.event k = .start j x := by
  obtain ⟨b, lt, p, f⟩ := boundary h
  rcases a.phase_step j.1 b with e | ⟨_, ⟨i, x, s, g⟩ | ⟨i, y, s, g⟩⟩
  · omega
  · have eq : i = j.2 := by omega
    subst i
    exact ⟨b, lt, x, g⟩
  · omega

theorem start_unique {x' : Request} (h : a.event t = .start j x)
    (g : a.event u = .start j x') : t = u ∧ x = x' := by
  obtain ⟨p, f⟩ := phase_start h
  obtain ⟨q, r⟩ := phase_start g
  have lu : u < t + 1 := phase_before (by rw [q, f]; omega)
  have ul : t < u + 1 := phase_before (by rw [p, r]; omega)
  obtain rfl : t = u := by omega
  rw [h] at g
  exact ⟨rfl, (Event.start.inj g).2⟩

theorem finish_unique {y' : Answer} (h : a.event t = .finish j y)
    (g : a.event u = .finish j y') : t = u ∧ y = y' := by
  obtain ⟨p, f⟩ := phase_finish h
  obtain ⟨q, r⟩ := phase_finish g
  have lu : u < t + 1 := phase_before (by rw [q, f]; omega)
  have ul : t < u + 1 := phase_before (by rw [p, r]; omega)
  obtain rfl : t = u := by omega
  rw [h] at g
  exact ⟨rfl, (Event.finish.inj g).2⟩

theorem span (h : a.event l = .start j x) (g : a.event u = .finish j y) : l < u :=
  phase_before (by rw [(phase_start h).1, (phase_finish g).1]; omega)

end CommonTwoQueueImpl.Execution
