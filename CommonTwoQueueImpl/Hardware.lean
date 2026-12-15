module

public import CommonTwoQueueImpl.History

/-!
# Extracting the interleaved hardware transcript

Every device operation before the cut belongs to an invocation, and
different jobs have disjoint step sets. Both process order and strict
real-time precedence imply separation of the hardware steps.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

open Finset Queue
open scoped Classical

variable {Q R M : Type} {n : ℕ} {a : Execution n Q R M}
  {l t u : ℕ} {i j : Job n} {q : Q} {r : R} {w : Work n}

def Access (a : Execution n Q R M) (j : Job n) (t : ℕ) : Prop :=
  ∃ q r, a.event t = .use j q r

noncomputable def times (a : Execution n Q R M) (l : ℕ) (j : Job n) :=
  (range l).filter (a.Access j)

theorem mem_times : t ∈ a.times l j ↔ t < l ∧ a.Access j t := by simp [times]

theorem times_apart (a : Execution n Q R M) (l : ℕ) (ne : i ≠ j) :
    Disjoint (a.times l i) (a.times l j) := by
  refine disjoint_left.mpr fun t hi hj => ?_
  obtain ⟨_, _, _, e⟩ := mem_times.mp hi
  obtain ⟨_, _, _, f⟩ := mem_times.mp hj
  exact ne (Event.use.inj (e.symm.trans f)).1

theorem times_before (h : a.Earlier l i j) : Before (a.times l i) (a.times l j) := by
  intro s hs t ht
  obtain ⟨_, _, _, e⟩ := mem_times.mp hs
  obtain ⟨_, _, _, f⟩ := mem_times.mp ht
  rcases h with ⟨eq, lt⟩ | ⟨k, _, v, _, lt, ⟨y, g⟩, x, d⟩
  · have u : a.phase s i.1 < a.phase t i.1 := by
      rw [(phase_use e).1, eq, (phase_use f).1]
      omega
    exact phase_before u
  · have b : s < k + 1 := phase_before (by rw [(phase_use e).1, (phase_finish g).2]; omega)
    have c : v < t := phase_before (by rw [(phase_start d).1, (phase_use f).1]; omega)
    exact (Nat.le_of_lt_succ b).trans_lt (lt.trans c)

noncomputable def place (a : Execution n Q R M) (l : ℕ) (jobs : Finset (Job n)) :
    Placement jobs where
  times := a.times l
  apart _ _ _ _ ne := a.times_apart l ne
  serial i _ j _ ne eq := by
    rcases lt_trichotomy i.2 j.2 with lt | e | gt
    · exact .inl (times_before (.inl ⟨eq, lt⟩))
    · exact False.elim (ne (Prod.ext eq e))
    · exact .inr (times_before (.inl ⟨eq.symm, gt⟩))

theorem active (cov : a.Covers l w) :
    t ∈ (a.place l w.jobs).steps ↔ t < l ∧ ∃ j, a.Access j t := by
  rw [Placement.mem_steps]
  constructor
  · rintro ⟨j, _, h⟩
    exact ⟨(mem_times.mp h).1, j, (mem_times.mp h).2⟩
  · rintro ⟨lt, j, q, r, h⟩
    exact ⟨j, (cov.jobs j).mpr (use_invoked lt h), mem_times.mpr ⟨lt, q, r, h⟩⟩

variable [Inhabited Q] [Inhabited R]

def tape (a : Execution n Q R M) : Tape Q R where
  query t := match a.event t with
    | .use _ q _ => q
    | _ => default
  reply t := match a.event t with
    | .use _ _ r => r
    | _ => default

theorem query_eq (h : a.event t = .use j q r) : a.tape.query t = q := by simp [tape, h]
theorem reply_eq (h : a.event t = .use j q r) : a.tape.reply t = r := by simp [tape, h]

noncomputable def trace (cov : a.Covers l w) : Trace a.device (a.place l w.jobs).steps a.tape where
  state t := a.memory (min t l)
  initial := rfl
  act t h := by
    obtain ⟨lt, j, q, r, e⟩ := (active cov).mp h
    rw [min_eq_left lt.le, min_eq_left lt, query_eq e, reply_eq e]
    exact (used e).2
  idle t h := by
    by_cases small : t < l
    · rw [min_eq_left small, min_eq_left small.le]
      exact no_access fun j q r e => h ((active cov).mpr ⟨small, j, q, r, e⟩)
    · rw [min_eq_right (by omega), min_eq_right (by omega)]

end CommonTwoQueueImpl.Execution
