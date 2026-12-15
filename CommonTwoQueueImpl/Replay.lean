module

public import CommonTwoQueueImpl.Hardware

/-!
# Replay agrees with actual process steps

From a busy state up to this call's return, project all device operations
of the owner onto its own transcript. An intervening invocation cannot
replace that state and actions of other processes leave it unchanged.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

open Finset Queue
open scoped Classical

variable {Q R M : Type} {n : ℕ} {a : Execution n Q R M}
  {l t u : ℕ} {j : Job n} {x : Request} {y : Answer} {p : Protocol n Q R}
  {rs : List R} {w : Work n}

private theorem stable (h : a.localAt t j.1 = ⟨j.2, some (x, rs)⟩)
    (last : a.event u = .finish j y) (lt : t < u) (no : ¬ a.Access j t) :
    a.localAt (t + 1) j.1 = ⟨j.2, some (x, rs)⟩ := by
  refine Eq.trans (unchanged j.1 ?_) h
  have now : a.phase t j.1 = 2 * j.2 + 1 := by rw [phase, h]; rfl
  cases eq : a.event t with
  | idle => trivial
  | start i z =>
    intro e
    rw [e, (phase_start eq).1] at now
    omega
  | use i q r =>
    intro e
    rw [e, (phase_use eq).1] at now
    obtain rfl : j = i := Prod.ext e (by omega)
    exact no ⟨q, r, eq⟩
  | finish i ans =>
    intro e
    rw [e, (phase_finish eq).1] at now
    obtain rfl : j = i := Prod.ext e (by omega)
    exact lt.ne (finish_unique eq last).1

private noncomputable def suffixSteps (a : Execution n Q R M) (j : Job n) (t u : ℕ) :=
  (a.times u j).filter fun s => t ≤ s

private theorem next_steps :
    a.suffixSteps j t u = if _ : t < u ∧ a.Access j t then
      insert t (a.suffixSteps j (t + 1) u) else a.suffixSteps j (t + 1) u := by
  ext s
  split
  · next en =>
      by_cases eq : s = t
      · subst s; simp [suffixSteps, mem_times, en.1, en.2]
      · simp [suffixSteps, eq, show t + 1 ≤ s ↔ t ≤ s by omega]
  · next no =>
      by_cases eq : s = t
      · subst s; simp [suffixSteps, mem_times, no]
      · simp [suffixSteps, show t + 1 ≤ s ↔ t ≤ s by omega]

variable [Inhabited Q] [Inhabited R]

private theorem residual {t : ℕ} {rs : List R} (code : a.next = driver p)
    (h : a.localAt t j.1 = ⟨j.2, some (x, rs)⟩)
    (last : a.event u = .finish j y) (le : t ≤ u) :
    a.tape.Plays ((p j x).follow rs) (a.suffixSteps j t u) y := by
  rcases le.eq_or_lt with rfl | lt
  · have nil : a.suffixSteps j t t = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ m =>
        (mem_times.mp (mem_filter.mp m).1).1.not_ge (mem_filter.mp m).2
    obtain ⟨⟨z, vs, busy, result⟩, _⟩ := finished last
    rw [h] at busy
    cases busy
    rw [code, driver] at result
    rw [nil]
    cases run : (p j x).follow rs with
    | done b =>
      rw [run, Plan.front] at result
      cases result
      exact .done
    | ask q f =>
      rw [run, Plan.front] at result
      contradiction
  · rw [next_steps]
    by_cases access : a.Access j t
    · rw [dite_eq_left (And.intro lt access)]
      obtain ⟨q, r, ev⟩ := access
      obtain ⟨⟨z, vs, busy, result, after⟩, _⟩ := used ev
      rw [h] at busy
      cases busy
      rw [code, driver] at result
      have tail := residual code after last lt
      cases run : (p j x).follow rs with
      | done b =>
        rw [run, Plan.front] at result
        contradiction
      | ask c f =>
        rw [run, Plan.front] at result
        cases result
        rw [Plan.follow_append, run, Plan.follow, Plan.follow] at tail
        refine Tape.plays_ask.mpr ⟨t, _, rfl, Before.singleton_left.mpr ?_, query_eq ev, ?_⟩
        · exact fun _ m => (mem_filter.mp m).2
        · rw [reply_eq ev]
          exact tail
    · rw [dite_eq_right (not_and.mpr (fun _ => access))]
      exact residual code (stable h last lt access) last lt
termination_by u - t
decreasing_by all_goals omega

theorem call_plays (code : a.next = driver p)
    (start : a.event t = .start j x) (last : a.event u = .finish j y) (lt : u < l) :
    a.tape.Plays (p j x) (a.times l j) y := by
  have eq : a.times l j = a.suffixSteps j (t + 1) u := by
    ext s
    rw [suffixSteps, mem_filter, mem_times, mem_times]
    constructor
    · rintro ⟨_, q, r, e⟩
      have left : t < s := phase_before (by rw [(phase_start start).1, (phase_use e).1]; omega)
      have right : s + 1 < u + 1 :=
        phase_before (by rw [(phase_use e).2, (phase_finish last).2]; omega)
      exact ⟨⟨Nat.lt_of_succ_lt_succ right, q, r, e⟩, left⟩
    · rintro ⟨⟨b, acc⟩, _⟩
      exact ⟨b.trans lt, acc⟩
  rw [eq]
  simpa only [Plan.follow] using residual code (started start).2 last (span start last)

theorem runs (code : a.next = driver p) (h : a.Closed l) (cov : a.Covers l w) :
    w.Runs (a.place l w.jobs) a.tape p := by
  intro j hj
  obtain ⟨_, _, _, lt, start, last⟩ := cov.call h hj
  exact call_plays code start last lt

end CommonTwoQueueImpl.Execution
