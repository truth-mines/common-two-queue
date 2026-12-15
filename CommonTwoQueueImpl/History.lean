module

public import CommonTwoQueueImpl.Extension
public import CommonTwoQueueImpl.FIFO

/-!
# Histories with pending operations

Read invocation and return events before a finite horizon. A completion
here chooses a response for **every** pending invocation, keeps precisely
the invocations in the prefix, and preserves every actual response.
This is one allowed form of completion in ordinary linearizability.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

open Finset Queue

variable {Q R M : Type} {n : ℕ} {a b : Execution n Q R M}
  {l t u : ℕ} {i j : Job n} {w : Work n}

def Invoked (a : Execution n Q R M) (l : ℕ) (j : Job n) : Prop :=
  ∃ t < l, ∃ x, a.event t = .start j x

def Earlier (a : Execution n Q R M) (l : ℕ) (i j : Job n) : Prop :=
  (i.1 = j.1 ∧ i.2 < j.2) ∨ ∃ t < l, ∃ u < l, t < u ∧
    (∃ y, a.event t = .finish i y) ∧ (∃ x, a.event u = .start j x)

structure Covers (a : Execution n Q R M) (l : ℕ) (w : Work n) : Prop where
  jobs : ∀ j, j ∈ w.jobs ↔ a.Invoked l j
  arguments : ∀ t < l, ∀ j x, a.event t = .start j x → w.input j = x
  responses : ∀ t < l, ∀ j y, a.event t = .finish j y → j ∈ w.jobs ∧ w.output j = y

def Linearizable (a : Execution n Q R M) (l : ℕ) : Prop :=
  ∃ w, a.Covers l w ∧ Linear w (a.Earlier l)

theorem Extends.restrict (h : Extends a b l u) (lin : b.Linearizable u) :
    a.Linearizable l := by
  obtain ⟨w, cov, ok⟩ := lin
  refine ⟨w, ⟨fun j => ?_, fun s lt i x e => ?_, fun s lt i y e => ?_⟩, ok.mono ?_⟩
  · rw [cov.jobs]
    constructor
    · rintro ⟨s, lt, x, e⟩
      have early := lt_of_not_ge fun le => h.no_new _ le lt _ _ e
      exact ⟨s, early, x, (h.agree s early).trans e⟩
    · rintro ⟨s, lt, x, e⟩
      exact ⟨s, lt.trans_le h.le, x, (h.agree s lt).symm.trans e⟩
  · exact cov.arguments _ (lt.trans_le h.le) i x ((h.agree s lt).symm.trans e)
  · exact cov.responses _ (lt.trans_le h.le) i y ((h.agree s lt).symm.trans e)
  · rintro i _ j _ (localOrder | ⟨s, hs, t, ht, lt, ⟨y, f⟩, x, g⟩)
    · exact .inl localOrder
    · exact .inr ⟨s, hs.trans_le h.le, t, ht.trans_le h.le, lt,
        ⟨y, (h.agree s hs).symm.trans f⟩, x, (h.agree t ht).symm.trans g⟩

theorem finish_invoked {y : Answer} (lt : t < l) (e : a.event t = .finish j y) :
    a.Invoked l j :=
  invocation (lt_of_lt_of_le (by dsimp only; rw [(phase_finish e).1]; omega) (a.phase_mono j.1 lt.le))

theorem use_invoked {q : Q} {r : R} (lt : t < l) (e : a.event t = .use j q r) :
    a.Invoked l j :=
  invocation (lt_of_lt_of_le (by dsimp only; rw [(phase_use e).1]; omega) (a.phase_mono j.1 lt.le))

private def starts (e : Event n Q R) : Finset (Job n) :=
  match e with
  | .start j _ => {j}
  | _ => ∅

theorem closed_work (h : a.Closed l) : ∃ w, a.Covers l w := by
  let jobs := (range l).biUnion fun t => starts (a.event t)
  have mem : ∀ j, j ∈ jobs ↔ a.Invoked l j := by
    intro j
    unfold jobs
    rw [mem_biUnion]
    constructor
    · rintro ⟨t, ht, m⟩
      cases eq : a.event t with
      | start i x =>
        rw [eq, starts, mem_singleton] at m
        exact ⟨_, mem_range.mp ht, x, m.symm ▸ eq⟩
      | _ => simp [eq, starts] at m
    · rintro ⟨t, lt, x, e⟩
      exact ⟨_, mem_range.mpr lt, by rw [e]; exact mem_singleton_self _⟩
  have data : ∀ j ∈ jobs, ∃ (x : Request) (y : Answer),
      (∃ t < l, a.event t = .start j x) ∧ (∃ t < l, a.event t = .finish j y) := by
    intro j hj
    obtain ⟨s, lt, x, e⟩ := (mem j).mp hj
    obtain ⟨t, u, y, f⟩ := h _ lt _ _ e
    exact ⟨x, y, ⟨_, lt, e⟩, _, u, f⟩
  choose! input output props using data
  refine ⟨⟨jobs, input, output⟩, mem, ?_, ?_⟩
  · intro s lt j x e
    obtain ⟨_, _, eq⟩ := (props j ((mem j).mpr ⟨_, lt, _, e⟩)).1
    exact (start_unique eq e).2
  · intro s lt j y e
    have hj := (mem j).mpr (finish_invoked lt e)
    obtain ⟨_, _, eq⟩ := (props j hj).2
    exact ⟨hj, (finish_unique eq e).2⟩

theorem Covers.call (cov : a.Covers l w) (h : a.Closed l) (hj : j ∈ w.jobs) :
    ∃ s < l, ∃ t < l, a.event s = .start j (w.input j) ∧ a.event t = .finish j (w.output j) := by
  obtain ⟨s, ls, x, e⟩ := (cov.jobs j).mp hj
  obtain ⟨t, lt, y, f⟩ := h s ls j x e
  exact ⟨s, ls, t, lt, by rw [cov.arguments s ls _ _ e]; exact e,
    by rw [(cov.responses t lt _ _ f).2]; exact f⟩

end CommonTwoQueueImpl.Execution
