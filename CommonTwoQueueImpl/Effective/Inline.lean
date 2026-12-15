module

public import CommonTwoQueueImpl.Effective.Interface
public import CommonTwoQueueImpl.Effective.Routine

/-!
# Inlining an effective library

Keep a finite transcript of client-level replies, initially empty.
Simulate the client up to that point. On a query, simulate the library
on the remaining physical replies. If the library finishes, extend
the client transcript and repeat. Each such iteration consumes at least
one physical reply because each library procedure starts with a query.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

variable {Q R U V X : Type} {n : ℕ}

theorem run_front (p : Plan Q R Answer) (rs : List R) :
    (run p rs).elim Sum.inr (fun v => .inl v.1) = (p.follow rs).front := by
  induction rs generalizing p with
  | nil => cases p <;> rfl
  | cons r rs ih =>
    cases p with
    | done => rfl
    | ask q f => exact ih (f r)

variable [Primcodable Q] [Primcodable R] [Primcodable U] [Primcodable V] [Primcodable X]

open Primrec

theorem Routine.front {p : X → Plan Q R Answer} (hp : Routine p) :
    Primrec₂ fun x rs => ((p x).follow rs).front := by
  apply Primrec₂.mk
  apply (casesSum (hp.apply fst snd) (sumInr.comp₂ Primrec₂.right)
    ((sumInl.comp fst).comp₂ Primrec₂.right)).of_eq
  exact fun v => run_front (p v.1) v.2

theorem Routine.localDriver {p : Protocol n Q R}
    (hp : Routine fun u : Job n × Request => p u.1 u.2) : Local (driver p) :=
  hp.front.comp (fst.pair (fst.comp snd)) (snd.comp snd)

theorem child : Primrec₂ (Job.child (n := n)) :=
  Primrec₂.mk <| (fst.comp fst).pair (Primrec₂.natPair.comp (snd.comp fst) snd)

namespace Inline

abbrev State (n : ℕ) (X R V : Type) := X × Job n × List R × List V
abbrev Result (U V : Type) := U ⊕ (Answer × List V)

variable (p : X → Plan Q R Answer) (impl : Job n → Q → Plan U V R)

def rest (s : State n X R V) : Result U V :=
  run (((p s.1).follow s.2.2.1).compile impl s.2.1 s.2.2.1.length) s.2.2.2

def call (s : State n X R V) (q : Q) : Result U V ⊕ State n X R V :=
  (run (impl (s.2.1.child s.2.2.1.length) q) s.2.2.2).elim
    (fun u => .inl (.inl u)) (fun v => .inr (s.1, s.2.1, s.2.2.1 ++ [v.1], v.2))

def step (s : State n X R V) : Result U V ⊕ State n X R V :=
  ((p s.1).follow s.2.2.1).front.elim (fun a => .inl (.inr (a, s.2.2.2))) (call impl s)

section

omit [Primcodable Q] [Primcodable R] [Primcodable U] [Primcodable V] [Primcodable X]

theorem decreases (starts : ∀ j q, ∃ u k, impl j q = .ask u k)
    (s t : State n X R V) (h : step p impl s = .inr t) :
    t.2.2.2.length < s.2.2.2.length := by
  rcases s with ⟨x, j, rs, vs⟩
  simp only [step] at h
  cases e : ((p x).follow rs).front with
  | inl a => rw [e] at h; contradiction
  | inr q =>
    obtain ⟨u, k, hk⟩ := starts (j.child rs.length) q
    simp only [e, Sum.elim_inr, call, hk] at h
    cases vs with
    | nil => contradiction
    | cons v vs =>
      rw [run] at h
      cases a : run (k v) vs with
      | inl => rw [a] at h; contradiction
      | inr w =>
        obtain ⟨r, l⟩ := w
        rw [a] at h
        cases h
        exact Nat.lt_succ_of_le (run_le a)

theorem step_rest (s : State n X R V) :
    (step p impl s).elim id (rest p impl) = rest p impl s := by
  rcases s with ⟨x, j, rs, vs⟩
  simp only [step, rest]
  cases e : (p x).follow rs with
  | done a => rfl
  | ask q k =>
    rw [Plan.compile, run_bind]
    simp only [Plan.front, Sum.elim_inr, call]
    cases run (impl (j.child rs.length) q) vs with
    | inl => rfl
    | inr w =>
      simp only [Sum.elim_inr, rest, Plan.follow_append, e, Plan.follow,
        List.length_append, List.length_cons, List.length_nil]

end

theorem call_pr (hi : Routine fun u : Job n × Q => impl u.1 u.2) :
    Primrec₂ (call (X := X) impl) := by
  let extend (s : State n X R V × Q) (v : R × List V) : Result U V ⊕ State n X R V :=
    .inr (s.1.1, s.1.2.1, s.1.2.2.1 ++ [v.1], v.2)
  have ex : Primrec₂ extend := Primrec₂.mk <| sumInr.comp
    ((fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp (fst.comp fst))).pair
      ((list_append.comp (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (list_cons.comp (fst.comp snd) (const []))).pair (snd.comp snd))))
  exact Primrec₂.mk <| casesSum
    (hi.apply ((child.comp (fst.comp (snd.comp fst))
      (list_length.comp (fst.comp (snd.comp (snd.comp fst))))).pair snd)
      (snd.comp (snd.comp (snd.comp fst))))
    ((sumInl.comp sumInl).comp₂ Primrec₂.right) ex

theorem step_pr (hp : Routine p) (hi : Routine fun u : Job n × Q => impl u.1 u.2) :
    Primrec (step p impl) :=
  casesSum (hp.front.comp fst (fst.comp (snd.comp snd)))
    ((sumInl.comp sumInr).comp₂ (Primrec₂.pair.comp₂ Primrec₂.right
      ((snd.comp (snd.comp snd)).comp₂ Primrec₂.left))) (call_pr impl hi)

end Inline

theorem Routine.compile {p : X → Plan Q R Answer} {impl : Job n → Q → Plan U V R}
    {j : X → Job n} (hp : Routine p) (hi : Routine fun u : Job n × Q => impl u.1 u.2)
    (starts : ∀ a q, ∃ u k, impl a q = .ask u k) (hj : Primrec j) :
    Routine fun x => (p x).compile impl (j x) 0 := by
  have hr := tail (Inline.rest p impl) (list_length.comp (snd.comp (snd.comp snd)))
    (Inline.step_pr p impl hp hi) (Inline.decreases p impl starts) (Inline.step_rest p impl)
  apply Primrec₂.mk
  apply (hr.comp (fst.pair ((hj.comp fst).pair ((const []).pair snd)))).of_eq
  intro u
  simp [Inline.rest, Plan.follow]

end CommonTwoQueueImpl.Effective
