module

public import CommonTwoQueueImpl.Effective.Recursion
public import CommonTwoQueueImpl.Scan
public import CommonTwoQueueImpl.Descent

/-!
# Effective interaction trees

A 'Plan' is an inductively well-founded interaction tree. This alone
would allow arbitrary functions in its continuations. We separately
check that the trees used by the algorithm can be interpreted by a
primitive recursive function on finite data. No code for a tree is
ever supplied as an argument to such a function.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

variable {Q R A B X Y : Type}

/-- Simulate until the next unanswered question, or return the result
and the unused suffix of the supplied answers. -/
def run : Plan Q R A → List R → Q ⊕ (A × List R)
  | .done a, rs => .inr (a, rs)
  | .ask q _, [] => .inl q
  | .ask _ f, r :: rs => run (f r) rs

theorem run_bind (p : Plan Q R A) (f : A → Plan Q R B) (rs : List R) :
    run (p.bind f) rs =
      (run p rs).elim .inl (fun u => run (f u.1) u.2) := by
  induction p generalizing rs with
  | done a => rfl
  | ask q k ih =>
    cases rs with
    | nil => rfl
    | cons r rs => exact ih r rs

theorem run_le {p : Plan Q R A} {rs ss : List R} {a : A} (h : run p rs = .inr (a, ss)) :
    ss.length ≤ rs.length := by
  induction p generalizing rs with
  | done b => cases h; exact le_rfl
  | ask q k ih =>
    cases rs with
    | nil => contradiction
    | cons r rs => exact (ih r h).trans (Nat.le_succ _)

variable [Primcodable Q] [Primcodable R] [Primcodable A] [Primcodable B]
  [Primcodable X] [Primcodable Y]

def Routine (p : X → Plan Q R A) : Prop :=
  Primrec₂ fun x rs => run (p x) rs

namespace Routine

open Primrec

theorem apply {p : X → Plan Q R A} (hp : Routine p) {f : Y → X} {g : Y → List R}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun y => run (p (f y)) (g y) := by
  unfold Routine at hp
  exact hp.comp hf hg

theorem apply₂ {Z : Type} [Primcodable Z] {p : X → Plan Q R A} (hp : Routine p)
    {f : Y → Z → X} {g : Y → Z → List R} (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun y z => run (p (f y z)) (g y z) := by
  unfold Routine at hp
  exact hp.comp₂ hf hg

theorem comp {p : X → Plan Q R A} (hp : Routine p) {f : Y → X} (hf : Primrec f) :
    Routine (fun y => p (f y)) :=
  Primrec₂.mk <| hp.apply (hf.comp fst) snd

theorem of_eq {p p' : X → Plan Q R A} (hp : Routine p) (e : ∀ x, p x = p' x) :
    Routine p' := funext e ▸ hp

theorem done {f : X → A} (hf : Primrec f) : Routine (Q := Q) (R := R)
    (fun x => .done (f x)) :=
  Primrec₂.mk <| sumInr.comp ((hf.comp fst).pair snd)

theorem ask {q : X → Q} {k : X → R → Plan Q R A}
    (hq : Primrec q) (hk : Routine fun u : X × R => k u.1 u.2) :
    Routine fun x => Plan.ask (q x) (k x) := by
  apply Primrec₂.mk
  apply (list_casesOn (snd (α := X) (β := List R)) (sumInl.comp (hq.comp fst))
    (hk.apply₂ (Primrec₂.pair.comp₂ (fst.comp₂ Primrec₂.left) (fst.comp₂ Primrec₂.right))
      (snd.comp₂ Primrec₂.right))).of_eq
  rintro ⟨x, _ | rs⟩ <;> rfl

theorem once {q : X → Q} (hq : Primrec q) :
    Routine (R := R) fun x => Plan.once (q x) := ask hq (done snd)

theorem bind {p : X → Plan Q R A} {k : X → A → Plan Q R B}
    (hp : Routine p) (hk : Routine fun u : X × A => k u.1 u.2) :
    Routine fun x => (p x).bind (k x) := by
  apply Primrec₂.mk
  apply (casesSum (hp.apply (fst (β := List R)) snd)
    (sumInl.comp₂ Primrec₂.right)
    (hk.apply₂ (Primrec₂.pair.comp₂ (fst.comp₂ Primrec₂.left) (fst.comp₂ Primrec₂.right))
      (snd.comp₂ Primrec₂.right))).of_eq
  exact fun u => (run_bind (p u.1) (k u.1) u.2).symm

theorem branch {c : X → Prop} [DecidablePred c] {p p' : X → Plan Q R A}
    (hc : PrimrecPred c) (hp : Routine p) (hp' : Routine p') :
    Routine fun x => if c x then p x else p' x := by
  apply Primrec₂.mk
  apply (ite (hc.comp fst) (hp.apply fst snd) (hp'.apply fst snd)).of_eq
  rintro ⟨x, rs⟩
  by_cases h : c x <;> simp [h]

theorem option {v : X → Option B} {p : X → Plan Q R A} {k : X → B → Plan Q R A}
    (hv : Primrec v) (hp : Routine p) (hk : Routine fun u : X × B => k u.1 u.2) :
    Routine fun x => (v x).casesOn (p x) (k x) := by
  apply Primrec₂.mk
  apply (option_casesOn (hv.comp fst) (hp.apply fst snd)
    (hk.apply₂ (Primrec₂.pair.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (snd.comp₂ Primrec₂.left))).of_eq
  rintro ⟨x, rs⟩
  dsimp
  cases v x <;> rfl

theorem cons {m : ℕ} : Primrec (fun u : A × (Fin m → A) =>
    (Fin.cons u.1 u.2 : Fin (m + 1) → A)) := by
  apply fin_curry.mpr
  suffices Primrec₂ (fun i (u : A × (Fin m → A)) =>
      (Fin.cons u.1 u.2 : Fin (m + 1) → A) i) from this.swap
  apply fin_curry₁.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp; exact fst
  | succ i => simpa using fin_app.comp (snd (α := A) (β := Fin m → A)) (const i)

theorem scan {m : ℕ} {p : X → Fin m → Plan Q R A} (hp : ∀ i, Routine fun x => p x i) :
    Routine fun x => Plan.scan m (p x) := by
  induction m with
  | zero => exact done (const Fin.elim0)
  | succ m ih =>
    simp only [Plan.scan]
    apply bind (hp 0)
    apply bind ((ih (p := fun x i => p x i.succ) (fun i => hp i.succ)).comp fst)
    exact done (cons.comp ((snd.comp fst).pair snd))

end Routine
end CommonTwoQueueImpl.Effective
