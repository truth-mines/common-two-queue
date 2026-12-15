module

public import CommonTwoQueueImpl.Effective.Routine

/-!
# Bounded loops of effective routines

Run one iteration on a suffix of the transcript. A question or a final
result terminates simulation. A request to iterate passes a new state
and the unused suffix to the next iteration.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective.Routine

variable {Q R A B X : Type}

theorem bind_assoc (p : Plan Q R A) (f : A → Plan Q R B) (k : B → Plan Q R X) :
    (p.bind f).bind k = p.bind fun a => (f a).bind k := by
  induction p with
  | done a => rfl
  | ask q f ih =>
    simp only [Plan.bind]
    exact congrArg (Plan.ask q) (funext ih)

theorem bind_done (p : Plan Q R A) : p.bind Plan.done = p := by
  induction p with
  | done a => rfl
  | ask q f ih => exact congrArg (Plan.ask q) (funext ih)

def splitStep (s : Q ⊕ ((A ⊕ X) × List R)) : (Q ⊕ (A × List R)) ⊕ (X × List R) :=
  s.elim (fun q => .inl (.inl q)) fun u =>
    u.1.elim (fun a => .inl (.inr (a, u.2))) (fun x => .inr (x, u.2))

variable [Primcodable Q] [Primcodable R] [Primcodable A] [Primcodable X]

open Primrec

theorem splitStep_pr : Primrec (splitStep (Q := Q) (R := R) (A := A) (X := X)) := by
  have h : Primrec fun u : (A ⊕ X) × List R =>
      u.1.elim (fun a => Sum.inl (Sum.inr (a, u.2) : Q ⊕ _)) (fun x => .inr (x, u.2)) :=
    casesSum fst ((sumInl.comp sumInr).comp₂
      (Primrec₂.pair.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left)))
      (sumInr.comp₂ (Primrec₂.pair.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left)))
  exact casesSum Primrec.id ((sumInl.comp sumInl).comp₂ Primrec₂.right)
    (h.comp₂ Primrec₂.right)

theorem loop (f : X → ℕ → Plan Q R A)
    {g : X → Plan Q R A} {h : X → ℕ → Plan Q R (A ⊕ X)}
    (hg : Routine g) (hh : Routine fun u : X × ℕ => h u.1 u.2)
    (zero : ∀ x, f x 0 = g x)
    (succ : ∀ x k, f x (k + 1) = (h x k).bind fun b => b.elim Plan.done (fun y => f y k)) :
    Routine fun u : X × ℕ => f u.1 u.2 := by
  have pr : Primrec₂ fun (v : X × List R) k => run (f v.1 k) v.2 := by
    apply descending _ (hg.apply fst snd)
      (splitStep_pr.comp₂ (hh.apply₂ (Primrec₂.pair.comp₂ (fst.comp₂ Primrec₂.left)
        Primrec₂.right) (snd.comp₂ Primrec₂.left)))
    · intro v; rw [zero]
    · rintro ⟨x, rs⟩ k
      dsimp
      rw [succ, run_bind]
      cases run (h x k) rs with
      | inl => rfl
      | inr v => rcases v with ⟨_ | _, t⟩ <;> rfl
  exact Primrec₂.mk <| pr.comp ((fst.comp fst).pair snd) (snd.comp fst)

theorem down {f : X → ℕ → Plan Q R (Option A)} {a : X → A} {k : X → ℕ}
    (hf : Routine fun u : X × ℕ => f u.1 u.2) (ha : Primrec a) (hk : Primrec k) :
    Routine fun x => Plan.down (f x) (a x) (k x) := by
  let body (x : X) (j : ℕ) := (f x j).bind fun r =>
    Plan.done (r.casesOn (motive := fun _ => A ⊕ X) (.inr x) Sum.inl)
  have hb : Routine (fun u : X × ℕ => body u.1 u.2) :=
    hf.bind (done (option_casesOn snd (sumInr.comp (fst.comp fst))
      (sumInl.comp₂ Primrec₂.right)))
  have hl := loop (fun x => Plan.down (f x) (a x)) (done ha) (h := body) hb
    (fun _ => rfl) (by
      intro x j
      unfold body
      rw [Plan.down, bind_assoc]
      congr 1
      funext r
      cases r <;> rfl)
  exact hl.comp (Primrec.id.pair hk)

end CommonTwoQueueImpl.Effective.Routine
