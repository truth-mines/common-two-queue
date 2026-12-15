module

public import Mathlib.Computability.Primrec.List

/-!
# Finite-control primitives

Use Mathlib's closure under recursion with a primitive recursive measure
and a primitive recursive list of subproblems. Here only the empty list
and singletons are needed. In a tail call the new state need not have
smaller code, only smaller measure.
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

variable {X Y A B : Type} [Primcodable X] [Primcodable Y] [Primcodable A] [Primcodable B]

theorem casesSum {v : X → A ⊕ B} {f : X → A → Y} {g : X → B → Y}
    (hv : Primrec v) (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec fun x => (v x).elim (f x) (g x) :=
  (sumCasesOn hv hf hg).of_eq fun x => by cases v x <;> rfl

theorem mapSum {C : Type} [Primcodable C] {v : X → A ⊕ B} {f : A → C} {g : B → Y}
    (hv : Primrec v) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => (v x).map f g :=
  (casesSum hv ((sumInl.comp hf).comp₂ Primrec₂.right)
    ((sumInr.comp hg).comp₂ Primrec₂.right)).of_eq fun x => by cases v x <;> rfl

theorem recurse (f : X → Y) {m : X → ℕ} {next : X → Option X}
    {step : X → Option Y → Option Y}
    (hm : Primrec m) (hn : Primrec next) (hs : Primrec₂ step)
    (lt : ∀ x y, next x = some y → m y < m x)
    (eq : ∀ x, step x ((next x).map f) = some (f x)) : Primrec f := by
  apply nat_omega_rec' f hm (optionToList.comp hn)
    (hs.comp₂ Primrec₂.left (list_head?.comp₂ Primrec₂.right))
  · simpa using lt
  · intro x
    convert eq x using 2
    cases next x <;> rfl

theorem tail (f : X → Y) {m : X → ℕ} {step : X → Y ⊕ X}
    (hm : Primrec m) (hs : Primrec step)
    (lt : ∀ x y, step x = .inr y → m y < m x)
    (eq : ∀ x, (step x).elim id f = f x) : Primrec f := by
  let next (x : X) := (step x).elim (fun _ => none) some
  let done (x : X) (v : Option Y) := (step x).elim some (fun _ => v)
  have hn : Primrec next :=
    casesSum hs (Primrec₂.const none) (option_some.comp₂ Primrec₂.right)
  have hd : Primrec₂ done := Primrec₂.mk <| casesSum (hs.comp fst)
    (option_some.comp₂ Primrec₂.right) (snd.comp₂ Primrec₂.left)
  apply recurse f hm hn hd
  · intro x y h
    cases e : step x with
    | inl v => simp [next, e] at h
    | inr z =>
      have : z = y := by simpa [next, e] using h
      exact lt x y (this ▸ e)
  · intro x
    conv => rhs; rw [← eq x]
    unfold next done
    cases step x <;> rfl

/-- A descending loop with an early return and arbitrary carried state. -/
theorem descending (f : X → ℕ → Y) {g : X → Y} {h : X → ℕ → Y ⊕ X}
    (hg : Primrec g) (hh : Primrec₂ h)
    (zero : ∀ x, f x 0 = g x)
    (succ : ∀ x k, f x (k + 1) = (h x k).elim id (fun z => f z k)) :
    Primrec₂ f := by
  let step (u : X × ℕ) : Y ⊕ X × ℕ := u.2.casesOn (.inl (g u.1) : Y ⊕ X × ℕ)
    (fun k => (h u.1 k).elim .inl fun z => .inr (z, k))
  have hs : Primrec step := nat_casesOn snd (sumInl.comp (hg.comp fst))
    (Primrec₂.mk <| casesSum (hh.comp (fst.comp fst) snd) (sumInl.comp₂ Primrec₂.right)
      (sumInr.comp₂ (Primrec₂.pair.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))))
  apply Primrec₂.mk
  apply tail _ snd hs
  · rintro ⟨x, _ | k⟩ y e
    · contradiction
    · cases a : h x k <;> simp [step, a] at e
      subst y; exact Nat.lt_succ_self _
  · rintro ⟨x, _ | k⟩
    · exact (zero x).symm
    · change (step (x, k + 1)).elim id (fun u => f u.1 u.2) = f x (k + 1)
      rw [succ]
      simp [step]
      cases h x k <;> rfl

theorem ascending (f : X → ℕ → Y) {g : X → Y} {h : X → ℕ × Y → Y}
    (hg : Primrec g) (hh : Primrec₂ h)
    (zero : ∀ x, f x 0 = g x)
    (succ : ∀ x k, f x (k + 1) = h x (k, f x k)) :
    Primrec₂ f := by
  apply (nat_rec hg hh).of_eq
  intro x k
  induction k with
  | zero => exact (zero x).symm
  | succ k ih => exact (congrArg (fun y => h x (k, y)) ih).trans (succ x k).symm

end CommonTwoQueueImpl.Effective
