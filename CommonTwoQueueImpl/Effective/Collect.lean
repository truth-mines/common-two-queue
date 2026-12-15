module

public import CommonTwoQueueImpl.Effective.Collections
public import CommonTwoQueueImpl.Effective.Wire

/-!
# Effective snapshot selection
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

attribute [local irreducible] Primrec

theorem least {α X Y : Type} [Primcodable α] [LinearOrder α]
    [Primcodable X] [Primcodable Y] {s : X → Finset α} {f : X → α → Y} {g : X → Y}
    (le : PrimrecRel ((· ≤ ·) : α → α → Prop)) (hs : Primrec s)
    (hf : Primrec₂ f) (hg : Primrec g) :
    Primrec fun x => if h : (s x).Nonempty then f x ((s x).min' h) else g x := by
  apply (option_casesOn ((minimum le).comp hs) hg hf).of_eq
  intro x
  by_cases h : (s x).Nonempty <;> simp [h]

theorem finiteAll {α X : Type} [Primcodable α] [Fintype α] [DecidableEq α]
    [Primcodable X] {r : X → α → Prop} (hr : PrimrecRel r) :
    PrimrecPred fun x => ∀ a, r x a :=
  (allMem (const Finset.univ) hr).of_eq fun _ => by simp

theorem fin_le {m : ℕ} : PrimrecRel ((· ≤ ·) : Fin m → Fin m → Prop) :=
  nat_le.comp₂ (fin_val.comp₂ Primrec₂.left) (fin_val.comp₂ Primrec₂.right)

namespace Collect

open Log

variable {n : ℕ} {M : Type} [Primcodable M] [DecidableEq M]

theorem now : Primrec (fun v : Reply n M => v.1.now) := fst.comp (cell_pr.comp fst)

theorem help : Primrec (fun v : Reply n M => v.1.help) :=
  fst.comp (snd.comp (cell_pr.comp fst))

theorem reports : Primrec (fun v : Reply n M => v.1.reports) :=
  snd.comp (snd.comp (cell_pr.comp fst))

theorem stable : Primrec (Log.stable (n := n) (M := M)) := by
  apply filter (const Finset.univ)
  apply finiteAll
  exact Primrec.eq.comp (now.comp (fin_app.comp (fin_app.comp (fst.comp fst)
    ((dom_finite Fin.castSucc).comp (snd.comp fst))) snd))
    (now.comp (fin_app.comp (fin_app.comp (fst.comp fst)
    (fin_succ.comp (snd.comp fst))) snd))

theorem helpers : Primrec (Log.helpers (n := n) (M := M)) := by
  apply filter (const Finset.univ)
  exact nat_le.comp (nat_add.comp (card.comp (now.comp
    (fin_app.comp (fin_app.comp fst (const 0)) snd))) (const 2))
    (card.comp (now.comp (fin_app.comp (fin_app.comp fst (const (Fin.last _))) snd)))

theorem choose : Primrec (Log.choose (n := n) (M := M)) := by
  have helpChoice : Primrec fun s : Samples n M =>
      if g : (Log.helpers s).Nonempty then (s (Fin.last _) ((Log.helpers s).min' g)).1.help
      else ∅ :=
    least (f := fun s i => (s (Fin.last _) i).1.help) fin_le helpers (Primrec₂.mk <| help.comp (fin_app.comp
      (fin_app.comp fst (const (Fin.last _))) snd)) (const ∅)
  exact least (f := fun s k => Finset.univ.biUnion fun i => (s k.castSucc i).1.now)
    fin_le stable (Primrec₂.mk <| combine (const Finset.univ)
    (now.comp₂ (fin_app.comp₂ ((fin_app.comp fst
      ((dom_finite Fin.castSucc).comp snd)).comp₂ Primrec₂.left) Primrec₂.right))) helpChoice

theorem postings : Primrec (Log.postings (n := n) (M := M)) :=
  combine (const Finset.univ) (reports.comp₂ fin_app)

end Collect
end CommonTwoQueueImpl.Effective
