module

public import CommonTwoQueueImpl.Effective.Feed

/-!
# Effective candidate and probe state
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

open Primrec

attribute [local irreducible] Primrec

def search : Search ≃ Pool × Pool where
  toFun s := (s.pool, s.tried)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def phase : Phase ≃ Unit ⊕ Unit ⊕ (ℕ × Pool) where
  toFun
    | .offer => .inl ()
    | .test => .inr (.inl ())
    | .read k p => .inr (.inr (k,p))
  invFun
    | .inl _ => .offer
    | .inr (.inl _) => .test
    | .inr (.inr (k,p)) => .read k p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨⟩ | (⟨⟩ | _)) <;> rfl

def probe : Probe ≃ Search × Phase where
  toFun q := (q.search, q.phase)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance : Primcodable Search := Primcodable.ofEquiv _ search
scoped instance : Primcodable Phase := Primcodable.ofEquiv _ phase
scoped instance : Primcodable Probe := Primcodable.ofEquiv _ probe

theorem iffPred {X : Type} [Primcodable X] {p q : X → Prop}
    [DecidablePred p] [DecidablePred q] (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun x => p x ↔ q x :=
  (Primrec.eq.comp hp.decide hq.decide).of_eq fun _ => decide_eq_decide

theorem combineViews : Primrec (fun v : Views => v.biUnion id) :=
  combine Primrec.id Primrec₂.right

theorem candidates : Primrec₂ CommonTwoQueueImpl.candidates := by
  apply Primrec₂.mk
  apply filter (combineViews.comp fst)
  apply allMem (fst.comp fst)
  exact iffPred (mem.comp (snd.comp fst) snd)
    (nat_lt.comp (snd.comp (fst.comp fst)) (card.comp snd))

namespace Searcher

theorem search_pr : Primrec search := of_equiv
theorem pool : Primrec Search.pool := fst.comp search_pr
theorem tried : Primrec Search.tried := snd.comp search_pr
theorem init : Primrec search.symm := of_equiv_symm

theorem next : Primrec Search.next :=
  least (f := fun _ i => i) nat_le (diff.comp pool tried) Primrec₂.right (const 0)

theorem lose : Primrec₂ Search.lose :=
  Primrec₂.mk <| init.comp ((union.comp (pool.comp fst) snd).pair
    (ins.comp (next.comp fst) (tried.comp fst)))

theorem state : Primrec Probe.search := fst.comp (of_equiv (e := probe))
theorem control : Primrec Probe.phase := snd.comp (of_equiv (e := probe))
theorem make : Primrec₂ Probe.mk := Primrec₂.mk (of_equiv_symm (e := probe))

theorem start : Primrec₂ Probe.start :=
  Primrec₂.mk <| make.comp (init.comp ((candidates.comp fst snd).pair (const ∅)))
    (const Phase.offer)

theorem reading : Primrec₂ Phase.read :=
  Primrec₂.mk <| (of_equiv_symm (e := phase)).comp (sumInr.comp sumInr)

theorem casesPhase {X Y : Type} [Primcodable X] [Primcodable Y] (f : X → Phase → Y)
    (a : Primrec fun x => f x .offer) (b : Primrec fun x => f x .test)
    (c : Primrec₂ fun x (v : ℕ × Pool) => f x (.read v.1 v.2)) : Primrec₂ f := by
  have p : Primrec₂ fun x v => f x (phase.symm v) :=
    sumBranches (a.comp₂ Primrec₂.left) (sumBranches (b.comp₂ Primrec₂.left) c)
  exact (p.comp₂ Primrec₂.left ((of_equiv (e := phase)).comp₂ Primrec₂.right)).of_eq
    fun _ _ => by rw [Equiv.symm_apply_apply]

end Searcher
end CommonTwoQueueImpl.Effective
