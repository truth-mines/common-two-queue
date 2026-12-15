module

public import CommonTwoQueueImpl.Effective.Probe

/-!
# Effective removal of the item at an awarded rank
-/

public section

namespace CommonTwoQueueImpl.Effective.Caller

open Primrec

attribute [local irreducible] Primrec

variable {n : ℕ}

theorem payload : Primrec CommonTwoQueueImpl.payload :=
  dropLast.comp (bits.comp (snd.comp unpair))

theorem item : Primrec Answer.item :=
  output.comp (sumInr.comp option_some)

theorem decideProbe : Primrec (fun u : (Fin n × Probe) × Feed n =>
    (Queue.advance u.1.1 u.1.2 u.2).elim (fun x => Sum.inl (Answer.item (CommonTwoQueueImpl.payload x)))
      (fun q => .inr (u.1.1, q))) :=
  casesSum Searcher.advance ((sumInl.comp (item.comp payload)).comp₂ Primrec₂.right)
    (sumInr.comp₂ (Primrec₂.pair.comp₂ ((fst.comp fst).comp₂ Primrec₂.left)
      Primrec₂.right))

theorem probe :
    Routine fun u : (Fin n × Probe) × ℕ => Queue.probe u.1.1 u.2 u.1.2 := by
  let body (u : Fin n × Probe) (_ : ℕ) : Client n (Answer ⊕ Fin n × Probe) :=
    .ask (Queue.instruction u.1 u.2) fun v =>
      .done ((Queue.advance u.1 u.2 v).elim (fun x => .inl (.item (CommonTwoQueueImpl.payload x)))
        (fun q => .inr (u.1,q)))
  have hb : Routine fun u : (Fin n × Probe) × ℕ => body u.1 u.2 :=
    Routine.ask (Searcher.instruction.comp (fst.comp fst) (snd.comp fst))
      (Routine.done (decideProbe.comp ((fst.comp fst).pair snd)))
  apply Routine.loop (fun (u : Fin n × Probe) k => Queue.probe u.1 k u.2)
    (Routine.done (const Answer.empty)) (h := body) hb (fun _ => rfl)
  intro u k
  rw [Queue.probe]
  unfold body
  rw [Plan.bind]
  congr 1
  funext v
  cases Queue.advance u.1 u.2 v <;> rfl

theorem fuel (n : ℕ) : Primrec (Queue.fuel n) :=
  nat_add.comp (nat_add.comp (nat_mul.comp (card.comp combineViews) (const (n + 3)))
    (const n)) (const 3)

theorem remove :
    Routine fun u : Fin n × Views × ℕ => Queue.remove u.1 u.2.1 u.2.2 :=
  probe.comp ((fst.pair (Searcher.start.comp (fst.comp snd) (snd.comp snd))).pair
    ((fuel n).comp (fst.comp snd)))

end CommonTwoQueueImpl.Effective.Caller
