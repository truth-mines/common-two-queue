module

public import CommonTwoQueueImpl.Effective.Retries
public import CommonTwoQueueImpl.Effective.Inline
public import CommonTwoQueueImpl.Implementation

/-!
# Effective next action of the inlined queue

This proof concerns the same program for which the arbitrary-schedule
correctness theorem is proved. It does not assume the replies are
realizable.
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

attribute [local irreducible] Primrec

variable {n : ℕ}

namespace Caller

theorem enqueue : Routine (Queue.enqueue (n := n)) := by
  unfold Queue.enqueue
  apply Routine.ask Record.put
  apply Routine.ask (Record.certify.comp (Observed.count.comp snd)
    (ins.comp fst (Observed.items.comp snd)))
  exact Routine.done (const Answer.ack)

theorem occurrence : Primrec₂ (CommonTwoQueueImpl.occurrence (n := n)) :=
  Primrec₂.mk <| Primrec₂.natPair.comp
    (Primrec₂.natPair.comp (fin_val.comp (fst.comp fst)) (snd.comp fst)) ((number 1).comp snd)

theorem client : Routine fun u : Job n × Request => Queue.client u.1 u.2 := by
  let f (u : Job n × Request) : Client n Answer :=
    (request u.2).casesOn (Queue.dequeue u.1.1) fun x => Queue.enqueue (CommonTwoQueueImpl.occurrence u.1 x)
  have h : Routine f :=
    Routine.option (request_pr.comp snd) (dequeue.comp (fst.comp fst))
      (enqueue.comp (occurrence.comp (fst.comp fst) snd))
  apply h.of_eq
  rintro ⟨j, _ | _⟩ <;> rfl

theorem program : Routine fun u : Job n × Request => Queue.program u.1 u.2 := by
  apply client.compile (impl := Log.append) Library.append _ fst
  exact fun _ _ => ⟨_, _, rfl⟩

end Caller

theorem implementation : Local (Queue.implementation n) :=
  Routine.localDriver (p := Queue.program) Caller.program

end CommonTwoQueueImpl.Effective
