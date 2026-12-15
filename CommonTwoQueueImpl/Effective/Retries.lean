module

public import CommonTwoQueueImpl.Effective.Remove

/-!
# Effective enrollment, retries and posting
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective.Caller

open Primrec

attribute [local irreducible] Primrec Queue.issue Queue.remove

variable {n : ℕ}

theorem posting : Primrec (Queue.posting (n := n)) :=
  Record.post.comp (Observed.count.pair (Observed.guard.pair Observed.items))

theorem offer : Primrec (Queue.offer (n := n)) :=
  interval.comp (Observed.guard.pair (card.comp Observed.items))

theorem issue : Primrec₂ (Queue.issue (n := n)) := by
  unfold Queue.issue
  exact Primrec₂.mk <| Observed.grant.comp (snd.pair
    ((Observed.count.comp fst).pair (offer.comp fst)))

theorem available : Primrec₂ (Queue.available (n := n)) :=
  Primrec₂.mk <| ins.comp (Observed.items.comp fst) (Observed.views.comp snd)

def attempt (p : Fin n) : Client n (Answer ⊕ Fin n) :=
  .ask .enroll fun v =>
    .ask (Queue.posting v) fun w =>
      (Queue.issue v w).casesOn (.done (.inr p)) fun r =>
        (Queue.remove p (Queue.available v w) r).bind fun a => .done (.inl a)

theorem attempt_pr : Routine (attempt (n := n)) := by
  unfold attempt
  apply Routine.ask (const Message.enroll)
  apply Routine.ask (posting.comp snd)
  apply Routine.option (issue.comp (snd.comp fst) snd)
  · exact Routine.done (sumInr.comp (fst.comp fst))
  · apply Routine.bind (remove.comp ((fst.comp (fst.comp fst)).pair
      ((available.comp (snd.comp (fst.comp fst)) (snd.comp fst)).pair snd)))
    exact Routine.done (sumInl.comp snd)

theorem retries : Routine fun u : Fin n × ℕ => Queue.retries u.1 u.2 := by
  apply Routine.loop Queue.retries (Routine.done (const Answer.empty))
    (h := fun p _ => attempt p) (attempt_pr.comp fst) (fun _ => rfl)
  intro p k
  rw [Queue.retries]
  unfold attempt
  simp only [Plan.bind]
  congr 1
  funext v
  congr 1
  funext w
  unfold Queue.resolve
  cases Queue.issue v w with
  | none => rfl
  | some r =>
    dsimp
    rw [Routine.bind_assoc]
    exact (Routine.bind_done _).symm

theorem dequeue : Routine (Queue.dequeue (n := n)) := by
  let first (u : (Fin n × Feed n) × Feed n) : Client n Answer :=
    (Queue.issue u.1.2 u.2).casesOn (Queue.retries u.1.1 u.1.2.ledger.waiting) fun r =>
      Queue.remove u.1.1 (Queue.available u.1.2 u.2) r
  have h : Routine first :=
    Routine.option (issue.comp (snd.comp fst) snd)
      (retries.comp ((fst.comp fst).pair (Observed.waiting.comp (snd.comp fst))))
      (remove.comp ((fst.comp (fst.comp fst)).pair
        ((available.comp (snd.comp (fst.comp fst)) (snd.comp fst)).pair snd)))
  unfold Queue.dequeue
  apply Routine.ask (const Message.enroll)
  apply Routine.ask (posting.comp snd)
  apply h.of_eq
  rintro ⟨⟨p,v⟩,w⟩
  simp only [first, Queue.resolve]
  cases Queue.issue v w <;> rfl

end CommonTwoQueueImpl.Effective.Caller
