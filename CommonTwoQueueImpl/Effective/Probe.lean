module

public import CommonTwoQueueImpl.Effective.Search
public import CommonTwoQueueImpl.Client

/-!
# Effective probe transitions

Read only the finite sets published by the log. In particular there
is no access to the ghost labels used to prove progress of the search.
-/

public section

namespace CommonTwoQueueImpl.Effective.Searcher

open Primrec

attribute [local irreducible] Primrec Search.next Search.lose Feed.ad

variable {n : ℕ}

theorem instruction : Primrec₂ (Queue.instruction (n := n)) := by
  let f (u : Fin n × Search) (p : Phase) := Queue.instruction u.1 ⟨u.2, p⟩
  have h : Primrec₂ f := casesPhase f
    (Record.offer.comp ((next.comp snd).pair (fst.pair (pool.comp snd))))
    (Record.test.comp (next.comp snd)) (Primrec₂.const Message.read)
  exact Primrec₂.mk <| h.comp (fst.pair (state.comp snd)) (control.comp snd)

theorem fetch : Primrec₂ fun (v : Feed n × ℕ) (k : ℕ) =>
    if h : k < n then v.1.ad v.2 ⟨k, h⟩ else ∅ := by
  apply Primrec₂.mk
  have get : Primrec₂ fun (u : (Feed n × ℕ) × ℕ) (p : Fin n) => u.1.1.ad u.1.2 p :=
    Primrec₂.mk <| Observed.ad.comp (fst.comp (fst.comp fst))
      ((snd.comp (fst.comp fst)).pair snd)
  apply (option_casesOn (Format.finRead.comp snd) (const ∅) get).of_eq
  intro u
  by_cases h : u.2 < n <;> simp [h]

theorem testStep : Primrec (fun u : (Fin n × Feed n) × Search =>
    Queue.advance u.1.1 ⟨u.2, .test⟩ u.1.2) := by
  apply (ite (Primrec.eq.comp
    (Observed.taken.comp (snd.comp (fst (α := Fin n × Feed n) (β := Search))) (next.comp snd))
    (const true)) (sumInr.comp (make.comp snd (const (Phase.read n ∅))))
      (sumInl.comp (next.comp snd))).of_eq
  rintro ⟨⟨p, v⟩,s⟩
  cases e : v.taken s.next <;> simp [Queue.advance, Probe.step, Feed.board, e]

theorem readStep : Primrec₂ fun (u : (Fin n × Feed n) × Search) (v : ℕ × Pool) =>
    Queue.advance u.1.1 ⟨u.2, .read v.1 v.2⟩ u.1.2 := by
  let g (w : ((Fin n × Feed n) × Search) × ℕ × Pool) : ℕ ⊕ Probe :=
    .inr ⟨w.1.2.lose w.2.2, .offer⟩
  let f (w : ((Fin n × Feed n) × Search) × ℕ × Pool) (k : ℕ) : ℕ ⊕ Probe :=
    .inr ⟨w.1.2, .read k (w.2.2 ∪
      (if h : k < n then w.1.1.2.ad w.1.2.next ⟨k, h⟩ else ∅))⟩
  have hg : Primrec g := sumInr.comp (make.comp
    (lose.comp (snd.comp fst) (snd.comp snd)) (const Phase.offer))
  have hf : Primrec₂ f := Primrec₂.mk <| sumInr.comp (make.comp (snd.comp (fst.comp fst))
    (reading.comp snd (union.comp (snd.comp (snd.comp fst))
      (fetch.comp ((snd.comp (fst.comp (fst.comp fst))).pair
        (next.comp (snd.comp (fst.comp fst)))) snd))))
  apply Primrec₂.mk
  apply (nat_casesOn (fst.comp snd) hg hf).of_eq
  rintro ⟨u, _ | _, s⟩ <;> simp only [Queue.advance, Probe.step, Feed.board, g, f]
  rfl

theorem advance : Primrec fun u : (Fin n × Probe) × Feed n =>
    Queue.advance u.1.1 u.1.2 u.2 := by
  let f (u : (Fin n × Feed n) × Search) (p : Phase) := Queue.advance u.1.1 ⟨u.2,p⟩ u.1.2
  have h : Primrec₂ f := casesPhase f (sumInr.comp (make.comp snd (const Phase.test)))
    testStep readStep
  exact h.comp (((fst.comp fst).pair snd).pair (state.comp (snd.comp fst)))
    (control.comp (snd.comp fst))

end CommonTwoQueueImpl.Effective.Searcher
