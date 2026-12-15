module

public import CommonTwoQueueImpl.Effective.Log
public import CommonTwoQueueImpl.Effective.Bids

/-!
# Effective projection of messages

The only information available to a caller is a finite set of tagged
messages. Compute the observed prefixes, bids, offers and claims by
case analysis on those messages.
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

attribute [local irreducible] Primrec

variable {n : ℕ} {X Y A B : Type} [Primcodable X] [Primcodable Y]

theorem sumBranches [Primcodable A] [Primcodable B] {f : X → A ⊕ B → Y}
    (hl : Primrec₂ fun x a => f x (.inl a)) (hr : Primrec₂ fun x b => f x (.inr b)) :
    Primrec₂ f := by
  apply Primrec₂.mk
  apply (casesSum (snd (α := X) (β := A ⊕ B))
    (hl.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hr.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)).of_eq
  rintro ⟨x, _ | _⟩ <;> rfl

theorem projectMsg (f : X → Message n → Y)
    (put : Primrec₂ fun x i => f x (.put i))
    (certify : Primrec₂ fun x (u : ℕ × Pool) => f x (.certify u.1 u.2))
    (enroll : Primrec fun x => f x .enroll)
    (post : Primrec₂ fun x (u : ℕ × ℕ × Pool) => f x (.post u.1 u.2.1 u.2.2))
    (offer : Primrec₂ fun x (u : ℕ × Fin n × Pool) => f x (.offer u.1 u.2.1 u.2.2))
    (test : Primrec₂ fun x i => f x (.test i))
    (read : Primrec fun x => f x .read) :
    Primrec₂ f := by
  have p : Primrec₂ fun x (d : Message.Data n) => f x (Message.unpack d) :=
    sumBranches put (sumBranches certify
      (sumBranches (enroll.comp₂ Primrec₂.left) (sumBranches post (sumBranches offer
        (sumBranches test (read.comp₂ Primrec₂.left))))))
  exact (p.comp₂ Primrec₂.left (pack.comp₂ Primrec₂.right)).of_eq fun _ m => by cases m <;> rfl

namespace Record

theorem item : Primrec (Message.item (n := n)) :=
  (projectMsg (X := Unit) (fun _ => Message.item (n := n))
    (singleton.comp₂ Primrec₂.right) (Primrec₂.const ∅) (const ∅)
    (Primrec₂.const ∅) (Primrec₂.const ∅) (Primrec₂.const ∅) (const ∅)).comp
      (const ()) Primrec.id

theorem certificate : Primrec (Message.certificate (n := n)) :=
  (projectMsg (X := Unit) (fun _ => Message.certificate (n := n))
    (Primrec₂.const ∅) (snd.comp₂ Primrec₂.right) (const ∅)
    ((snd.comp snd).comp₂ Primrec₂.right) (Primrec₂.const ∅)
    (Primrec₂.const ∅) (const ∅)).comp (const ()) Primrec.id

theorem credit : Primrec₂ (Message.credit (n := n)) := by
  apply projectMsg
  · exact Primrec₂.const 0
  · exact Primrec₂.mk <| ite (nat_le.comp (fst.comp snd) fst)
      (card.comp (snd.comp snd)) (const 0)
  · exact const 0
  · exact Primrec₂.mk <| ite (nat_le.comp (fst.comp snd) fst)
      (card.comp (snd.comp (snd.comp snd))) (const 0)
  · exact Primrec₂.const 0
  · exact Primrec₂.const 0
  · exact const 0

theorem bid : Primrec₂ (Message.bid (n := n)) := by
  apply projectMsg
  · exact Primrec₂.const 0
  · exact Primrec₂.const 0
  · exact const 0
  · exact Primrec₂.mk <| ite (Primrec.eq.comp (fst.comp snd) fst)
      (nat_add.comp (Primrec₂.natPair.comp (fst.comp (snd.comp snd))
        (card.comp (snd.comp (snd.comp snd)))) (const 1)) (const 0)
  · exact Primrec₂.const 0
  · exact Primrec₂.const 0
  · exact const 0

theorem ad : Primrec₂ fun (v : ℕ × Fin n) m => Message.ad v.1 v.2 m := by
  apply projectMsg
  · exact Primrec₂.const ∅
  · exact Primrec₂.const ∅
  · exact const ∅
  · exact Primrec₂.const ∅
  · exact Primrec₂.mk <| ite ((Primrec.eq.comp (fst.comp snd) (fst.comp fst)).and
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (snd.comp fst)))
      (snd.comp (snd.comp snd)) (const ∅)
  · exact Primrec₂.const ∅
  · exact const ∅

theorem put : Primrec (Message.put (n := n)) := unpack.comp sumInl

theorem certify : Primrec₂ (Message.certify (n := n)) :=
  Primrec₂.mk <| unpack.comp (sumInr.comp sumInl)

theorem post : Primrec (fun u : ℕ × ℕ × Pool => Message.post (n := n) u.1 u.2.1 u.2.2) :=
  unpack.comp (sumInr.comp (sumInr.comp (sumInr.comp sumInl)))

theorem offer : Primrec (fun u : ℕ × Fin n × Pool => Message.offer u.1 u.2.1 u.2.2) :=
  unpack.comp (sumInr.comp (sumInr.comp (sumInr.comp (sumInr.comp sumInl))))

theorem test : Primrec (Message.test (n := n)) :=
  unpack.comp (sumInr.comp (sumInr.comp (sumInr.comp (sumInr.comp (sumInr.comp sumInl)))))

end Record
end CommonTwoQueueImpl.Effective
