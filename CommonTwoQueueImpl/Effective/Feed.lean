module

public import CommonTwoQueueImpl.Effective.Messages

/-!
# Effective observation of a log prefix
-/

public section

namespace CommonTwoQueueImpl.Effective.Observed

open Primrec

attribute [local irreducible] Primrec

variable {n : ℕ}

theorem items : Primrec (Feed.items (n := n)) :=
  combine Primrec.id ((Record.item.comp snd).comp₂ Primrec₂.right)

theorem views : Primrec (Feed.views (n := n)) :=
  ins.comp (const ∅) (image Primrec.id ((Record.certificate.comp snd).comp₂ Primrec₂.right))

theorem count : Primrec fun v : Feed n => v.ledger.count :=
  card.comp (filter Primrec.id (Primrec.eq.comp₂ (snd.comp₂ Primrec₂.right)
    (Primrec₂.const Message.enroll)))

theorem credit : Primrec₂ fun (v : Feed n) j => v.ledger.credit j :=
  Primrec₂.mk <| sup fst (Record.credit.comp₂ (snd.comp₂ Primrec₂.left)
    (snd.comp₂ Primrec₂.right))

theorem decodeBid : Primrec Feed.decodeBid := by
  apply (nat_casesOn Primrec.id (const none)
    ((option_some.comp (interval.comp unpair)).comp₂ Primrec₂.right)).of_eq
  rintro (_ | k) <;> rfl

theorem table : Primrec₂ fun (v : Feed n) j => v.ledger.table j :=
  Primrec₂.mk <| decodeBid.comp (sup fst (Record.bid.comp₂ (snd.comp₂ Primrec₂.left)
    (snd.comp₂ Primrec₂.right)))

theorem guard : Primrec fun v : Feed n => v.ledger.guard :=
  (score credit).comp Primrec.id count

theorem waiting : Primrec fun v : Feed n => v.ledger.waiting :=
  (missing table).comp Primrec.id count

theorem slots : Primrec fun v : Feed n => v.ledger.slots :=
  (occupied table).comp Primrec.id count

theorem ad : Primrec₂ fun (v : Feed n) (w : ℕ × Fin n) => v.ad w.1 w.2 :=
  Primrec₂.mk <| combine fst (Record.ad.comp₂ (snd.comp₂ Primrec₂.left)
    (snd.comp₂ Primrec₂.right))

theorem taken : Primrec₂ (Feed.taken (n := n)) :=
  Primrec₂.mk <| (someMem fst (Primrec.eq.comp₂ (snd.comp₂ Primrec₂.right)
    ((Record.test.comp snd).comp₂ Primrec₂.left))).decide

theorem grant : Primrec (fun u : Feed n × ℕ × Bid => u.1.ledger.grant u.2.1 u.2.2) := by
  let t (u : Feed n × ℕ × Bid) (j : ℕ) :=
    if u.2.1 = j then some u.2.2 else u.1.ledger.table j
  have ht : Primrec₂ t := Primrec₂.mk <| ite
    (Primrec.eq.comp (fst.comp (snd.comp fst)) snd)
    (option_some.comp (snd.comp (snd.comp fst))) (table.comp (fst.comp fst) snd)
  exact ite (Primrec.eq.comp ((occupied ht).comp Primrec.id (count.comp fst)) (slots.comp fst))
    (const none) (option_some.comp (free.comp (slots.comp fst) (lower.comp (snd.comp snd))))

end CommonTwoQueueImpl.Effective.Observed
