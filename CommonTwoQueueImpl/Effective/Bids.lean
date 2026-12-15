module

public import CommonTwoQueueImpl.Effective.Collections
public import CommonTwoQueueImpl.Effective.Recursion
public import CommonTwoQueueImpl.Ledger

/-!
# Effective priority replay

The free-slot search is a bounded search even on arbitrary inputs.
Only evaluation at a numeric index is required of a bid table and a
credit function. Neither is used as an oracle.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

open Primrec Parking

def bid : Bid ≃ ℕ × ℕ where
  toFun b := (b.lower, b.upper)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

scoped instance : Primcodable Bid := Primcodable.ofEquiv _ bid

theorem interval : Primrec bid.symm := of_equiv_symm
theorem lower : Primrec Bid.lower := fst.comp (of_equiv (e := bid))
theorem upper : Primrec Bid.upper := snd.comp (of_equiv (e := bid))

theorem free : Primrec₂ Parking.free := by
  let bound (u : Slots × ℕ) := u.2 + u.1.sup id + 1
  have hb : Primrec bound :=
    nat_add.comp (nat_add.comp snd (sup fst Primrec₂.right)) (const 1)
  have hc : PrimrecPred (fun u : (Slots × ℕ) × ℕ =>
      ∀ k ∈ List.range u.2, k < u.1.2 ∨ k ∈ u.1.1) :=
    (PrimrecRel.forall_mem_list (R := fun k (v : Slots × ℕ) => k < v.2 ∨ k ∈ v.1)
      ((nat_lt.comp fst (snd.comp snd)).or (mem.comp fst (fst.comp snd)))).comp
      (list_range.comp snd) fst
  apply Primrec₂.mk
  apply of_graph ⟨bound, hb, ?_⟩
  · have g := ((nat_le.comp (snd.comp fst) snd).and
      ((mem.comp snd (fst.comp fst)).not.and hc))
    apply PrimrecPred.of_eq g
    rintro ⟨⟨s,l⟩,r⟩
    simp only [List.mem_range]
    constructor
    · rintro ⟨h, e, full⟩
      apply Nat.le_antisymm (Parking.first h e)
      by_contra! a
      exact (full _ a).elim (not_lt.mpr (Parking.lower_le s l)) (Parking.unused s l)
    · intro e
      subst r
      exact ⟨Parking.lower_le s l, Parking.unused s l,
        fun k h => (lt_or_ge k l).imp_right fun a => Parking.covered a h⟩
  · rintro ⟨s,l⟩
    change Parking.free s l ≤ l + s.sup id + 1
    apply Parking.first (by omega)
    intro h
    have le : l + s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) h
    omega

theorem put : Primrec₂ Parking.put := by
  have hp := free.comp fst (lower.comp snd)
  exact Primrec₂.mk <| ite (nat_lt.comp hp (upper.comp snd)) (ins.comp hp fst) fst

variable {X : Type} [Primcodable X]

theorem occupied {t : X → Table} (ht : Primrec₂ t) :
    Primrec₂ fun x k => Parking.occupied (t x) k := by
  let step (x : X) (v : ℕ × Slots) : Slots := (t x v.1).casesOn v.2 (Parking.put v.2)
  have h : Primrec₂ step := Primrec₂.mk <| option_casesOn (ht.comp fst (fst.comp snd))
    (snd.comp snd) (put.comp₂ ((snd.comp snd).comp₂ Primrec₂.left) Primrec₂.right)
  apply ascending _ (const ∅) h (fun _ => rfl)
  intro x i
  rw [Parking.occupied]
  unfold step
  cases t x i <;> rfl

theorem missing {t : X → Table} (ht : Primrec₂ t) :
    Primrec₂ fun x k => Parking.missing (t x) k := by
  let step (x : X) (v : ℕ × ℕ) := if t x v.1 = none then v.2 + 1 else v.2
  have h : Primrec₂ step := Primrec₂.mk <| ite
    (Primrec.eq.comp (ht.comp fst (fst.comp snd)) (const none))
    (nat_add.comp (snd.comp snd) (const 1)) (snd.comp snd)
  apply ascending _ (const 0) h (fun _ => rfl)
  intro x i
  rw [Parking.missing]
  simp only [step]
  cases t x i <;> simp

theorem score {q : X → ℕ → ℕ} (hq : Primrec₂ q) :
    Primrec₂ fun x k => Parking.score (q x) k := by
  let step (x : X) (v : ℕ × ℕ) := if v.2 < q x v.1 then v.2 + 1 else v.2
  have h : Primrec₂ step := Primrec₂.mk <| ite
    (nat_lt.comp (snd.comp snd) (hq.comp fst (fst.comp snd)))
    (nat_add.comp (snd.comp snd) (const 1)) (snd.comp snd)
  exact ascending _ (const 0) h (fun _ => rfl) (fun _ _ => rfl)

end CommonTwoQueueImpl.Effective
