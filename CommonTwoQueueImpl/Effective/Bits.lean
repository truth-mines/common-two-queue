module

public import CommonTwoQueueImpl.Effective.Recursion
public import CommonTwoQueueImpl.Binary
public import Mathlib.Data.List.Lex

/-!
# Primitive recursive binary conversions and comparison
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec

theorem bit : Primrec₂ Nat.bit := by
  refine Primrec₂.mk <| (cond fst (nat_double_succ.comp snd) (nat_double.comp snd)).of_eq ?_
  rintro ⟨_ | _, n⟩ <;> simp [Nat.bit]

theorem number (k : ℕ) : Primrec (fun v : Bits => v.foldr Nat.bit k) :=
  list_foldr Primrec.id (const k) ((Primrec₂.uncurry.mpr bit).comp₂ Primrec₂.right)

theorem bits : Primrec Nat.bits := by
  let next (n : ℕ) := if n = 0 then none else some n.div2
  let step (n : ℕ) (r : Option Bits) :=
    if n = 0 then some [] else r.map (n.bodd :: ·)
  have hn : Primrec next :=
    ite (Primrec.eq.comp Primrec.id (const 0)) (const none) (option_some.comp nat_div2)
  have hs : Primrec₂ step := Primrec₂.mk <| ite (Primrec.eq.comp fst (const 0))
    (const (some [])) (option_map snd
      (list_cons.comp₂ (nat_bodd.comp₂ (fst.comp₂ Primrec₂.left)) Primrec₂.right))
  apply recurse _ Primrec.id hn hs
  · intro x y h
    simp [next, apply_ite (· = some y)] at h
    rcases h with ⟨h, rfl⟩
    simp only [id, Nat.div2_val]
    omega
  · intro n
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b n nz _ =>
      have ne : Nat.bit b n ≠ 0 := by
        by_cases h : n = 0
        · rw [nz h, h]; decide
        · exact Nat.bit_ne_zero _ h
      simp [next, step, ne, Nat.bodd_bit, Nat.div2_bit, Nat.bits_append_bit n b nz]

theorem dropLast {A : Type} [Primcodable A] : Primrec (@List.dropLast A) :=
  (list_take.comp (nat_sub.comp list_length (const 1)) Primrec.id).of_eq
    fun _ => List.dropLast_eq_take.symm

theorem lex : PrimrecRel ((· ≤ ·) : Bits → Bits → Prop) := by
  let step (u : Bits × Bits) : Bool ⊕ (Bits × Bits) :=
    if u.1 = [] then .inl true else if u.2 = [] then .inl false else
      if u.1.headI = u.2.headI then .inr (u.1.tail, u.2.tail) else .inl u.2.headI
  have hs : Primrec step := ite (Primrec.eq.comp fst (const [])) (const (Sum.inl true))
    (ite (Primrec.eq.comp snd (const [])) (const (Sum.inl false))
      (ite (Primrec.eq.comp (list_headI.comp fst) (list_headI.comp snd))
        (sumInr.comp ((list_tail.comp fst).pair (list_tail.comp snd)))
        (sumInl.comp (list_headI.comp snd))))
  apply primrecRel_iff_primrec_decide.mpr
  apply Primrec₂.mk
  apply tail _ (list_length.comp fst) hs
  · rintro ⟨_ | ⟨b, s⟩, t⟩ v h
    · contradiction
    cases t with
    | nil => simp [step] at h
    | cons c t =>
      by_cases e : b = c <;> simp [step, e] at h
      subst v
      simp
  · rintro ⟨s,t⟩
    change (step (s,t)).elim id (fun u => decide (u.1 ≤ u.2)) = decide (s ≤ t)
    cases s with
    | nil => exact (decide_eq_true (le_of_not_gt (List.not_lt_nil t))).symm
    | cons b s =>
      cases t with
      | nil => exact (decide_eq_false (not_le.mpr (List.nil_lt_cons b s))).symm
      | cons c t =>
        cases b <;> cases c <;> simp [step, le_iff_lt_or_eq, List.cons_lt_cons_iff]

end CommonTwoQueueImpl.Effective
