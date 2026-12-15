module

public import CommonTwoQueueImpl.Effective.Bits
public import CommonTwoQueueImpl.Effective.Sets
public import CommonTwoQueueImpl.Codec

/-!
# Effectiveness of the self-delimiting wire format

These lemmas cover all inputs to the decoders, including malformed
payloads. For lists the number of remaining bits bounds the fuel.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

class Format (α : Type) [Primcodable α] [Codec α] : Prop where
  emit : Primrec (Codec.emit (α := α))
  read : Primrec (Codec.read (α := α))

namespace Format

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem lift [Codec β] [Format β] {f : α → β} {g : β → Option α}
    (inv : ∀ a, g (f a) = some a) (hf : Primrec f) (hg : Primrec g) :
    letI := Codec.lift f g inv
    Format α :=
  letI := Codec.lift f g inv
  ⟨(emit (α := β)).comp hf, option_bind (read (α := β)) (Primrec₂.mk <| option_bind (hg.comp (fst.comp snd))
    (Primrec₂.mk <| option_some.comp (snd.pair (snd.comp (snd.comp fst)))))⟩

instance : Format Unit :=
  ⟨const [], option_some.comp ((const ()).pair Primrec.id)⟩

instance : Format Bool where
  emit := list_cons.comp Primrec.id (const [])
  read := (list_casesOn (@Primrec.id Bits _) (const none)
    (option_some.comp₂ Primrec₂.right)).of_eq fun s => by cases s <;> rfl

variable [Codec α] [Codec β] [Format α] [Format β]

instance : Format (α × β) where
  emit := list_append.comp (emit.comp fst) (emit.comp snd)
  read := option_bind read (Primrec₂.mk <| option_bind (read.comp (snd.comp snd))
    (Primrec₂.mk <| option_some.comp
      (((fst.comp (snd.comp fst)).pair (fst.comp snd)).pair (snd.comp snd))))

instance : Format (α ⊕ β) where
  emit := (casesSum (@Primrec.id (α ⊕ β) _)
    ((list_cons.comp (const false) (emit (α := α))).comp₂ Primrec₂.right)
    ((list_cons.comp (const true) (emit (α := β))).comp₂ Primrec₂.right)).of_eq
      fun x => by cases x <;> rfl
  read := by
    let step (u : Bool × Bits) : Option ((α ⊕ β) × Bits) :=
      bif u.1 then (Codec.read (α := β) u.2).map fun v => (.inr v.1, v.2)
      else (Codec.read (α := α) u.2).map fun v => (.inl v.1, v.2)
    have h : Primrec step := cond fst
      ((option_map₁ ((sumInr.comp fst).pair snd)).comp (read.comp snd))
      ((option_map₁ ((sumInl.comp fst).pair snd)).comp (read.comp snd))
    apply (list_casesOn (@Primrec.id Bits _) (const none) (h.comp₂ Primrec₂.right)).of_eq
    rintro (_ | ⟨_ | _, s⟩) <;> rfl

theorem put : Primrec (Codec.putList (α := α)) := by
  let step (u : α × Bits) := true :: (Codec.emit u.1 ++ u.2)
  have h : Primrec step := list_cons.comp (const true) (list_append.comp (emit.comp fst) snd)
  apply (list_foldr (@Primrec.id (List α) _) (const [false]) (h.comp₂ Primrec₂.right)).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun s => step (a, s)) ih

theorem get : Primrec₂ (Codec.getList (α := α)) := by
  let next (u : ℕ × Bits) :=
    if u.1 = 0 then none else
    bif u.2.headI then (Codec.read (α := α) u.2.tail).map (fun v => (u.1 - 1, v.2))
    else none
  let step (u : ℕ × Bits) (r : Option (Option (List α × Bits))) :=
    some (if u.1 = 0 then none else if u.2 = [] then none else
    bif u.2.headI then (Codec.read (α := α) u.2.tail).bind fun v =>
      (r.bind id).map fun w => (v.1 :: w.1, w.2)
    else some ([], u.2.tail))
  have hn : Primrec next := ite (Primrec.eq.comp fst (const 0)) (const none)
    (cond (list_headI.comp snd)
      (option_map ((read (α := α)).comp (list_tail.comp snd))
        (Primrec₂.mk <| (nat_sub.comp (fst.comp fst) (const 1)).pair (snd.comp snd)))
      (const none))
  have hs : Primrec₂ step := Primrec₂.mk <| option_some.comp
    (ite (Primrec.eq.comp (fst.comp fst) (const 0)) (const none)
      (ite (Primrec.eq.comp (snd.comp fst) (const [])) (const none)
        (cond (list_headI.comp (snd.comp fst))
          (option_bind ((read (α := α)).comp (list_tail.comp (snd.comp fst)))
            (Primrec₂.mk <| option_map (option_bind (snd.comp fst) Primrec₂.right)
              (Primrec₂.mk <| (list_cons.comp (fst.comp (snd.comp fst))
                (fst.comp snd)).pair (snd.comp snd))))
          (option_some.comp ((const []).pair (list_tail.comp (snd.comp fst)))))))
  apply Primrec₂.mk
  apply recurse _ fst hn hs
  · rintro ⟨_ | n, s⟩ v h
    · contradiction
    simp [next, Bool.cond_eq_ite] at h
    obtain ⟨_, a, b, _, rfl⟩ := h
    exact Nat.lt_succ_self _
  · rintro ⟨_ | n, s⟩
    · rfl
    cases s with
    | nil => rfl
    | cons b s =>
      cases b
      · rfl
      · simp only [step, next, Nat.succ_ne_zero, ↓reduceIte, List.cons_ne_nil,
          List.headI_cons, List.tail_cons, Bool.cond_true, Nat.add_sub_cancel,
          Codec.getList]
        cases Codec.read (α := α) s with
        | none => rfl
        | some v =>
          change some ((Codec.getList (α := α) n v.2).map
            (fun w => (v.1 :: w.1, w.2))) = some ((Codec.getList (α := α) n v.2).bind
              (fun w => some (v.1 :: w.1, w.2)))
          cases Codec.getList (α := α) n v.2 <;> rfl

instance : Format (List α) := ⟨put, get.comp list_length Primrec.id⟩

instance : Format ℕ :=
  lift _ bits (option_some.comp (number 0))

theorem finRead {n : ℕ} : Primrec (fun k : ℕ => if h : k < n then some (⟨k, h⟩ : Fin n)
    else none) := by
  apply (ite (nat_lt.comp Primrec.id (const n)) (Primrec.decode (α := Fin n))
    (const none)).of_eq
  intro k
  by_cases h : k < n
  · simp only [id, h, ↓reduceDIte, ↓reduceIte]
    exact Encodable.encodek (⟨k, h⟩ : Fin n)
  · simp [h]

instance {n : ℕ} : Format (Fin n) :=
  lift _ fin_val finRead

instance [DecidableEq α] : Format (Finset α) := by
  let : LinearOrder α := LinearOrder.lift' Codec.emit Codec.injective
  have cmp : PrimrecRel ((· ≤ ·) : α → α → Prop) :=
    lex.comp₂ (emit.comp₂ Primrec₂.left) (emit.comp₂ Primrec₂.right)
  exact lift (fun _ => by rw [Finset.sort_toFinset]) (sort cmp) (option_some.comp toSet)

end Format
end CommonTwoQueueImpl.Effective
