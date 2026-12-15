module

public import CommonTwoQueueImpl.Effective.Formats
public import CommonTwoQueueImpl.Effective.Interface
public import CommonTwoQueueImpl.Pack

/-!
# Effective address and register translations
-/

@[expose] public section

namespace CommonTwoQueueImpl.Effective

variable {n : ℕ} {M L K V : Type}

open Primrec

def address : Log.Address n ≃ Fin n ⊕ ℕ ⊕ (ℕ × ℕ × Fin n) where
  toFun
    | .news i => .inl i
    | .level k => .inr (.inl k)
    | .mark k l i => .inr (.inr (k,l,i))
  invFun
    | .inl i => .news i
    | .inr (.inl k) => .level k
    | .inr (.inr (k,l,i)) => .mark k l i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | (_ | _)) <;> rfl

scoped instance : Primcodable (Log.Address n) := Primcodable.ofEquiv _ address

theorem register : Primrec (address (n := n)).symm := of_equiv_symm

theorem location : Primrec (Log.location (n := n)) := by
  let mark (v : ℕ × ℕ × Fin n) := Nat.pair 2 (Nat.pair (Nat.pair v.1 v.2.1) v.2.2.val)
  have hm : Primrec mark := Primrec₂.natPair.comp (const 2)
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp fst (fst.comp snd)) (fin_val.comp (snd.comp snd)))
  have hr : Primrec (fun v : ℕ ⊕ (ℕ × ℕ × Fin n) => v.elim (Nat.pair 1) mark) :=
    casesSum Primrec.id ((Primrec₂.natPair.comp (const 1) Primrec.id).comp₂ Primrec₂.right)
      (hm.comp₂ Primrec₂.right)
  apply (casesSum (of_equiv (e := address (n := n)))
    ((Primrec₂.natPair.comp (const 0) fin_val).comp₂ Primrec₂.right)
    (hr.comp₂ Primrec₂.right)).of_eq
  intro x; cases x <;> rfl

theorem index : Primrec Log.index := Primrec₂.natPair.comp fst snd

def cell : Log.Cell n M ≃ Log.View n M × Log.View n M × Log.Sheet n M where
  toFun c := (c.now, c.help, c.reports)
  invFun u := ⟨u.1, u.2.1, u.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Primcodable M] [DecidableEq M]

scoped instance : Primcodable (Log.Cell n M) := Primcodable.ofEquiv _ cell

theorem cell_pr : Primrec (cell (n := n) (M := M)) := of_equiv
theorem packCell : Primrec (cell (n := n) (M := M)).symm := of_equiv_symm

instance [Codec M] [Format M] : Format (Log.Cell n M) :=
  Format.lift (f := cell (n := n) (M := M)) (g := fun d => some (cell.symm d))
    (fun _ => rfl) cell_pr (option_some.comp packCell)

def message : Message n ≃ Message.Data n where
  toFun := Message.pack
  invFun := Message.unpack
  left_inv m := by cases m <;> rfl
  right_inv d := by rcases d with (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> rfl

scoped instance : Primcodable (Message n) := Primcodable.ofEquiv _ message

theorem pack : Primrec (Message.pack (n := n)) := of_equiv (e := message)
theorem unpack : Primrec (Message.unpack (n := n)) := of_equiv_symm (e := message)

instance : Format (Message n) :=
  Format.lift (fun m => by cases m <;> rfl) pack (option_some.comp unpack)

variable [Codec V] [Inhabited V] [Primcodable V] [Format V] [Primcodable L] [Primcodable K]

omit [Inhabited V] in
theorem store : Primrec (Wire.store (V := V)) :=
  list_cons.comp (const true) Format.emit

theorem restore : Primrec (Wire.restore (V := V)) := by
  have h : Primrec fun u : Bool × Bits =>
      ((Codec.read (α := V) u.2).map Prod.fst).getD default :=
    option_getD.comp ((option_map₁ fst).comp (Format.read.comp snd)) (const default)
  apply (list_casesOn (@Primrec.id Bits _) (const default) (h.comp₂ Primrec₂.right)).of_eq
  intro s
  cases s <;> rfl

theorem reply : Primrec (Wire.reply (V := V)) := (restore.comp fst).pair snd

omit [Inhabited V] in
theorem raw {c : Layout L K} (ha : Primrec c.address) (hi : Primrec c.index) :
    Primrec (Wire.command (V := V) c) := by
  have hr : Primrec (fun v : (L × V) ⊕ K =>
      v.elim (fun w => RAM.Op.write (c.address w.1) (Wire.store w.2))
        (fun k => RAM.Op.test (c.index k))) :=
    casesSum Primrec.id
      ((write.comp (ha.comp fst) (store.comp snd)).comp₂ Primrec₂.right)
      ((test.comp hi).comp₂ Primrec₂.right)
  apply (casesSum op_pr ((read.comp ha).comp₂ Primrec₂.right)
    (hr.comp₂ Primrec₂.right)).of_eq
  intro q; cases q <;> rfl

theorem compile {c : Layout L K} {d : Driver n (RAM.Op L K V) (V × Bool)}
    (ha : Primrec c.address) (hi : Primrec c.index) (hd : Local d) :
    ActionRule (Wire.compile c d) := by
  apply actionRule
  unfold Local at hd
  exact mapSum (hd.comp (fst.pair ((fst.comp snd).pair
    (list_map (snd.comp snd) (reply.comp₂ Primrec₂.right)))))
    Primrec.id (raw ha hi)

end CommonTwoQueueImpl.Effective
