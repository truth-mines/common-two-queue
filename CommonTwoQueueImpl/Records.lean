module

public import CommonTwoQueueImpl.LinearLog
public import CommonTwoQueueImpl.Witness
public import CommonTwoQueueImpl.Probe
public import CommonTwoQueueImpl.Binary

/-!
# Queue requests and shared records

An occurrence encodes both a unique process-local invocation name and
its binary payload. All shared updates are ordinary contributions to the
unordered log. In particular no operation reads the insertion order of
the records. The ledger, the family of published prefixes and the visible
parts of the probe board are functions of this finite set alone.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

inductive Request where
  | enqueue (value : Bits)
  | dequeue
  deriving DecidableEq, Repr, Inhabited

inductive Answer where
  | ack
  | item (value : Bits)
  | empty
  deriving DecidableEq, Repr, Inhabited

variable {n : ℕ}

def occurrence (j : Job n) (x : Bits) : ℕ := Nat.pair j.tag (Binary.number x)

def payload (r : ℕ) : Bits := r.unpair.2.bits.dropLast

@[simp] theorem payload_occurrence (j : Job n) (x : Bits) :
    payload (occurrence j x) = x := by simp [payload, occurrence, Binary.recover]

theorem occurrence_inj {i j : Job n} {x y : Bits} (e : occurrence i x = occurrence j y) :
    i = j ∧ x = y := by
  obtain ⟨a, b⟩ := Nat.pair_eq_pair.mp e
  exact ⟨Job.tag_injective a, Binary.number_inj b⟩

inductive Message (n : ℕ) where
  | put (x : ℕ)
  | certify (i : ℕ) (u : Pool)
  | enroll
  | post (i g : ℕ) (u : Pool)
  | offer (x : ℕ) (p : Fin n) (u : Pool)
  | test (x : ℕ)
  | read
  deriving DecidableEq, Inhabited

namespace Message

def update : Message n → Update
  | .certify i u => .certify i u.card
  | .enroll => .enroll
  | .post i g u => .post i ⟨g, u.card⟩
  | _ => .idle

def item : Message n → Pool
  | .put x => {x}
  | _ => ∅

def certificate : Message n → Pool
  | .certify _ u | .post _ _ u => u
  | _ => ∅

def credit (j : ℕ) : Message n → ℕ
  | .certify i u | .post i _ u => if i ≤ j then u.card else 0
  | _ => 0

def bid (j : ℕ) : Message n → ℕ
  | .post i g u => if i = j then Nat.pair g u.card + 1 else 0
  | _ => 0

def ad (x : ℕ) (p : Fin n) : Message n → Pool
  | .offer y q u => if y = x ∧ q = p then u else ∅
  | _ => ∅

end Message

abbrev Feed (n : ℕ) := Log.View n (Message n)
abbrev Client (n : ℕ) (A : Type) := Plan (Message n) (Feed n) A
abbrev Stream (n : ℕ) := Tape (Message n) (Feed n)

namespace Feed

def items (v : Feed n) : Pool := v.biUnion fun a => a.2.item

def views (v : Feed n) : Views := insert ∅ (v.image fun a => a.2.certificate)

/-- Zero codes absence. On program traces there is at most one bid at
each index, so a maximum is a deterministic way of reading it. -/
def decodeBid : ℕ → Option Bid
  | 0 => none
  | b + 1 => some ⟨b.unpair.1, b.unpair.2⟩

def ledger (v : Feed n) : Ledger where
  count := (v.filter fun a => a.2 = .enroll).card
  credit j := v.sup fun a => a.2.credit j
  table j := decodeBid (v.sup fun a => a.2.bid j)

def ad (v : Feed n) (x : ℕ) (p : Fin n) : Pool := v.biUnion fun a => a.2.ad x p

def taken (v : Feed n) (x : ℕ) : Bool := decide (∃ a ∈ v, a.2 = .test x)

/-- Dummy tags suffice to execute the transition on the observed board. -/
def board (v : Feed n) (p : Fin n) : Board n :=
  ⟨v.ad, fun x => if v.taken x then some (p, 0) else none⟩

theorem board_visible (v : Feed n) (p : Fin n) :
    Probe.visible (v.board p) = (v.ad, v.taken) := by
  refine Prod.ext rfl (funext fun x => ?_)
  cases h : v.taken x <;> simp [Probe.visible, board, h]

theorem items_insert (v : Feed n) (j : Job n) (m : Message n) :
    items (insert (j, m) v) = m.item ∪ v.items := by
  simp [items]

theorem views_insert (v : Feed n) (j : Job n) (m : Message n) :
    views (insert (j, m) v) = insert m.certificate v.views := by
  simp [views, insert_comm]

theorem ad_insert (v : Feed n) (j : Job n) (m : Message n) (x : ℕ) (p : Fin n) :
    ad (insert (j, m) v) x p = m.ad x p ∪ v.ad x p := by
  simp [ad]

theorem taken_insert (v : Feed n) (j : Job n) (m : Message n) (x : ℕ) :
    taken (insert (j, m) v) x = (decide (m = .test x) || v.taken x) := by
  rw [Bool.eq_iff_iff]
  simp [taken]

theorem ledger_empty : ledger (∅ : Feed n) = Ledger.init := by
  simp [ledger, Ledger.init, decodeBid]

end Feed
end CommonTwoQueueImpl
