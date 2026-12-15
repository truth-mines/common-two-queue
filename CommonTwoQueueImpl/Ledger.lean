module

public import CommonTwoQueueImpl.Score

/-!
# Removal numbers and empty witnesses

The state here is a projection of a collection of records. 'count' counts
enrollments. 'credit i' is the maximum size of a certified prefix at
enrollment i. 'table' records the bids already posted. This projection
contains no order of publication.

A removal attempt makes two updates. It enrolls, computing a lower bound
from its own view, then publishes the bid and certifies the availability
of its observed prefix. An enqueue can also publish a certificate.

The potential 'debt' controls the number of failed attempts in *any*
interval with no saturated enrollment. It is at most the number of
outstanding attempts at the start of the interval. This is the reason
for retrying before returning empty.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset Parking

@[ext] structure Ledger where
  count : ℕ
  credit : ℕ → ℕ
  table : Table

inductive Update where
  | idle
  | enroll
  | certify (index size : ℕ)
  | post (index : ℕ) (bid : Bid)
  deriving DecidableEq, Repr

namespace Ledger

def init : Ledger := ⟨0, fun _ => 0, fun _ => none⟩

def raise (q : ℕ → ℕ) (i a j : ℕ) := if i ≤ j then max (q j) a else q j

def record (d : Ledger) (u : Update) : Ledger :=
  match u with
  | .idle => d
  | .enroll => {d with count := d.count + 1}
  | .certify i a => {d with credit := raise d.credit i a}
  | .post i b =>
    ⟨d.count, raise d.credit i b.upper, fun j => if i = j then some b else d.table j⟩

def guard (d : Ledger) : ℕ := score d.credit d.count
def limit (d : Ledger) : ℕ := d.credit d.count
def slots (d : Ledger) : Slots := occupied d.table d.count
def waiting (d : Ledger) : ℕ := missing d.table d.count
def debt (d : Ledger) : ℕ := d.slots.card + d.waiting - d.guard

def grant (d : Ledger) (i : ℕ) (b : Bid) : Option ℕ :=
  if (d.record (.post i b)).slots = d.slots then none else some (free d.slots b.lower)

def Saturated (d : Ledger) (u : Update) : Prop := u = .enroll ∧ d.guard = d.limit

def failures (d : Ledger) (u : Update) : ℕ :=
  match u with
  | .post i b => if d.grant i b = none then 1 else 0
  | _ => 0

/-- 'cap i' is the actual size of the prefix seen by enrollment i. For
future indices it is the number of items enrolled so far. Neither an
unpublished bid nor the function cap is read by the protocol. -/
structure Valid (cap : ℕ → ℕ) (d : Ledger) : Prop where
  cap_mono : Monotone cap
  credit_mono : Monotone d.credit
  safe : ∀ i, d.credit i ≤ cap i
  fresh : ∀ i, d.count ≤ i → d.table i = none
  accurate : Accurate d.credit d.table d.count

/-- Side conditions checked when connecting the projection to the two
shared steps of each operation. -/
def Enabled (cap : ℕ → ℕ) (d : Ledger) : Update → Prop
  | .idle | .enroll => True
  | .certify i a => a ≤ cap i
  | .post i b => i < d.count ∧ d.table i = none ∧
      b.upper = cap i ∧ b.lower ≤ score d.credit i

variable {cap : ℕ → ℕ} {d : Ledger} {u : Update} {i a : ℕ} {b : Bid}

theorem init_valid : Valid (fun _ => 0) init := by
  refine ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl,
    fun _ _ => rfl, fun _ h => ?_⟩
  exact False.elim (Nat.not_lt_zero _ h)

theorem raise_mono {q : ℕ → ℕ} (h : Monotone q) (j r : ℕ) :
    Monotone (raise q j r) := by
  intro x y le
  have := h le
  unfold raise
  split_ifs <;> omega

theorem credit_le (d : Ledger) (u : Update) (j : ℕ) :
    d.credit j ≤ (d.record u).credit j := by
  cases u <;> simp [record, raise] <;> split <;> omega

theorem Valid.promise (h : Valid cap d) (v : ℕ) :
    Valid (raise cap d.count v) d := by
  refine ⟨raise_mono h.cap_mono _ _, h.credit_mono, fun j => ?_, h.fresh, h.accurate⟩
  have := h.safe j
  unfold raise
  split <;> omega

theorem Valid.exact (h : Valid cap d) {j : ℕ} {b' : Bid} (hj : j < d.count)
    (e : d.table j = some b') (z : b'.upper = cap j) :
    d.credit j = cap j := (h.accurate j hj b' e).2.symm.trans z

/-- Once a bid is posted, the certified size at that index is exact. -/
structure Sound (cap : ℕ → ℕ) (d : Ledger) : Prop extends Valid cap d where
  published : ∀ i b, d.table i = some b → b.upper = cap i

theorem init_sound : Sound (fun _ => 0) init :=
  ⟨init_valid, fun _ _ h => by cases h⟩

theorem Sound.promise (h : Sound cap d) (v : ℕ) :
    Sound (raise cap d.count v) d := by
  refine ⟨h.toValid.promise v, fun j b' e => ?_⟩
  have ne : ¬d.count ≤ j := fun le => by rw [h.fresh j le] at e; cases e
  simpa only [raise, ite_eq_right ne] using h.published j b' e

private theorem Sound.old_credit (h : Sound cap d) {j : ℕ} {b' : Bid}
    (hj : j < d.count) (p : d.table j = some b') (v : a ≤ cap i) :
    b'.upper = raise d.credit i a j := by
  have eq := h.exact hj p (h.published _ _ p)
  rw [h.published _ _ p]
  unfold raise
  split
  · next le => have := h.cap_mono le; omega
  · exact eq.symm

private theorem Sound.upper (h : Sound cap d) (v : a ≤ cap i) (j : ℕ) :
    raise d.credit i a j ≤ cap j := by
  have := h.safe j
  unfold raise
  split
  · next le => have := h.cap_mono le; omega
  · assumption

theorem Sound.record (h : Sound cap d) (v : d.Enabled cap u) :
    Sound cap (d.record u) := by
  have inc := score_mono (d.credit_le u)
  cases u with
  | idle => exact h
  | enroll =>
    refine ⟨⟨h.cap_mono, h.credit_mono, h.safe, fun j hj =>
      h.fresh j (Nat.le_of_succ_le hj), fun j hj b' e => ?_⟩, h.published⟩
    change j < d.count + 1 at hj
    by_cases eq : j = d.count
    · subst j
      change d.table d.count = some b' at e
      rw [h.fresh _ le_rfl] at e
      cases e
    · exact h.accurate _ (by omega) _ e
  | certify i a =>
    refine ⟨⟨h.cap_mono, raise_mono h.credit_mono i a, h.upper v, h.fresh,
      fun j hj b' p => ?_⟩, h.published⟩
    exact ⟨(h.accurate j hj b' p).1.trans (inc j), h.old_credit hj p v⟩
  | post i b =>
    obtain ⟨lt, _, up, lo⟩ := v
    refine ⟨⟨h.cap_mono, raise_mono h.credit_mono i b.upper, h.upper up.le,
      fun j hj => ?_, fun j hj b' e => ?_⟩, fun j b' e => ?_⟩
    · change d.count ≤ j at hj
      simpa only [Ledger.record, ite_eq_right (show ¬i = j by omega)] using h.fresh j hj
    · simp only [Ledger.record] at e
      split at e
      · next eq =>
          subst j
          cases e
          exact ⟨lo.trans (inc i), by simp [Ledger.record, raise, max_eq_right
            (show d.credit i ≤ b.upper by rw [up]; exact h.safe _)]⟩
      · exact ⟨(h.accurate j hj b' e).1.trans (inc j), h.old_credit hj e up.le⟩
    · simp only [Ledger.record] at e
      split at e
      · next eq => subst j; cases e; exact up
      · exact h.published _ _ e


theorem Valid.guard_le (h : Valid cap d) : d.guard ≤ d.limit :=
  score_le h.credit_mono _

theorem Valid.slots_le (h : Valid cap d) : d.slots ⊆ range d.guard :=
  (bounds h.accurate).1

theorem Valid.all_issued (h : Valid cap d) (w : d.waiting = 0) :
    d.slots = range d.guard := complete h.accurate w

theorem Valid.debt_le (h : Valid cap d) : d.debt ≤ d.waiting := by
  have le : d.slots.card ≤ d.guard := (score_sandwich h.accurate).1
  unfold debt
  omega

theorem guard_mono (d : Ledger) (u : Update) : d.guard ≤ (d.record u).guard := by
  have h := score_mono (d.credit_le u) d.count
  cases u with
  | enroll => exact score_step _ _
  | _ => exact h

theorem Valid.enroll_strict (h : Valid cap d) (e : ¬d.Saturated .enroll) :
    d.guard + 1 = (d.record .enroll).guard := by
  have a : d.guard < d.limit :=
    lt_of_le_of_ne h.guard_le fun eq => e ⟨rfl, eq⟩
  change d.guard + 1 = score d.credit (d.count + 1)
  change score d.credit d.count < d.credit d.count at a
  rw [score, ite_eq_left a]
  rfl

theorem Enabled.delta (v : d.Enabled cap (.post i b)) :
    Delta b.lower d.slots (d.record (.post i b)).slots := by
  obtain ⟨lt, empty, _, _⟩ := v
  exact insert_post lt empty (by simp [record]) (fun j ne => by simp [record, Ne.symm ne])

theorem Enabled.missing_post (v : d.Enabled cap (.post i b)) :
    d.waiting = (d.record (.post i b)).waiting + 1 := by
  obtain ⟨lt, empty, _, _⟩ := v
  exact Parking.missing_post lt empty (b := b) (by simp [record])
    (fun j ne => by simp [record, Ne.symm ne])

theorem Valid.slots_mono (h : Valid cap d) (v : d.Enabled cap u) :
    d.slots ⊆ (d.record u).slots := by
  cases u with
  | idle | certify => exact Subset.refl _
  | enroll => simp [slots, Ledger.record, occupied, h.fresh _ le_rfl]
  | post i b => exact (Enabled.delta v).subset

theorem Enabled.granted (v : d.Enabled cap (.post i b)) {r : ℕ}
    (e : d.grant i b = some r) :
    r = free d.slots b.lower ∧ r ∉ d.slots ∧
    (d.record (.post i b)).slots = insert r d.slots := by
  unfold grant at e
  split at e
  · contradiction
  · next ne =>
      cases e
      exact ⟨rfl, unused _ _, (Enabled.delta v).resolve_left ne⟩

theorem Valid.new_slot (h : Valid cap d) (v : d.Enabled cap u) {r : ℕ}
    (hr : r ∈ (d.record u).slots) (old : r ∉ d.slots) :
    ∃ j a, u = .post j a ∧ d.grant j a = some r := by
  cases u with
  | idle | certify => exact False.elim (old hr)
  | enroll =>
    simp only [slots, record, occupied, h.fresh _ le_rfl] at hr
    exact False.elim (old hr)
  | post j a =>
    refine ⟨j, a, rfl, ?_⟩
    have ne : (d.record (.post j a)).slots ≠ d.slots := fun e => old (e ▸ hr)
    have add := (Enabled.delta v).resolve_left ne
    rw [add, mem_insert] at hr
    rw [grant, ite_eq_right ne, hr.resolve_right old]

/-- At each step without an empty witness, failures are paid for by a
decrease of the potential. Other processes may take arbitrarily many steps. -/
theorem Sound.pay (h : Sound cap d) (v : d.Enabled cap u) (ns : ¬d.Saturated u) :
    (d.record u).debt + d.failures u ≤ d.debt := by
  have g := d.guard_mono u
  have bound : (d.record u).guard ≤ (d.record u).slots.card + (d.record u).waiting :=
    (score_sandwich (h.record v).accurate).2
  unfold debt
  cases u with
  | idle => exact le_rfl
  | certify j r =>
    change d.slots.card + d.waiting - _ + 0 ≤ _
    omega
  | enroll =>
    have e := h.enroll_strict ns
    have sw : (d.record .enroll).slots = d.slots := by
      simp [slots, Ledger.record, occupied, h.fresh _ le_rfl]
    have mw : (d.record .enroll).waiting = d.waiting + 1 := by
      simp [waiting, Ledger.record, missing, h.fresh _ le_rfl]
    rw [sw, mw]
    simp only [failures]
    omega
  | post j r =>
    have dec := Enabled.missing_post v
    have add := (Enabled.delta v).card
    by_cases eq : (d.record (.post j r)).slots = d.slots
    · have eqc := congrArg Finset.card eq
      have f : d.failures (.post j r) = 1 := by simp [failures, grant, eq]
      rw [f]
      omega
    · have f : d.failures (.post j r) = 0 := by simp [failures, grant, eq]
      rw [f]
      omega

end Ledger
end CommonTwoQueueImpl
