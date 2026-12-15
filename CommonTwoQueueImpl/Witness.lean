module

public import CommonTwoQueueImpl.Ledger
public import Mathlib.Order.Interval.Finset.Nat

/-!
# An exact empty witness after bounded retries

The retry budget can be computed from the first enrollment's response.
Count one more attempt than the number of unposted enrollments in that
response. If they all fail, the operation spans an enrollment at which
the certified number of removals equals the certified number of enqueues.
The enrollment witnessing emptiness may belong to a different process.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset Parking

/-- State at cut t is just before update t. Only cuts through 'length'
and updates strictly before 'length' matter. -/
structure Window where
  length : ℕ
  state : ℕ → Ledger
  event : ℕ → Update
  legal : ∀ t < length, ∃ cap, (state t).Sound cap ∧ (state t).Enabled cap (event t)
  step : ∀ t < length, state (t + 1) = (state t).record (event t)

namespace Window

variable (w : Window)

def failed (l r : ℕ) : Finset ℕ :=
  (Ico l r).filter fun t => (w.state t).failures (w.event t) = 1

theorem mem_failed {l r t : ℕ} :
    t ∈ w.failed l r ↔ (l ≤ t ∧ t < r) ∧ (w.state t).failures (w.event t) = 1 := by
  simp [failed]

theorem slots_mono {l r : ℕ} (a : l ≤ r) (b : r ≤ w.length) :
    (w.state l).slots ⊆ (w.state r).slots := by
  induction r, a using Nat.le_induction with
  | base => exact Subset.refl _
  | succ r _ ih =>
    obtain ⟨_, h, v⟩ := w.legal r b
    rw [w.step r b]
    exact (ih (by omega)).trans (h.slots_mono v)

private theorem add_failure (l r : ℕ) (le : l ≤ r) :
    (w.failed l (r + 1)).card ≤
    (w.failed l r).card + (w.state r).failures (w.event r) := by
  have eq : Ico l (r + 1) = insert r (Ico l r) := by
    ext x
    simp only [mem_Ico, mem_insert]
    omega
  have fresh : r ∉ w.failed l r := by simp [mem_failed]
  unfold failed at *
  rw [eq, filter_insert]
  split
  · rw [card_insert_of_notMem fresh]
    omega
  · omega

theorem pay {l r : ℕ} (lr : l ≤ r) (b : r ≤ w.length)
    (ns : ∀ t ∈ Ico l r, ¬(w.state t).Saturated (w.event t)) :
    (w.state r).debt + (w.failed l r).card ≤ (w.state l).debt := by
  induction r, lr using Nat.le_induction with
  | base => simp [failed]
  | succ r le ih =>
    have prev := ih (by omega) (fun t ht =>
      ns t (mem_Ico.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.trans (Nat.lt_succ_self _)⟩))
    obtain ⟨_, h, v⟩ := w.legal r b
    have one := h.pay v (ns r (mem_Ico.mpr ⟨le, Nat.lt_succ_self _⟩))
    have cnt := w.add_failure l r le
    rw [w.step r b]
    omega

/-- A caller may use just its own failed post times as 'attempts'.
The conclusion refers to the actual interleaving and is independent of
the scheduler's choices between the caller's steps. -/
theorem empty_witness {l r : ℕ} (lr : l < r) (b : r ≤ w.length)
    {attempts : Finset ℕ} (during : attempts ⊆ w.failed l r)
    (many : (w.state l).waiting < attempts.card) :
    ∃ t ∈ Ico l r, (w.state t).Saturated (w.event t) := by
  by_contra e
  have h := w.pay lr.le b (fun t ht sat => e ⟨t, ht, sat⟩)
  obtain ⟨_, v, _⟩ := w.legal l (by omega)
  have := v.debt_le
  have le := card_le_card during
  omega

/-- The allocated removal number lies below the score just after the
post and at or above the score recorded by its owner at enrollment. -/
theorem grant_interval {t i r : ℕ} {a : Bid} (lt : t < w.length)
    (p : w.event t = .post i a) (g : (w.state t).grant i a = some r) :
    a.lower ≤ r ∧ r < (w.state (t + 1)).guard ∧
    r ∉ (w.state t).slots ∧ r ∈ (w.state (t + 1)).slots := by
  obtain ⟨_, h, v⟩ := w.legal t lt
  rw [p] at v
  obtain ⟨eq, fresh, added⟩ := Ledger.Enabled.granted v g
  rw [w.step t lt, p]
  have mem := added.symm ▸ (mem_insert_self r (w.state t).slots)
  exact ⟨eq.symm ▸ lower_le _ _, mem_range.mp ((h.record v).slots_le mem), fresh, mem⟩

end Window
end CommonTwoQueueImpl
