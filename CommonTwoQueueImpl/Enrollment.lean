module

public import CommonTwoQueueImpl.QueueOrigin

/-!
# Enrollment numbers, posts and the ledger trace

Enrollment numbers increase by one precisely at enrollment records.
The unique ownership of each enrollment step therefore gives unique
ownership of each bid-table index. Replay on the actual log has no
write conflicts.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {l t u : ℕ}

theorem previous {a : Log.Entry n (Message n)} (ht : t ≤ z.length) (h : a ∈ z.feed t) :
    ∃ r < t, z.tape.query r = a.2 := by
  induction t with
  | zero =>
    change a ∈ z.tape.reply 0 at h
    rw [z.atomic.start] at h
    exact False.elim (notMem_empty _ h)
  | succ t ih =>
    obtain ⟨i, _, step⟩ := z.atomic.step t ht
    change a ∈ z.tape.reply (t + 1) at h
    rw [step, mem_insert] at h
    rcases h with rfl | old
    · exact ⟨t, Nat.lt_succ_self _, rfl⟩
    · obtain ⟨r, lr, e⟩ := ih (by omega) old
      exact ⟨_, Nat.lt_succ_of_lt lr, e⟩

theorem feed_mono (le : l ≤ u) (b : u ≤ z.length) : z.feed l ⊆ z.feed u := by
  induction u, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ u _ ih =>
    obtain ⟨_, _, step⟩ := z.atomic.step u b
    exact (ih (by omega)).trans ((subset_insert _ _).trans step.symm.subset)

theorem init (z : Run n) : z.state 0 = Ledger.init := by
  unfold state feed
  rw [z.atomic.start, Feed.ledger_empty]

theorem count_step (ht : t < z.length) : (z.state (t + 1)).count =
    (z.state t).count + if z.tape.query t = .enroll then 1 else 0 := by
  obtain ⟨_, h, step⟩ := z.atomic.step t ht
  unfold state feed
  rw [step, Feed.count_insert h]

theorem count_mono (le : l ≤ u) (b : u ≤ z.length) :
    (z.state l).count ≤ (z.state u).count := by
  induction u, le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [count_step b]
    exact (ih (by omega)).trans (Nat.le_add_right _ _)

theorem count_strict (q : z.tape.query l = .enroll) (lt : l < u) (bu : u ≤ z.length) :
    (z.state l).count < (z.state u).count := by
  have le := count_mono lt bu
  rw [count_step (lt.trans_le bu), ite_eq_left q] at le
  exact le

theorem number_inj {d e : Receiver z} {a b : Span} (ha : a ∈ tries d) (hb : b ∈ tries e)
    (eq : (z.state a.1).count = (z.state b.1).count) : d = e ∧ a = b := by
  apply attempt_unique ha hb
  rcases lt_trichotomy a.1 b.1 with lt | t | gt
  · have h := count_strict (pairing ha).first lt ((pairing hb).lt.trans (attempt_lt hb)).le
    exact False.elim (h.ne eq)
  · exact t
  · have h := count_strict (pairing hb).first gt ((pairing ha).lt.trans (attempt_lt ha)).le
    exact False.elim (h.ne' eq)

theorem fresh (ht : t < z.length) (i g : ℕ) (u : Pool) (q : z.tape.query t = .post i g u) :
    (z.state t).table i = none := by
  obtain ⟨d, a, ha, rfl, rfl, _, _⟩ := post_source ht q
  apply Feed.table_clear.mpr
  intro b hb r v eq
  obtain ⟨s, lt, f⟩ := previous ht.le hb
  obtain ⟨e, c, hc, rfl, same, _, _⟩ := post_source (lt.trans ht) (f.trans eq)
  obtain ⟨_, rfl⟩ := number_inj ha hc same
  exact lt_irrefl _ lt

theorem record (ht : t < z.length) :
    z.state (t + 1) = (z.state t).record (z.tape.query t).update := by
  obtain ⟨_, h, step⟩ := z.atomic.step t ht
  unfold state feed
  rw [step, Feed.record_insert h (fresh ht)]

theorem credit_mono (le : l ≤ u) (b : u ≤ z.length) (i : ℕ) :
    (z.state l).credit i ≤ (z.state u).credit i := by
  induction u, le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [record b]
    exact (ih (by omega)).trans (Ledger.credit_le _ _ _)

theorem guard_mono (le : l ≤ u) (b : u ≤ z.length) :
    (z.state l).guard ≤ (z.state u).guard := by
  induction u, le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [record b]
    exact (ih (by omega)).trans (Ledger.guard_mono _ _)

end CommonTwoQueueImpl.Queue.Run
