module

public import CommonTwoQueueImpl.Records

/-!
# Replay of the ledger from an unordered set

Each enrollment contributes one to the count, certificates act by
pointwise maximum, and only the owner of an index posts there. Thus
the actual finite-set computations refine the ledger update rules.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Feed

open Finset

variable {n : ℕ} {v : Feed n} {j : Job n} {m : Message n}

theorem count_insert (h : (j, m) ∉ v) :
    (ledger (insert (j, m) v)).count = v.ledger.count + if m = .enroll then 1 else 0 := by
  have fresh : (j, m) ∉ v.filter (fun a => a.2 = .enroll) := fun e => h (mem_filter.mp e).1
  simp only [ledger, filter_insert]
  split
  · exact card_insert_of_notMem fresh
  · rfl

theorem credit_insert (v : Feed n) (j : Job n) (m : Message n) (k : ℕ) :
    (ledger (insert (j, m) v)).credit k = max (v.ledger.credit k) (m.credit k) := by
  simp [ledger, sup_insert, max_comm]

private theorem decode_none {a : ℕ} : decodeBid a = none ↔ a = 0 := by
  cases a <;> simp [decodeBid]

theorem table_clear {i : ℕ} : v.ledger.table i = none ↔
    ∀ a ∈ v, ∀ g u, a.2 ≠ .post i g u := by
  have aux : ∀ a : Log.Entry n (Message n), a.2.bid i = 0 ↔ ∀ g u, a.2 ≠ .post i g u := by
    rintro ⟨p, m⟩
    cases m <;> simp [Message.bid]
  change decodeBid _ = none ↔ _
  rw [decode_none, ← Nat.le_zero, Finset.sup_le_iff]
  simp [aux]

theorem table_insert (clear : ∀ i g u, m = .post i g u → v.ledger.table i = none) (k : ℕ) :
    (ledger (insert (j, m) v)).table k =
      match m with
      | .post i g u => if i = k then some ⟨g, u.card⟩ else v.ledger.table k
      | _ => v.ledger.table k := by
  cases m with
  | post i g u =>
    by_cases eq : i = k
    · subst k
      have empty := clear i g u rfl
      change decodeBid _ = none at empty
      have ez := decode_none.mp empty
      simp only [ledger, Finset.sup_insert, ez]
      simp [Message.bid, decodeBid]
    · simp [ledger, Message.bid, sup_insert, eq]
  | _ => simp [ledger, Message.bid, sup_insert]

theorem record_insert (h : (j, m) ∉ v)
    (clear : ∀ i g u, m = .post i g u → v.ledger.table i = none) :
    ledger (insert (j, m) v) = v.ledger.record m.update := by
  have cnt := count_insert h
  have cr := credit_insert v j m
  have tb := table_insert (j := j) clear
  apply Ledger.ext
  · cases m <;> simpa [Message.update, Ledger.record] using cnt
  · funext k
    rw [cr k]
    cases m <;> simp [Message.update, Ledger.record, Message.credit, Ledger.raise]
    all_goals split <;> simp
  · funext k
    rw [tb k]
    cases m <;> rfl

end CommonTwoQueueImpl.Feed
