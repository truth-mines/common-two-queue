module

public import CommonTwoQueueImpl.Absence

/-!
# Certified prefixes and activation

The largest view in the collection is precisely the ledger limit.
In particular, parties may learn the two endpoints of an activation
interval as members of a much larger collection. They do not learn
which two views were the endpoints.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {l t : ℕ} {v : Pool}

theorem views_step (ht : t < z.length) :
    z.views (t + 1) = insert (z.tape.query t).certificate (z.views t) := by
  obtain ⟨_, _, step⟩ := z.atomic.step t ht
  unfold views feed
  rw [step, Feed.views_insert]

theorem views_mono (le : l ≤ t) (ht : t ≤ z.length) : z.views l ⊆ z.views t := by
  induction t, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ t _ ih =>
    rw [views_step ht]
    exact (ih (by omega)).trans (subset_insert _ _)

theorem cert_info (ht : t ≤ z.length) {a : Log.Entry n (Message n)} (ha : a ∈ z.feed t) :
    (∃ s ≤ t, a.2.certificate = z.items s) ∧
    a.2.credit (z.state t).count = a.2.certificate.card := by
  obtain ⟨b, lt, h⟩ := previous ht ha
  have org := origin (lt.trans_le ht)
  rw [h] at org
  cases eq : a.2 with
  | certify i u =>
    rw [eq] at org
    obtain ⟨e, rfl, rfl, rfl⟩ := org
    have le := (send e).lt.trans lt
    exact ⟨⟨_, le, (after_put e).symm⟩, ite_eq_left (count_mono le.le ht)⟩
  | post i g u =>
    rw [eq] at org
    obtain ⟨_, a, ha, rfl, rfl, rfl, rfl⟩ := org
    have le := ((pairing ha).lt.trans lt).le
    exact ⟨⟨_, le, rfl⟩, ite_eq_left (count_mono le ht)⟩
  | _ => exact ⟨⟨0, Nat.zero_le _, z.items_zero.symm⟩, rfl⟩

theorem view_prefix (ht : t ≤ z.length) (hv : v ∈ z.views t) : ∃ s ≤ t, v = z.items s := by
  rcases mem_insert.mp hv with rfl | m
  · exact ⟨_, Nat.zero_le _, z.items_zero.symm⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp m
    exact (cert_info ht ha).1

theorem view_le (ht : t ≤ z.length) (hv : v ∈ z.views t) : v.card ≤ (z.state t).limit := by
  rcases mem_insert.mp hv with rfl | m
  · exact Nat.zero_le _
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp m
    rw [← (cert_info ht ha).2]
    exact Finset.le_sup (f := fun b : Log.Entry n (Message n) => b.2.credit (z.state t).count) ha

theorem limit_attained (ht : t ≤ z.length) : ∃ v ∈ z.views t, v.card = (z.state t).limit := by
  by_cases ne : (z.feed t).Nonempty
  · obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup _ ne fun b => b.2.credit (z.state t).count
    exact ⟨_, mem_insert_of_mem (mem_image_of_mem _ ha), (cert_info ht ha).2.symm.trans h.symm⟩
  · refine ⟨∅, mem_insert_self _ _, ?_⟩
    simp [Ledger.limit, state, Feed.ledger, not_nonempty_iff_eq_empty.mp ne]

theorem cert_activates (e : Sender z) :
    original e < (z.state ((send e).cert + 1)).limit := by
  have h : z.items ((send e).put + 1) ∈ z.views ((send e).cert + 1) := by
    rw [views_step (cert_lt e), (send e).finish, after_put]
    exact mem_insert_self _ _
  have lt := view_le (cert_lt e) h
  rw [after_count] at lt
  exact lt

theorem active (e : Sender z) : original e < (z.state z.length).limit :=
  (cert_activates e).trans_le (limit_mono (cert_lt e) le_rfl)

theorem pool_views {d : Receiver z} {a : Span} (ha : a ∈ tries d) :
    pools z.tape a = z.views (a.2 + 1) := by
  rw [views_step (attempt_lt ha), (pairing ha).second]
  rfl

theorem view_iff (e : Sender z) (ht : t ≤ z.length) (hv : v ∈ z.views t) :
    name e ∈ v ↔ original e < v.card := by
  obtain ⟨s, le, rfl⟩ := view_prefix ht hv
  rw [name_in e (le.trans ht), original_lt e (le.trans ht)]

end CommonTwoQueueImpl.Queue.Run
