module

public import CommonTwoQueueImpl.Crossings

/-!
# Activation batches and initial search pools

A jump of the supply count from a to b activates exactly the original
occurrences in [a,b). Both prefix sets are present in every later view.
This suffices to keep the search inside the true batch, even though
the log never tells the search which of its views caused jumps.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset
open scoped Classical

variable {n : ℕ} {z : Run n} {t u x : ℕ}

noncomputable def top (z : Run n) (t : ℕ) : Pool :=
  if h : t ≤ z.length then (limit_attained h).choose else ∅

theorem top_spec (h : t ≤ z.length) :
    z.top t ∈ z.views t ∧ (z.top t).card = (z.state t).limit := by
  rw [top, dite_eq_left h]
  exact (limit_attained h).choose_spec

theorem in_top (e : Sender z) (h : t ≤ z.length) :
    name e ∈ z.top t ↔ activation e < t := by
  rw [view_iff e h (top_spec h).1, (top_spec h).2]
  exact (activation_spec e).past h

noncomputable def band (z : Run n) (t : ℕ) := z.top (t + 1) \ z.top t

theorem member_band (e : Sender z) (h : t < z.length) :
    name e ∈ z.band t ↔ activation e = t := by
  rw [band, mem_sdiff, in_top e h, in_top e h.le]
  omega

theorem sender_of_band (h : t < z.length) (hx : x ∈ z.band t) :
    ∃ e : Sender z, name e = x ∧ activation e = t := by
  obtain ⟨s, le, eq⟩ := view_prefix h (top_spec h).1
  have m := (mem_sdiff.mp hx).1
  rw [eq] at m
  obtain ⟨e, _, rfl⟩ := (mem_item (le.trans h)).mp m
  exact ⟨e, rfl, (member_band e h).mp hx⟩

noncomputable def batch (z : Run n) (x : ℕ) : Pool :=
  if h : ∃ e : Sender z, name e = x then z.band (activation h.choose) else ∅

theorem batch_name (e : Sender z) : z.batch (name e) = z.band (activation e) := by
  have h : ∃ f : Sender z, name f = name e := ⟨e, rfl⟩
  rw [batch, dite_eq_left h, name_inj h.choose_spec]

theorem consistent (z : Run n) : Consistent z.batch := by
  intro x y hy
  by_cases h : ∃ e : Sender z, name e = x
  · obtain ⟨e, rfl⟩ := h
    rw [batch_name] at hy ⊢
    obtain ⟨f, rfl, eq⟩ := sender_of_band (activation_spec e).live hy
    rw [batch_name, eq]
  · rw [batch, dite_eq_right h] at hy
    exact False.elim (notMem_empty _ hy)

/-- The hidden representative of the removal is the occurrence originally
enrolled at the removal's number. It is not part of the program state. -/
noncomputable def mine (w : Winner z) : ℕ := name (rep w)

theorem mine_inj : Function.Injective (mine (z := z)) :=
  fun _ _ h => rep_inj (name_inj h)

theorem bands_visible (w : Winner z) (ht : t ≤ z.length) (h : release w < t) :
    z.top (activation (rep w)) ∈ z.views t ∧
    z.top (activation (rep w) + 1) ∈ z.views t := by
  have le := (available_by_release w).trans_lt h
  exact ⟨views_mono le.le ht (top_spec (le.le.trans ht)).1,
    views_mono le ht (top_spec (le.trans_le ht)).1⟩

theorem start_search (w : Winner z) (ht : t ≤ z.length) (h : release w < t)
    (win : ℕ → ℕ → Prop) :
    Search.Valid win (z.batch (mine w)) (mine w) (Search.start (z.views t) (number w)) := by
  obtain ⟨l, u⟩ := bands_visible w ht h
  have a := activation_spec (rep w)
  rw [mine, batch_name]
  apply Search.valid_start l u
  · rw [(top_spec a.live.le).2, ← rep_spec w]
    exact a.lo
  · rw [(top_spec a.live).2, ← rep_spec w]
    exact a.hi
  · intro s hs
    rw [view_iff _ ht hs, rep_spec w]

theorem start_cost (w : Winner z) (ht : t ≤ z.length) (h : release w < t) :
    Probe.cost n (z.batch (mine w)).card (Probe.start (z.views t) (number w)) <
      fuel n (z.views t) := by
  have le : z.batch (mine w) ⊆ (z.views t).biUnion id := by
    rw [mine, batch_name]
    intro x hx
    exact mem_biUnion.mpr ⟨_, (bands_visible w ht h).2, (mem_sdiff.mp hx).1⟩
  have m := Nat.mul_le_mul_right (n + 3) (card_le_card le)
  simp only [Probe.cost, Probe.start, Search.start, card_empty, Nat.sub_zero, fuel]
  omega

theorem probe_start (w : Winner z) : ∃ t ≤ z.length, release w < t ∧
    z.tape.Plays (remove w.val.val.1 (z.views t) (number w)) (probes w.val)
      (z.work.output w.val.val) := by
  obtain ⟨a, ha, g⟩ := awarded w
  have lt := (release_spec w).past (attempt_lt ha)
  have run := (winner ha g).2
  rw [pool_views ha] at run
  exact ⟨_, attempt_lt ha, lt.mp (grant_step ha g).2.1, run⟩

end CommonTwoQueueImpl.Queue.Run
