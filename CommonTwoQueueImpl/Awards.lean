module

public import CommonTwoQueueImpl.Capacity

/-!
# Removal numbers in a completed run

Each enrollment has a post, so the final occupied set has no holes.
Every occupied number was issued at a unique post. Only this post's
owner can continue to a probe for that number.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset Parking

variable {n : ℕ} {z : Run n} {t i r s : ℕ} {d e : Receiver z} {a b : Span}

theorem enrollment (ht : t ≤ z.length) (hi : i < (z.state t).count) :
    ∃ d : Receiver z, ∃ a ∈ tries d, i = (z.state a.1).count := by
  induction t with
  | zero =>
    rw [init] at hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | succ t ih =>
    rw [count_step ht] at hi
    by_cases small : i < (z.state t).count
    · exact ih (by omega) small
    split at hi
    · next q =>
      have org := origin ht
      rw [q] at org
      obtain ⟨d, a, ha, rfl⟩ := org
      exact ⟨d, a, ha, by omega⟩
    · omega

theorem posted (hi : i < (z.state z.length).count) : (z.state z.length).table i ≠ none := by
  obtain ⟨d, a, ha, rfl⟩ := enrollment le_rfl hi
  obtain ⟨j, _, step⟩ := z.atomic.step _ (attempt_lt ha)
  have mem : (j, z.tape.query a.2) ∈ z.feed z.length :=
    feed_mono (attempt_lt ha) le_rfl (step.symm.subset (mem_insert_self _ _))
  intro clear
  exact Feed.table_clear.mp clear _ mem _ _ (pairing ha).second

theorem no_wait (z : Run n) : (z.state z.length).waiting = 0 := by
  suffices ∀ m ≤ (z.state z.length).count, missing (z.state z.length).table m = 0 from
    this _ le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have h := posted hm
    rw [missing]
    split
    · contradiction
    · exact ih (by omega)

theorem final_slots (z : Run n) :
    (z.state z.length).slots = range (z.state z.length).guard :=
  (sound le_rfl).all_issued z.no_wait

def Award (d : Receiver z) (r : ℕ) : Prop :=
  ∃ a ∈ tries d, grant z.tape a = some r

theorem award_of_mem (ht : t ≤ z.length) (hr : r ∈ (z.state t).slots) :
    ∃ d : Receiver z, Award d r := by
  induction t with
  | zero =>
    rw [init] at hr
    exact False.elim (notMem_empty _ hr)
  | succ t ih =>
    by_cases had : r ∈ (z.state t).slots
    · exact ih (by omega) had
    rw [record ht] at hr
    obtain ⟨j, bid, u, g⟩ := (sound (Nat.le_of_succ_le ht)).new_slot (enabled ht) hr had
    cases h : z.tape.query t with
    | post i l v =>
      rw [h, Message.update] at u
      cases u
      obtain ⟨d, a, ha, rfl, rfl, rfl, rfl⟩ := post_source ht h
      exact ⟨d, a, ha, g⟩
    | _ => rw [h] at u; contradiction

theorem award_exists (hr : r < (z.state z.length).guard) : ∃ d : Receiver z, Award d r :=
  award_of_mem le_rfl (z.final_slots.symm.subset (mem_range.mpr hr))

theorem grant_step (ha : a ∈ tries d) (g : grant z.tape a = some r) :
    (z.state a.1).guard ≤ r ∧ r < (z.state (a.2 + 1)).guard ∧
    r ∉ (z.state a.2).slots ∧ r ∈ (z.state (a.2 + 1)).slots := by
  have event : z.window.event a.2 =
      .post (z.state a.1).count (offer (z.feed a.1)) := by
    change (z.tape.query a.2).update = _
    rw [(pairing ha).second]
    rfl
  exact z.window.grant_interval (attempt_lt ha) event g

theorem Award.lt (h : Award d r) : r < (z.state z.length).guard := by
  obtain ⟨a, ha, g⟩ := h
  exact (grant_step ha g).2.1.trans_le (guard_mono (attempt_lt ha) le_rfl)

private theorem grant_not_before (ha : a ∈ tries d) (hb : b ∈ tries e)
    (g : grant z.tape a = some r) (k : grant z.tape b = some r) : ¬a.2 < b.2 :=
  fun lt => (grant_step hb k).2.2.1 (z.window.slots_mono lt (attempt_lt hb).le
    (grant_step ha g).2.2.2)

theorem Award.unique (h : Award d r) (k : Award e r) : d = e := by
  obtain ⟨a, ha, g⟩ := h
  obtain ⟨b, hb, f⟩ := k
  exact (post_unique ha hb (by
    have := grant_not_before ha hb g f
    have := grant_not_before hb ha f g
    omega)).1

theorem winner (ha : a ∈ tries d) (g : grant z.tape a = some r) :
    (∀ b ∈ tries d, b ≠ a → grant z.tape b = none) ∧
    z.tape.Plays (remove d.val.1 (pools z.tape a) r) (probes d) (z.work.output d.val) := by
  rcases (take d).trail.outcome with ⟨_, _, _, f⟩ | ⟨b, _, s, k, f, u⟩
  · rw [f _ ha] at g
    contradiction
  · have eq : a = b := by
      by_contra ne
      rw [f _ ha ne] at g
      contradiction
    subst b
    rw [g] at k
    cases k
    exact ⟨f, u⟩

theorem Award.functional (h : Award d r) (k : Award d s) : r = s := by
  obtain ⟨a, ha, g⟩ := h
  obtain ⟨b, hb, f⟩ := k
  by_cases eq : b = a
  · subst b
    exact Option.some.inj (g.symm.trans f)
  · rw [(winner ha g).1 _ hb eq] at f
    contradiction

end CommonTwoQueueImpl.Queue.Run
