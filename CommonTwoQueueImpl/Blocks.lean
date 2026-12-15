module

public import CommonTwoQueueImpl.Instants

/-!
# A legal FIFO block for every log step

At each cut, the live list runs from the guard (inclusive) to the limit
(exclusive) in the final enqueue order. A jump of either counter uses a
whole block of consecutive ranks, even if one certificate advances both.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run.Ordering

open Finset
open scoped Classical

variable {n : ℕ} {z : Run n} (o : Ordering z) {t : ℕ}

noncomputable def stream (r : ℕ) : Bits :=
  if h : ∃ e, o.rank e = r then value h.choose else []

theorem stream_rank (e : Sender z) : o.stream (o.rank e) = value e := by
  have h : ∃ f, o.rank f = o.rank e := ⟨e, rfl⟩
  rw [stream, dite_eq_left h, o.rank_inj h.choose_spec]

theorem stream_number (w : Winner z) :
    z.work.output w.val.val = .item (o.stream (number w)) := by
  obtain ⟨e, eq⟩ := o.rank_surj ((awarded w).lt.trans_le (guard_le le_rfl))
  rw [o.matches_rank w e eq, ← eq, o.stream_rank]

noncomputable def contents (t : ℕ) : List Bits :=
  segment o.stream (z.state t).guard (z.state t).limit

theorem empty_block (t : ℕ) :
    Chunk z.work (z.EmptyAt t) (o.contents t) (o.contents t) := by
  let s := z.work.jobs.filter (z.EmptyAt t)
  have mem : ∀ j, j ∈ s.toList ↔ z.EmptyAt t j := by
    intro j
    rw [mem_toList, mem_filter]
    exact and_iff_right_of_imp fun h => (Due.spec (.inl h)).1
  refine ⟨s.toList, s.nodup_toList, mem, ?_⟩
  by_cases ne : ∃ j, z.EmptyAt t j
  · obtain ⟨_, f, _, rfl⟩ := ne
    rw [contents, (instant_spec f).2, segment_self]
    apply Legal.empty_list
    intro j hj
    obtain ⟨g, rfl, _⟩ := (mem j).mp hj
    exact ⟨receiver_input g.val, (absence g.property).1⟩
  · have eq : s = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      ne ⟨j, (mem j).mp (mem_toList.mpr hj)⟩
    rw [eq, toList_empty]
    exact .nil _

theorem put_block (ht : t < z.length) :
    Chunk z.work (z.PutAt t) (o.contents t)
      (segment o.stream (z.state t).guard (z.state (t + 1)).limit) := by
  have run := Chunk.ranked (w := z.work) (fun e : Sender z => e.val) o.rank
    Subtype.val_injective o.rank_inj (segment o.stream (z.state t).guard)
    (limit_mono (Nat.le_succ t) ht)
    (fun _ _ h => o.rank_surj (h.trans_le (limit_mono ht le_rfl)))
  have steps : ∀ e, (z.state t).limit ≤ o.rank e → o.rank e < (z.state (t + 1)).limit →
      FIFO (segment o.stream (z.state t).guard (o.rank e))
        (z.work.input e.val) (z.work.output e.val)
        (segment o.stream (z.state t).guard (o.rank e + 1)) := by
    intro e le _
    rw [sender_input, (send e).ack, segment_enqueue _ ((guard_le ht.le).trans le), o.stream_rank]
    exact .enqueue _ _
  apply (run steps).change
  intro j
  constructor
  · rintro ⟨e, eq, lo, hi⟩
    exact ⟨e, eq, (o.rank_time e).unique ⟨ht, lo, hi⟩⟩
  · rintro ⟨e, eq, rfl⟩
    exact ⟨e, eq, (o.rank_time e).lo, (o.rank_time e).hi⟩

theorem take_block (ht : t < z.length) :
    Chunk z.work (z.TakeAt t)
      (segment o.stream (z.state t).guard (z.state (t + 1)).limit) (o.contents (t + 1)) := by
  have run := Chunk.ranked (w := z.work) (fun w : Winner z => w.val.val) number
    (fun _ _ h => Subtype.ext (Subtype.ext h)) number_unique
    (fun r => segment o.stream r (z.state (t + 1)).limit)
    (guard_mono (Nat.le_succ t) ht)
    (fun _ _ h => number_surj (h.trans_le (guard_mono ht le_rfl)))
  have steps : ∀ w : Winner z, (z.state t).guard ≤ number w →
      number w < (z.state (t + 1)).guard →
      FIFO (segment o.stream (number w) (z.state (t + 1)).limit)
        (z.work.input w.val.val) (z.work.output w.val.val)
        (segment o.stream (number w + 1) (z.state (t + 1)).limit) := by
    intro w _ lt
    rw [receiver_input, o.stream_number, segment_item _ (lt.trans_le (guard_le ht))]
    exact .item _ _
  apply (run steps).change
  intro j
  constructor
  · rintro ⟨w, eq, lo, hi⟩
    exact ⟨w, eq, (release_spec w).unique ⟨ht, lo, hi⟩⟩
  · rintro ⟨w, eq, rfl⟩
    exact ⟨w, eq, (release_spec w).lo, (release_spec w).hi⟩

theorem block (ht : t < z.length) :
    Chunk z.work (z.Due t) (o.contents t) (o.contents (t + 1)) :=
  (o.empty_block t).join ((o.put_block ht).join (o.take_block ht) fun _ => put_apart)
    fun _ => empty_apart

end CommonTwoQueueImpl.Queue.Run.Ordering
