module

public import CommonTwoQueueImpl.Enrollment

/-!
# The prefix of enqueued occurrences at a log cut

The rank used here is the position of an enqueue's first record. It
provides a hidden witness for the probing algorithm. It need not be the
enqueue's position in the final FIFO history.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {l t u : ℕ}

theorem items_zero (z : Run n) : z.items 0 = ∅ := by
  simp [items, feed, z.atomic.start, Feed.items]

theorem items_step (ht : t < z.length) :
    z.items (t + 1) = (z.tape.query t).item ∪ z.items t := by
  obtain ⟨_, _, step⟩ := z.atomic.step t ht
  unfold items feed
  rw [step, Feed.items_insert]

theorem items_mono (le : l ≤ u) (b : u ≤ z.length) : z.items l ⊆ z.items u := by
  induction u, le using Nat.le_induction with
  | base => exact Subset.refl _
  | succ u _ ih =>
    rw [items_step b]
    exact (ih (by omega)).trans subset_union_right

theorem mem_item {x : ℕ} (ht : t ≤ z.length) :
    x ∈ z.items t ↔ ∃ e : Sender z, (send e).put < t ∧ name e = x := by
  constructor
  · intro h
    obtain ⟨f, hf, he⟩ := mem_biUnion.mp h
    obtain ⟨s, lt, q⟩ := previous ht hf
    have org := origin (lt.trans_le ht)
    rw [q] at org
    cases a : f.2 with
    | put y =>
      rw [a] at he org
      obtain ⟨e, rfl, rfl⟩ := org
      exact ⟨e, lt, (mem_singleton.mp he).symm⟩
    | _ => simp [a, Message.item] at he
  · rintro ⟨e, lt, rfl⟩
    apply items_mono lt ht
    rw [items_step (put_lt e), (send e).start]
    exact mem_union_left _ (mem_singleton_self _)

theorem name_in (e : Sender z) (ht : t ≤ z.length) :
    name e ∈ z.items t ↔ (send e).put < t := by
  rw [mem_item ht]
  constructor
  · rintro ⟨a, lt, f⟩
    obtain rfl := name_inj f
    exact lt
  · exact fun h => ⟨_, h, rfl⟩

theorem new_item (e : Sender z) : name e ∉ z.items (send e).put :=
  fun h => lt_irrefl _ ((name_in e (put_lt e).le).mp h)

theorem after_put (e : Sender z) :
    z.items ((send e).put + 1) = insert (name e) (z.items (send e).put) := by
  rw [items_step (put_lt e), (send e).start, Message.item, singleton_union]

noncomputable abbrev original (e : Sender z) : ℕ := (z.items (send e).put).card

theorem after_count (e : Sender z) : (z.items ((send e).put + 1)).card = original e + 1 := by
  rw [after_put, card_insert_of_notMem (new_item e)]

theorem original_lt (e : Sender z) (ht : t ≤ z.length) :
    original e < (z.items t).card ↔ (send e).put < t := by
  constructor
  · intro lt
    exact lt_of_not_ge fun le => lt.not_ge (card_le_card (items_mono le (put_lt e).le))
  · intro lt
    have h := card_le_card (items_mono lt ht)
    rw [after_count] at h
    exact h

theorem original_inj : Function.Injective (original (z := z)) := by
  intro i j eq
  have a : (send i).put = (send j).put := by
    rcases lt_trichotomy (send i).put (send j).put with lt | t | gt
    · exact False.elim (eq.not_lt ((original_lt i (put_lt j).le).mpr lt))
    · exact t
    · exact False.elim (eq.not_gt ((original_lt j (put_lt i).le).mpr gt))
  exact Subtype.ext (z.pos.unique (sender_mem i) (sender_mem j) (put_mem i)
    (a.symm ▸ put_mem j))

theorem original_surj (ht : t ≤ z.length) {r : ℕ} (hr : r < (z.items t).card) :
    ∃ e : Sender z, original e = r := by
  induction t with
  | zero => simp [items_zero] at hr
  | succ t ih =>
    by_cases small : r < (z.items t).card
    · exact ih (by omega) small
    have org := origin ht
    rw [items_step ht] at hr
    cases a : z.tape.query t with
    | put x =>
      rw [a] at org
      obtain ⟨e, rfl, _⟩ := org
      rw [← items_step ht, after_count] at hr
      exact ⟨e, (Nat.le_of_lt_succ hr).antisymm' (le_of_not_gt small)⟩
    | _ => simp [a, Message.item, small] at hr

end CommonTwoQueueImpl.Queue.Run
