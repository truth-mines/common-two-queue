module

public import CommonTwoQueueImpl.Stop

/-!
# Nesting across stopping levels

For distinct stopping levels, every visitor named in a lower result
was either already in the higher installed snapshot or passed the
higher level. A passer outside that snapshot had to precede the
higher stopper in their shared one-shot contest. This is the step that
connects all the separate contests into one long-lived log.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k : ℕ} {i j : Visitor z}

private theorem lower_member (lt : stop i < stop j) : entry i ∈ inclusive j := by
  by_cases high : (raw i).card ≤ stop j
  · have sub := layer_sub high (stop_size j)
    rw [layer_eq] at sub
    exact mem_union_left _ (sub (raw_entry i))
  by_cases inside : entry i ∈ layer z (stop j)
  · exact mem_union_left _ inside
  let a : Player z (stop j) := ⟨i, lt.le, lt_of_not_ge high⟩
  have unaware := passed_unaware a lt inside
  have early : ticket a ≤ ticket (ending j) := by
    by_contra! h
    exact unaware ((stop_info j).1.imp_right fun h' => h'.mono (base_mono h.le))
  exact mem_union_right _ (mem_names.mpr ⟨a, early, rfl⟩)

theorem lower_prefix (lt : stop i < stop j) :
    inclusive i ⊆ inclusive j ∧ entry j ∉ inclusive i := by
  have sub := layer_sub lt.le (stop_size j)
  constructor
  · intro e he
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (sub h)
    · obtain ⟨a, _, rfl⟩ := mem_names.mp h
      exact lower_member (lt_of_le_of_lt a.property.1 lt)
  · intro h
    rcases mem_union.mp h with e | e
    · exact stop_outside j (sub e)
    · obtain ⟨a, _, eq⟩ := mem_names.mp e
      have le : stop a.val ≤ stop i := a.property.1
      rw [entry_injective eq] at le
      exact lt.not_ge le

private theorem at_end (a : Player z k) (e : stop a.val = k) :
    inclusive a.val = layer z k ∪ names (disclosed a) := by
  obtain ⟨v, h⟩ := a
  change stop v = k at e
  subst k
  rfl

private theorem equal_layer {a b : Player z k} (ea : stop a.val = k) (eb : stop b.val = k)
    (lt : ticket a < ticket b) :
    inclusive a.val ⊆ inclusive b.val ∧ entry b.val ∉ inclusive a.val := by
  rw [at_end a ea, at_end b eb]
  refine ⟨union_subset_union (Subset.refl _) (names_mono lt.le), fun h => ?_⟩
  rcases mem_union.mp h with m | m
  · have out := stop_outside b.val
    rw [eb] at out
    exact out m
  · obtain ⟨c, le, eq⟩ := mem_names.mp m
    have same : c = b := Subtype.ext (entry_injective eq)
    exact lt.not_ge (same ▸ le)

theorem ordered (ne : i ≠ j) :
    (inclusive i ⊆ inclusive j ∧ entry j ∉ inclusive i) ∨
    (inclusive j ⊆ inclusive i ∧ entry i ∉ inclusive j) := by
  rcases lt_trichotomy (stop i) (stop j) with lt | eq | gt
  · exact .inl (lower_prefix lt)
  · let a := ending i
    let b : Player z (stop i) := ⟨j, eq.ge, eq.trans_lt (stop_lt j)⟩
    have diff : ticket a ≠ ticket b :=
      fun h => ne (congrArg Subtype.val (ticket_injective h))
    rcases lt_or_gt_of_ne diff with lt | gt
    · exact .inl (equal_layer (a := a) (b := b) rfl eq.symm lt)
    · exact .inr (equal_layer (a := b) (b := a) eq.symm rfl gt)
  · exact .inr (lower_prefix gt)

theorem prefix_lt (sub : inclusive i ⊆ inclusive j) (miss : entry j ∉ inclusive i) :
    (inclusive i).card < (inclusive j).card :=
  card_lt_card ⟨sub, fun back => miss (back (inclusive_self _))⟩

theorem early (h : Before (steps i) (steps j)) : (inclusive i).card < (inclusive j).card := by
  obtain ⟨sub, miss⟩ := lower_prefix ((stop_lt i).trans_le (floor_after h))
  exact prefix_lt sub miss

end CommonTwoQueueImpl.Log.Run
