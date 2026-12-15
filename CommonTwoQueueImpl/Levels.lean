module

public import CommonTwoQueueImpl.Snapshot

/-!
# Permanent levels

All writers to a given level write the same raw snapshot, since
comparable finite sets of equal cardinality coincide. 'layer z k' is
the final value at level k. A visit can see it before the end of the
execution, or it can see the initial empty value.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k l : ℕ}

noncomputable def layer (z : Run n M) (k : ℕ) : View n M :=
  (univ.filter fun i : Visitor z => (raw i).card = k).biUnion raw

theorem mem_layer {e : Entry n M} : e ∈ layer z k ↔
    ∃ i : Visitor z, (raw i).card = k ∧ e ∈ raw i := by
  simp [layer]

theorem layer_eq (i : Visitor z) : layer z (raw i).card = raw i := by
  ext e
  rw [mem_layer]
  constructor
  · rintro ⟨j, c, h⟩
    exact raw_sub c.le h
  · exact fun h => ⟨i, rfl, h⟩

theorem layer_origin {e : Entry n M} (h : e ∈ layer z k) :
    ∃ i : Visitor z, entry i = e := by
  obtain ⟨i, _, he⟩ := mem_layer.mp h
  exact raw_origin i he

theorem layer_size (z : Run n M) (k : ℕ) : (layer z k).card ≤ k := by
  by_cases h : (layer z k).Nonempty
  · obtain ⟨e, he⟩ := h
    obtain ⟨i, rfl, _⟩ := mem_layer.mp he
    rw [layer_eq]
  · simp [not_nonempty_iff_eq_empty.mp h]

@[simp] theorem layer_zero (z : Run n M) : layer z 0 = ∅ :=
  card_eq_zero.mp (Nat.eq_zero_of_le_zero (layer_size _ _))

theorem layer_sub (le : l ≤ k) (sz : (layer z k).card = k) : layer z l ⊆ layer z k := by
  intro e he
  obtain ⟨i, rfl, hi⟩ := mem_layer.mp he
  obtain ⟨x, hx⟩ := card_pos.mp (sz.symm ▸ (raw_pos i).trans_le le)
  obtain ⟨j, rfl, _⟩ := mem_layer.mp hx
  rw [layer_eq]
  exact raw_sub le hi

theorem seen_eq (a : Player z k) :
    seen a = ((z.mem.state (game a).read).reg (.level k)).now := by
  have t := active a.val (rest_sub _ (level_read a))
  exact congrArg Cell.now (read_eq z.mem t (game a).query)

theorem seen_cases (a : Player z k) : seen a = ∅ ∨ seen a = layer z k ∧ (layer z k).card = k := by
  rw [seen_eq]
  rcases source z.mem (.level k) (game a).read with e | ⟨t, ht, _, q⟩
  · rw [e]
    exact .inl rfl
  · obtain ⟨i, rfl, _, e⟩ := level_source ht q
    rw [layer_eq, e]
    exact .inr ⟨rfl, rfl⟩

theorem seen_sub (a : Player z k) : seen a ⊆ layer z k := by
  rcases seen_cases a with e | ⟨e, _⟩
  · rw [e]; exact empty_subset _
  · exact e.subset

theorem seen_after (i : Visitor z) (a : Player z (raw i).card)
    (lt : Before (steps i) (steps a.val)) : seen a = raw i := by
  have t := lt _ (put_mem i) _ (rest_sub _ (level_read a))
  have g : (z.mem.state (game a).read).reg (.level (raw i).card) = installed (raw i) := by
    refine persistent z.mem (active i (put_mem i)) (path i).publish t ?_
    intro r hr _ _ w q
    obtain ⟨j, eq, _, rfl⟩ := level_source hr q
    exact congrArg installed (raw_equal eq.symm)
  rw [seen_eq, g]
  rfl

end CommonTwoQueueImpl.Log.Run
