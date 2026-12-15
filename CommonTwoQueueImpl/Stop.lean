module

public import CommonTwoQueueImpl.Roster

/-!
# Where an append stops

The returned set with the caller added back consists of the entire
installed layer and a prefix of that layer's one-shot contest. The
caller is in the prefix and outside the installed layer.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k : ℕ}

theorem visible (a : Player z k) (v : k = 0 ∨ (base a).Nonempty) :
    base a = layer z k ∧ (layer z k).card = k := by
  rcases v with rfl | ⟨e, he⟩
  · have h := base_sub a
    rw [layer_zero] at h ⊢
    exact ⟨Subset.antisymm h (empty_subset _), card_empty⟩
  · obtain ⟨r, hr, h⟩ := mem_biUnion.mp he
    obtain ⟨b, rfl⟩ := disclosure hr
    change e ∈ seen b at h
    rcases seen_cases b with g | ⟨g, sz⟩
    · rw [g] at h; exact False.elim (notMem_empty _ h)
    · refine ⟨Subset.antisymm (base_sub a) ?_, sz⟩
      intro x hx
      exact mem_biUnion.mpr ⟨_, hr, g.symm.subset hx⟩

theorem mem_names {a : Player z k} {e : Entry n M} :
    e ∈ names (disclosed a) ↔ ∃ b : Player z k, ticket b ≤ ticket a ∧ entry b.val = e := by
  rw [names, mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨b, l, rfl⟩ := (disclosed_iff _ _).mp hr
    exact ⟨b, l, rfl⟩
  · rintro ⟨b, l, rfl⟩
    exact ⟨_, (disclosed_iff _ _).mpr ⟨b, l, rfl⟩, rfl⟩

theorem base_mono {a b : Player z k} (h : ticket a ≤ ticket b) :
    base a ⊆ base b := by
  intro x hx
  obtain ⟨r, hr, e⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨r, disclosed_sub h hr, e⟩

theorem names_mono {a b : Player z k} (h : ticket a ≤ ticket b) :
    names (disclosed a) ⊆ names (disclosed b) := image_mono Prod.fst (disclosed_sub h)

noncomputable abbrev stop (i : Visitor z) := (path i).tail.lo

theorem stop_lt (i : Visitor z) : stop i < (raw i).card :=
  (path i).tail.strict (raw_pos i)

noncomputable abbrev ending (i : Visitor z) : Player z (stop i) := ⟨i, le_rfl, stop_lt i⟩

noncomputable def inclusive (i : Visitor z) : View n M :=
  layer z (stop i) ∪ names (disclosed (ending i))

theorem stop_output (i : Visitor z) : (path i).tail.out (stop i) = some (output i) := by
  rcases (path i).tail.last with ⟨e, _⟩ | ⟨zero, fail, _⟩
  · exact e
  · have h := base_sub (ending i)
    have no : entry i ∉ base (ending i) := by
      intro hi
      have m := h hi
      rw [show stop i = 0 from zero, layer_zero] at m
      exact notMem_empty _ m
    have d := decision (ending i)
    rw [ite_eq_left (And.intro (Or.inl zero) no)] at d
    cases fail.symm.trans d

theorem stop_info (i : Visitor z) :
    (stop i = 0 ∨ (base (ending i)).Nonempty) ∧
    entry i ∉ layer z (stop i) ∧ (layer z (stop i)).card = stop i ∧
    output i = (inclusive i).erase (entry i) := by
  have d := (stop_output i).symm.trans (decision (ending i))
  split at d
  · next h =>
    obtain ⟨e, sz⟩ := visible (ending i) h.1
    refine ⟨h.1, fun m => h.2 (e.symm.subset m), sz, ?_⟩
    rw [e] at d
    exact Option.some.inj d
  · contradiction

theorem stop_outside (i : Visitor z) : entry i ∉ layer z (stop i) := (stop_info i).2.1

theorem stop_size (i : Visitor z) : (layer z (stop i)).card = stop i := (stop_info i).2.2.1

theorem inclusive_self (i : Visitor z) : entry i ∈ inclusive i :=
  mem_union_right _ (mem_names.mpr ⟨ending i, le_rfl, rfl⟩)

theorem inclusive_origin (i : Visitor z) {e : Entry n M} (h : e ∈ inclusive i) :
    ∃ j : Visitor z, entry j = e := by
  rcases mem_union.mp h with m | m
  · exact layer_origin m
  · obtain ⟨b, _, f⟩ := mem_names.mp m
    exact ⟨_, f⟩

/-- At a level traversed without stopping, a visitor outside the
installed layer must be unaware of that layer. -/
theorem passed_unaware (a : Player z k) (lt : stop a.val < k)
    (miss : entry a.val ∉ layer z k) : ¬ (k = 0 ∨ (base a).Nonempty) := by
  intro seen
  have out : entry a.val ∉ base a := fun e => miss (base_sub a e)
  have no := (path a.val).tail.passed k lt a.property.2
  have d := decision a
  rw [ite_eq_left (And.intro seen out)] at d
  cases no.symm.trans d

end CommonTwoQueueImpl.Log.Run
