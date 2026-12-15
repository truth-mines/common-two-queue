module

public import CommonTwoQueueImpl.Nested

/-!
# Serialization of the unordered log

Numbering each append by the size of its answer is a bijection onto
the initial segment of the naturals. Its answer contains precisely the
records of smaller number, and physically nonoverlapping calls have
increasing numbers.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- At each step the log first returns the current set, then inserts
one fresh named contribution with that step's payload. -/
structure Atomic (length : ℕ) (T : Tape M (View n M)) : Prop where
  start : T.reply 0 = ∅
  step : ∀ t < length, ∃ i : Job n, (i, T.query t) ∉ T.reply t ∧
    T.reply (t + 1) = insert (i, T.query t) (T.reply t)

def prior (w : Calls n M (View n M)) (r : Job n → ℕ) (t : ℕ) : View n M :=
  (w.jobs.filter fun j => r j < t).image fun j => (j, w.input j)

theorem mem_prior {w : Calls n M (View n M)} {r : Job n → ℕ} {t : ℕ} {e : Entry n M} :
    e ∈ prior w r t ↔ ∃ j ∈ w.jobs, r j < t ∧ (j, w.input j) = e := by
  simp [prior, and_assoc]

namespace Run

variable {z : Run n M} {i j : Visitor z}

def stamp (z : Run n M) (j : Job n) : ℕ := (z.work.output j).card

theorem stamp_eq (i : Visitor z) : z.stamp i.val + 1 = (inclusive i).card := by
  change (output i).card + 1 = _
  rw [(stop_info i).2.2.2, card_erase_add_one (inclusive_self i)]

theorem in_order (lt : (inclusive i).card < (inclusive j).card) :
    z.stamp i.val < z.stamp j.val := by
  rw [← stamp_eq i, ← stamp_eq j] at lt
  exact Nat.lt_of_succ_lt_succ lt

theorem stamp_ne (ne : i ≠ j) : z.stamp i.val ≠ z.stamp j.val := by
  rcases ordered ne with ⟨sub, miss⟩ | ⟨sub, miss⟩
  · exact (in_order (prefix_lt sub miss)).ne
  · exact (in_order (prefix_lt sub miss)).ne'

theorem stamp_unique (z : Run n M) : Set.InjOn z.stamp ↑z.work.jobs :=
  fun i hi j hj eq => by_contra fun ne =>
    stamp_ne (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun e => ne (congrArg Subtype.val e)) eq

theorem stamp_lt (i : Visitor z) : z.stamp i.val < z.work.jobs.card := by
  have sub : inclusive i ⊆ z.work.jobs.image (fun j => (j, z.work.input j)) := by
    intro e he
    obtain ⟨j, rfl⟩ := inclusive_origin i he
    exact mem_image.mpr ⟨_, j.property, rfl⟩
  have le := (card_le_card sub).trans card_image_le
  exact Nat.succ_le_iff.mp ((stamp_eq i).le.trans le)

def order (z : Run n M) : Serial z.pos where
  rank := z.stamp
  unique := z.stamp_unique
  dense := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      exact mem_range.mpr (stamp_lt (z := z) ⟨i, hi⟩)
    · rw [card_range, card_image_iff.mpr z.stamp_unique]
  early i hi j hj lt := in_order (early (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) lt)

theorem prior_iff (i j : Visitor z) :
    entry j ∈ output i ↔ z.stamp j.val < z.stamp i.val := by
  rw [(stop_info i).2.2.2, mem_erase]
  by_cases same : i = j
  · subst j; simp
  have diff : entry j ≠ entry i := fun e => same (entry_injective e.symm)
  rcases ordered same with ⟨sub, miss⟩ | ⟨sub, miss⟩
  · exact iff_of_false (fun h => miss h.2) (in_order (prefix_lt sub miss)).not_gt
  · exact iff_of_true ⟨diff, sub (inclusive_self _)⟩ (in_order (prefix_lt sub miss))

theorem serialized (i : Visitor z) : output i = prior z.work z.order.rank (z.order.rank i.val) := by
  ext e
  rw [mem_prior]
  constructor
  · intro h
    have mem : e ∈ inclusive i := ((stop_info i).2.2.2 ▸ h : e ∈ (inclusive i).erase (entry i))
      |> mem_of_mem_erase
    obtain ⟨j, rfl⟩ := inclusive_origin i mem
    exact ⟨_, j.property, (prior_iff _ _).mp h, rfl⟩
  · rintro ⟨j, hj, lt, rfl⟩
    exact (prior_iff i ⟨j, hj⟩).mpr lt

end Run
end CommonTwoQueueImpl.Log
