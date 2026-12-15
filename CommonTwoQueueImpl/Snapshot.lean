module

public import CommonTwoQueueImpl.Helping

/-!
# Each raw view is an actual prefix of announcements

There is a cut strictly between the two news writes at which the raw
view equals exactly the records then announced. The cuts serve only
as witnesses. In particular these are not the log's linearization points.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {i j : Visitor z}

noncomputable def announced (z : Run n M) (t : ℕ) : View n M :=
  univ.biUnion fun p => (news z p t).now

theorem mem_announced {t : ℕ} {e : Entry n M} :
    e ∈ announced z t ↔ ∃ i : Visitor z, (path i).pub < t ∧ entry i = e := by
  constructor
  · intro h
    obtain ⟨_, _, m⟩ := mem_biUnion.mp h
    obtain ⟨i, _, a, b⟩ := mem_news.mp m
    exact ⟨i, a, b⟩
  · rintro ⟨i, a, b⟩
    exact mem_biUnion.mpr ⟨_, mem_univ _, mem_news.mpr ⟨i, rfl, a, b⟩⟩

theorem announced_mono (z : Run n M) : Monotone (announced z) := by
  intro l r le x hx
  obtain ⟨i, lt, rfl⟩ := mem_announced.mp hx
  exact mem_announced.mpr ⟨i, lt.trans_le le, rfl⟩

private theorem stable_cut (i : Visitor z) (a : Fin (n + 1))
    (h : a ∈ stable (path i).samples) :
    ∃ t, (path i).pub < t ∧ t < (path i).save ∧
      (univ.biUnion fun p => ((path i).samples a.castSucc p).1.now) = announced z t := by
  obtain ⟨q, _, top⟩ := exists_max_image (univ : Finset (Fin n)) (atTime i a.castSucc)
    ⟨pid i, mem_univ _⟩
  obtain ⟨lo, hi⟩ := atTime_bound i a.castSucc q
  refine ⟨_, lo, hi, ?_⟩
  apply biUnion_congr rfl
  intro p hp
  have eq := (mem_filter.mp h).2 p
  rw [read_news, read_news] at eq
  rw [read_news]
  exact Subset.antisymm (news_mono (top p hp))
    (eq.symm ▸ news_mono ((path i).collect.ord _ _ a.castSucc_lt_succ q p).le)

private theorem helped_cut (i : Visitor z) (p : Fin n)
    (h : p ∈ helpers (path i).samples) :
    ∃ j : Visitor z, (path i).pub < (path j).pub ∧ (path j).save < (path i).save ∧
      ((path i).samples (Fin.last _) p).1.help = raw j := by
  have big := (mem_filter.mp h).2
  rw [read_news, read_news] at big
  obtain ⟨j, a, b, e⟩ := common_scan big
  exact ⟨j, (atTime_bound i _ _).1.trans_le a, b.trans (atTime_bound i _ _).2,
    by rw [read_news]; exact e⟩

theorem raw_cut (i : Visitor z) :
    ∃ t, (path i).pub < t ∧ t < (path i).save ∧ raw i = announced z t := by
  induction i using WellFounded.induction
    (measure (fun a : Visitor z => (path a).save)).wf with
  | h i ih =>
    unfold raw choose
    split
    · next h => exact stable_cut i _ (min'_mem _ h)
    · next h =>
      have g := helper_exists i h
      rw [dite_eq_left g]
      obtain ⟨j, a, b, e⟩ := helped_cut i _ (min'_mem _ g)
      obtain ⟨t, x, y, f⟩ := ih j b
      exact ⟨t, a.trans x, y.trans b, e.trans f⟩

theorem raw_entry (i : Visitor z) : entry i ∈ raw i := by
  obtain ⟨t, a, _, f⟩ := raw_cut i
  rw [f]
  exact mem_announced.mpr ⟨_, a, rfl⟩

theorem raw_pos (i : Visitor z) : 0 < (raw i).card := card_pos.mpr ⟨_, raw_entry i⟩

theorem raw_origin (i : Visitor z) {e : Entry n M} (h : e ∈ raw i) :
    ∃ j : Visitor z, entry j = e := by
  obtain ⟨t, _, _, f⟩ := raw_cut i
  rw [f] at h
  obtain ⟨j, _, eq⟩ := mem_announced.mp h
  exact ⟨j, eq⟩

theorem raw_chain (i j : Visitor z) : raw i ⊆ raw j ∨ raw j ⊆ raw i := by
  obtain ⟨s, _, _, e⟩ := raw_cut i
  obtain ⟨t, _, _, f⟩ := raw_cut j
  rw [e, f]
  exact (le_total s t).imp (fun h => announced_mono z h) (fun h => announced_mono z h)

theorem raw_sub (h : (raw i).card ≤ (raw j).card) : raw i ⊆ raw j :=
  (raw_chain i j).elim id fun sub => (eq_of_subset_of_card_le sub h).symm.subset

theorem raw_equal (h : (raw i).card = (raw j).card) : raw i = raw j :=
  Subset.antisymm (raw_sub h.le) (raw_sub h.ge)

theorem raw_early (lt : Before (steps i) (steps j)) :
    entry j ∉ raw i ∧ (raw i).card < (raw j).card := by
  have miss : entry j ∉ raw i := by
    obtain ⟨s, _, hi, e⟩ := raw_cut i
    rw [e]
    intro h
    obtain ⟨a, p, f⟩ := mem_announced.mp h
    obtain rfl := entry_injective f
    exact (hi.trans (lt _ (save_mem _) _ (pub_mem _))).not_gt p
  exact ⟨miss, lt_of_not_ge fun le => miss (raw_sub le (raw_entry j))⟩

end CommonTwoQueueImpl.Log.Run
