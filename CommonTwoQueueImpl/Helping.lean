module

public import CommonTwoQueueImpl.News
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Termination of a scan under arbitrary interference

When no two successive collects agree, n+1 changes occur on n
registers. Two new announcements by the same process force a saved
scan whose whole interval is inside the current scan. This works even
when that saved result was itself obtained by helping.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {p : Fin n} {l u : ℕ}

private theorem two_changes (h : (news z p l).now.card + 2 ≤ (news z p u).now.card) :
    ∃ i j : Visitor z, p = pid i ∧ p = pid j ∧ i ≠ j ∧
      (l ≤ (path i).pub ∧ (path i).pub < u) ∧ (l ≤ (path j).pub ∧ (path j).pub < u) := by
  let a := (news z p l).now
  let b := (news z p u).now
  have one : ¬b ⊆ a := fun g => by
    have := card_le_card g
    change a.card + 2 ≤ b.card at h
    omega
  obtain ⟨x, xb, xa⟩ := not_subset.mp one
  have two : ¬b ⊆ insert x a := fun g => by
    have := card_le_card g
    rw [card_insert_of_notMem xa] at this
    change a.card + 2 ≤ b.card at h
    omega
  obtain ⟨y, yb, ya⟩ := not_subset.mp two
  obtain ⟨i, pi, hi, rfl⟩ := mem_news.mp xb
  obtain ⟨j, pj, hj, rfl⟩ := mem_news.mp yb
  refine ⟨i, j, pi, pj, ?_, ⟨?_, hi⟩, ?_, hj⟩
  · rintro rfl
    exact ya (mem_insert_self _ _)
  · exact le_of_not_gt fun lt => xa (mem_news.mpr ⟨i, pi, lt, rfl⟩)
  · exact le_of_not_gt fun lt => ya (mem_insert_of_mem (mem_news.mpr ⟨j, pj, lt, rfl⟩))

theorem common_scan (h : (news z p l).now.card + 2 ≤ (news z p u).now.card) :
    ∃ i : Visitor z, l ≤ (path i).pub ∧ (path i).save < u ∧ (news z p u).help = raw i := by
  obtain ⟨i, j, pi, pj, ne, hi, hj⟩ := two_changes h
  have earlier : ∃ a : Visitor z, p = pid a ∧ l ≤ (path a).pub ∧ (path a).save < u := by
    rcases serial ne (pi.symm.trans pj) with lt | lt
    · exact ⟨i, pi, hi.1, (lt _ (save_mem _) _ (pub_mem _)).trans hj.2⟩
    · exact ⟨j, pj, hj.1, (lt _ (save_mem _) _ (pub_mem _)).trans hi.2⟩
  obtain ⟨a, pa, lo, up⟩ := earlier
  obtain ⟨b, ab, le, bu, e⟩ := helped up
  rw [pa]
  refine ⟨b, ?_, bu, e⟩
  by_cases same : a = b
  · exact same ▸ lo
  · rcases serial same ab with lt | lt
    · exact lo.trans (lt _ (pub_mem _) _ (pub_mem _)).le
    · exact False.elim (le.not_gt (lt _ (save_mem _) _ (save_mem _)))

noncomputable abbrev atTime (i : Visitor z) (a : Fin (n + 2)) (p : Fin n) :=
  (path i).collect.read a p

theorem read_news (i : Visitor z) (a : Fin (n + 2)) (p : Fin n) :
    ((path i).samples a p).1 = news z p (atTime i a p) := by
  rw [← (path i).collect.reply a p]
  exact RAM.read_eq z.mem (active i (scan_sub i ((path i).collect.mem a p)))
    ((path i).collect.query a p)

theorem atTime_bound (i : Visitor z) (a : Fin (n + 2)) (p : Fin n) :
    (path i).pub < atTime i a p ∧ atTime i a p < (path i).save :=
  (path i).middle _ ((path i).collect.mem a p)

theorem sample_mono (i : Visitor z) (p : Fin n) {a b : Fin (n + 2)} (le : a ≤ b) :
    ((path i).samples a p).1.now ⊆ ((path i).samples b p).1.now := by
  rw [read_news, read_news]
  rcases le.eq_or_lt with rfl | lt
  · exact Subset.refl _
  · exact news_mono ((path i).collect.ord _ _ lt _ _).le

private theorem changed (i : Visitor z) (h : ¬(stable (path i).samples).Nonempty)
    (a : Fin (n + 1)) :
    ∃ p, ((path i).samples a.castSucc p).1.now.card <
      ((path i).samples a.succ p).1.now.card := by
  by_contra g
  apply h
  refine ⟨a, mem_filter.mpr ⟨mem_univ _, fun p => ?_⟩⟩
  exact eq_of_subset_of_card_le (sample_mono i p a.castSucc_lt_succ.le)
    (le_of_not_gt fun lt => g ⟨p, lt⟩)

theorem helper_exists (i : Visitor z) (h : ¬(stable (path i).samples).Nonempty) :
    (helpers (path i).samples).Nonempty := by
  choose f hf using changed i h
  have two : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a, b, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact ⟨a, b, lt, eq⟩
    · exact ⟨b, a, lt, eq.symm⟩
  obtain ⟨a, b, lt, eq⟩ := two
  refine ⟨f a, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  have h₁ := hf a
  have h₂ := hf b
  rw [← eq] at h₂
  have lo := card_le_card (sample_mono i (f a) (show (0 : Fin (n+2)) ≤ a.castSucc from
    Fin.zero_le _))
  have mid := card_le_card (sample_mono i (f a) (show a.succ ≤ b.castSucc from lt))
  have hi := card_le_card (sample_mono i (f a) (Fin.le_last b.succ))
  omega

end CommonTwoQueueImpl.Log.Run
