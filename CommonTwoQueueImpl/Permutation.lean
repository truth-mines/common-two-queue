module

public import CommonTwoQueueImpl.Matching
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.Sets

/-!
# Ordering enqueues within each activation batch

A matching of only the removed items need not cover the whole batch.
Extend it to a permutation by swapping images within one batch at a
time. This choice is made for the linearization of a completed run.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset
open scoped Classical

variable {n : ℕ} {z : Run n}

private theorem extend_matching (f : Winner z → Sender z) (inj : Function.Injective f)
    (same : ∀ w, activation (f w) = activation (rep w)) (s : Finset (Winner z)) :
    ∃ π : Equiv.Perm (Sender z), (∀ e, activation (π e) = activation e) ∧
      ∀ w ∈ s, π (rep w) = f w := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, fun _ => rfl, by simp⟩
  | @insert w s fresh ih =>
    obtain ⟨π, stay, cover⟩ := ih
    refine ⟨π.trans (Equiv.swap (π (rep w)) (f w)), fun e => ?_, fun v hv => ?_⟩
    · simp only [Equiv.trans_apply, Equiv.swap_apply_def]
      have h := (stay (rep w)).trans (same w).symm
      split
      · next eq => exact h.symm.trans ((congrArg activation eq.symm).trans (stay e))
      · split
        · next eq => exact h.trans ((congrArg activation eq.symm).trans (stay e))
        · exact stay e
    · rw [Equiv.trans_apply]
      rcases mem_insert.mp hv with rfl | hv
      · exact Equiv.swap_apply_left _ _
      · have ne : v ≠ w := fun eq => fresh (eq ▸ hv)
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => ne (rep_inj (π.injective h)))
          (fun h => ne (inj ((cover v hv).symm.trans h))), cover v hv]

structure Ordering (z : Run n) where
  perm : Equiv.Perm (Sender z)
  stay : ∀ e, activation (perm e) = activation e
  answer : ∀ w : Winner z, z.work.output w.val.val = .item (value (perm (rep w)))

theorem ordering (z : Run n) : Nonempty (Ordering z) := by
  obtain ⟨f, inj, info⟩ := matching z
  obtain ⟨π, stay, cover⟩ := extend_matching f inj (fun w => (info w).1) univ
  exact ⟨π, stay, fun w => by rw [cover w (mem_univ w)]; exact (info w).2⟩

namespace Ordering

variable (o : Ordering z)

/-- The original index of the preimage is the final enqueue rank. -/
noncomputable def rank (e : Sender z) : ℕ := original (o.perm.symm e)

theorem rank_inj : Function.Injective o.rank :=
  original_inj.comp o.perm.symm.injective

theorem rank_surj {r : ℕ} (h : r < (z.state z.length).limit) : ∃ e, o.rank e = r := by
  obtain ⟨e, eq⟩ := original_surj le_rfl (h.trans_le (limit_le le_rfl))
  exact ⟨o.perm e, by rw [rank, o.perm.symm_apply_apply, eq]⟩

theorem rank_time (e : Sender z) : z.supply.Cross (o.rank e) (activation e) := by
  have eq := o.stay (o.perm.symm e)
  rw [o.perm.apply_symm_apply] at eq
  rw [eq]
  exact activation_spec _

theorem matches_rank (w : Winner z) (e : Sender z) (h : o.rank e = number w) :
    z.work.output w.val.val = .item (value e) := by
  have eq : o.perm.symm e = rep w := original_inj (h.trans (rep_spec w).symm)
  rw [o.answer, ← eq, o.perm.apply_symm_apply]

end Ordering
end CommonTwoQueueImpl.Queue.Run
