module

public import CommonTwoQueueImpl.Permutation
public import CommonTwoQueueImpl.Chunks

/-!
# Placing all jobs on the time line

The order at each log step is first the empty responses assigned to
its starting cut, then all activations, then all removals released by
the step. All ties are between overlapping operations.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {j i : Job n} {s t : ℕ}

abbrev Miss (z : Run n) := {d : Receiver z // ¬∃ r, Award d r}

noncomputable def instant (f : Miss z) : ℕ := (absence f.property).2.2.choose

theorem instant_spec (f : Miss z) : z.During f.val.val (instant f) ∧
    (z.state (instant f)).guard = (z.state (instant f)).limit :=
  (absence f.property).2.2.choose_spec

theorem miss_ne (f : Miss z) (w : Winner z) : f.val.val ≠ w.val.val := by
  intro eq
  have e : f.val = w.val := Subtype.ext eq
  exact f.property (e.symm ▸ w.property)

def EmptyAt (z : Run n) (t : ℕ) (j : Job n) : Prop :=
  ∃ f : Miss z, f.val.val = j ∧ instant f = t

def PutAt (z : Run n) (t : ℕ) (j : Job n) : Prop :=
  ∃ e : Sender z, e.val = j ∧ activation e = t

def TakeAt (z : Run n) (t : ℕ) (j : Job n) : Prop :=
  ∃ w : Winner z, w.val.val = j ∧ release w = t

def Due (z : Run n) (t : ℕ) (j : Job n) := z.EmptyAt t j ∨ z.PutAt t j ∨ z.TakeAt t j

theorem put_apart (h : z.PutAt s j) : ¬z.TakeAt t j := by
  obtain ⟨e, rfl, _⟩ := h
  rintro ⟨w, eq, _⟩
  exact sender_ne e w.val eq.symm

theorem empty_apart (h : z.EmptyAt s j) : ¬(z.PutAt t j ∨ z.TakeAt t j) := by
  obtain ⟨f, rfl, _⟩ := h
  rintro (⟨e, eq, _⟩ | ⟨w, eq, _⟩)
  · exact sender_ne e f.val eq
  · exact miss_ne f w eq.symm

theorem Due.unique (h : z.Due s j) (g : z.Due t j) : s = t := by
  rcases h with a | b
  · rcases g with c | d
    · obtain ⟨f, rfl, rfl⟩ := a
      obtain ⟨f', eq, rfl⟩ := c
      exact congrArg instant (Subtype.ext (Subtype.ext eq.symm))
    · exact False.elim (empty_apart a d)
  rcases g with a | d
  · exact False.elim (empty_apart a b)
  rcases b with b | b <;> rcases d with d | d
  · obtain ⟨e, rfl, rfl⟩ := b
    obtain ⟨e', eq, rfl⟩ := d
    exact congrArg activation (Subtype.ext eq.symm)
  · exact False.elim (put_apart b d)
  · exact False.elim (put_apart d b)
  · obtain ⟨w, rfl, rfl⟩ := b
    obtain ⟨w', eq, rfl⟩ := d
    exact congrArg release (Subtype.ext (Subtype.ext eq.symm))

theorem Due.spec (h : z.Due t j) : j ∈ z.work.jobs ∧ z.During j t := by
  rcases h with ⟨f, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨w, rfl, rfl⟩
  · exact ⟨receiver_mem _, (instant_spec f).1⟩
  · exact ⟨sender_mem _, activation_during e⟩
  · exact ⟨receiver_mem _, release_during w⟩

theorem due_iff : j ∈ z.work.jobs ↔ ∃ t < z.length, z.Due t j := by
  constructor
  · intro hj
    suffices ∃ t, z.Due t j by
      obtain ⟨t, h⟩ := this
      exact ⟨t, during_lt hj h.spec.2, h⟩
    by_cases h : z.work.input j = .dequeue
    · let d : Receiver z := ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
      by_cases ok : ∃ r, Award d r
      · exact ⟨_, .inr (.inr ⟨⟨d, ok⟩, rfl, rfl⟩)⟩
      · exact ⟨_, .inl ⟨⟨d, ok⟩, rfl, rfl⟩⟩
    · let e : Sender z := ⟨j, mem_filter.mpr ⟨hj, h⟩⟩
      exact ⟨_, .inr (.inl ⟨e, rfl, rfl⟩)⟩
  · rintro ⟨t, _, h⟩
    exact h.spec.1

theorem Due.compatible (h : z.Due s i) (g : z.Due t j) (le : s ≤ t) :
    ¬Before (z.pos.times j) (z.pos.times i) := by
  obtain ⟨l, hl, _, _, lo, _⟩ := h.spec.2
  obtain ⟨_, _, u, hu, _, hi⟩ := g.spec.2
  exact fun early => (lo.trans (le.trans hi)).not_gt (early _ hu _ hl)

end CommonTwoQueueImpl.Queue.Run
