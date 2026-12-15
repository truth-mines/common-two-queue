module

public import CommonTwoQueueImpl.Calls

/-!
# Replacing interleaved calls by ordered atomic actions

The conclusion of 'Calls.Split.substitute' concerns an arbitrary client
program. Ordering subcalls by their physical return times would be too
restrictive. The proof uses any bijective numbering preserving physical
precedence and matching the library's inputs and outputs on the new tape.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

variable {Q R A B X Y : Type} {n : ℕ}

structure Serial {jobs : Finset (Job n)} (a : Placement jobs) where
  rank : Job n → ℕ
  unique : Set.InjOn rank ↑jobs
  dense : jobs.image rank = range jobs.card
  early : ∀ i ∈ jobs, ∀ j ∈ jobs, Before (a.times i) (a.times j) → rank i < rank j

namespace Serial

variable {w : Calls n A B} {a : Placement w.jobs} (s : Serial a)

def Matches (s : Serial a) (T : Tape A B) : Prop :=
  ∀ i ∈ w.jobs, T.query (s.rank i) = w.input i ∧ T.reply (s.rank i) = w.output i

theorem lt {i : Job n} (hi : i ∈ w.jobs) : s.rank i < w.jobs.card := by
  rw [← mem_range, ← s.dense]
  exact mem_image_of_mem _ hi

theorem onto {t : ℕ} (ht : t < w.jobs.card) : ∃ i ∈ w.jobs, s.rank i = t := by
  rw [← mem_range, ← s.dense, mem_image] at ht
  exact ht

end Serial

namespace Calls.Split

variable {w : Calls n A B} {d : Job n → Expansion n Q R}
  {a : Placement w.jobs} {impl : Job n → Q → Plan X Y R}
  {T : Tape X Y} {p : Job n → A → Plan Q R B}
  {h : w.Split d a impl T p} (s : Serial h.place)

def numbered (j : Job n) : Finset ℕ :=
  (d j).localTime.image fun k => s.rank (j.child k)

theorem before {i j : Job n} (hi : i ∈ w.jobs) (hj : j ∈ w.jobs)
    (lt : Before (a.times i) (a.times j)) : Before (numbered s i) (numbered s j) := by
  intro x hx y hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
  apply s.early _ (w.child_mem d hi hk) _ (w.child_mem d hj hl)
  rw [h.times_child, h.times_child]
  exact lt.mono (h.inside hi hk) (h.inside hj hl)

def projected : Placement w.jobs where
  times := numbered s
  apart := by
    intro i hi j hj ne
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    obtain ⟨l, hl, eq⟩ := mem_image.mp ht'
    exact ne (Job.child_eq (s.unique (w.child_mem d hi hk) (w.child_mem d hj hl) eq.symm)).1
  serial := by
    intro i hi j hj ne eq
    exact (a.serial _ hi _ hj ne eq).imp (before s hi hj) (before s hj hi)

theorem preserves : a.Preserves (projected s) := fun _ hi _ hj => before s hi hj

theorem total : (projected s).steps = range (w.children d).jobs.card := by
  ext t
  rw [Placement.mem_steps, ← s.dense, mem_image]
  constructor
  · rintro ⟨j, hj, ht⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    exact ⟨_, w.child_mem d hj hk, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨j, hj, k, hk, rfl⟩ := (w.mem_children d).mp hv
    exact ⟨_, hj, mem_image.mpr ⟨_, hk, rfl⟩⟩

theorem substitute {U : Tape Q R} (agree : s.Matches U) :
    w.Runs (projected s) U p := by
  intro j hj
  apply (h.client _ hj).reindex (fun k => s.rank (j.child k))
  · intro k hk l hl lt
    apply s.early _ (w.child_mem d hj hk) _ (w.child_mem d hj hl)
    rw [h.times_child, h.times_child]
    exact (d j).ordered _ hk _ hl lt
  · intro k hk
    simpa using agree _ (w.child_mem d hj hk)

end Calls.Split
end CommonTwoQueueImpl
