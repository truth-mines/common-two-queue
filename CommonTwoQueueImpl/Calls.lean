module

public import CommonTwoQueueImpl.Expansion

/-!
# Interleaving and sequential substitution

A workload lists completed calls and their inputs and outputs. A placement
records the step times of each call. Every process is sequential, and
different calls have disjoint step sets even across processes.

Expansion of all calls together accounts for every hardware step exactly
once. A linearization of the resulting library calls then gives another
placement of the *same* workload, now on the abstract tape.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

variable {Q R A B X Y : Type} {n : ℕ}

structure Calls (n : ℕ) (A B : Type) where
  jobs : Finset (Job n)
  input : Job n → A
  output : Job n → B

structure Placement (jobs : Finset (Job n)) where
  times : Job n → Finset ℕ
  apart : ∀ i ∈ jobs, ∀ j ∈ jobs, i ≠ j → Disjoint (times i) (times j)
  serial : ∀ i ∈ jobs, ∀ j ∈ jobs, i ≠ j → i.1 = j.1 →
    Before (times i) (times j) ∨ Before (times j) (times i)

namespace Placement

variable {jobs : Finset (Job n)} (a : Placement jobs)

def steps : Finset ℕ := jobs.biUnion a.times

theorem mem_steps {t : ℕ} : t ∈ a.steps ↔ ∃ j ∈ jobs, t ∈ a.times j := mem_biUnion

theorem subset {j : Job n} (hj : j ∈ jobs) : a.times j ⊆ a.steps :=
  fun _ h => a.mem_steps.mpr ⟨_, hj, h⟩

theorem unique {i j : Job n} {t : ℕ} (hi : i ∈ jobs) (hj : j ∈ jobs)
    (ti : t ∈ a.times i) (tj : t ∈ a.times j) : i = j :=
  by_contra fun ne => disjoint_left.mp (a.apart i hi j hj ne) ti tj

/-- All time separations visible to a client are preserved. -/
def Preserves (b : Placement jobs) : Prop :=
  ∀ i ∈ jobs, ∀ j ∈ jobs, Before (a.times i) (a.times j) → Before (b.times i) (b.times j)

end Placement

namespace Calls

variable (w : Calls n A B) (d : Job n → Expansion n Q R)

def Runs (a : Placement w.jobs) (T : Tape X Y) (p : Job n → A → Plan X Y B) : Prop :=
  ∀ j ∈ w.jobs, T.Plays (p j (w.input j)) (a.times j) (w.output j)

def Inlined (impl : Job n → Q → Plan X Y R) (p : Job n → A → Plan Q R B)
    (j : Job n) (x : A) : Plan X Y B := (p j x).compile impl j 0

def parent (v : Job n) : Job n := (v.1, v.2.unpair.1)
def index (v : Job n) : ℕ := v.2.unpair.2

@[simp] theorem parent_child (j : Job n) (k : ℕ) : parent (j.child k) = j := by
  simp [parent, Job.child]

@[simp] theorem index_child (j : Job n) (k : ℕ) : index (j.child k) = k := by
  simp [index, Job.child]

def children : Calls n Q R where
  jobs := w.jobs.biUnion fun j => (d j).localTime.image (Job.child j)
  input v := (d (parent v)).tape.query (index v)
  output v := (d (parent v)).tape.reply (index v)

theorem mem_children {v : Job n} : v ∈ (w.children d).jobs ↔
    ∃ j ∈ w.jobs, ∃ k ∈ (d j).localTime, j.child k = v := by
  simp [children]

theorem child_mem {j : Job n} {k : ℕ} (hj : j ∈ w.jobs) (hk : k ∈ (d j).localTime) :
    j.child k ∈ (w.children d).jobs :=
  (w.mem_children d).mpr ⟨_, hj, _, hk, rfl⟩

@[simp] theorem input_child (j : Job n) (k : ℕ) :
    (w.children d).input (j.child k) = (d j).tape.query k := by simp [children]

@[simp] theorem output_child (j : Job n) (k : ℕ) :
    (w.children d).output (j.child k) = (d j).tape.reply k := by simp [children]

/-- Every hardware step of a parent belongs to a subcall. -/
structure Split (a : Placement w.jobs) (impl : Job n → Q → Plan X Y R)
    (T : Tape X Y) (p : Job n → A → Plan Q R B) : Prop where
  span : ∀ j ∈ w.jobs, a.times j = (d j).span
  library : ∀ j ∈ w.jobs, (d j).Runs impl T j
  client : ∀ j ∈ w.jobs, (d j).tape.Plays (p j (w.input j)) (d j).localTime (w.output j)

variable {w d} {a : Placement w.jobs} {impl : Job n → Q → Plan X Y R}
  {T : Tape X Y} {p : Job n → A → Plan Q R B}

theorem Runs.split [Inhabited Q] [Inhabited R] (h : w.Runs a T (Inlined impl p)) :
    ∃ d : Job n → Expansion n Q R, w.Split d a impl T p := by
  let _ : Inhabited (Expansion n Q R) := ⟨⟨∅, ⟨default, default⟩, default, by simp⟩⟩
  choose! d hd using fun j hj => Expansion.extract (h j hj)
  exact ⟨d, fun j hj => (hd j hj).2.1, fun j hj => (hd j hj).2.2.1,
    fun j hj => (hd j hj).2.2.2⟩

namespace Split

variable (h : w.Split d a impl T p)

include h in
theorem inside {j : Job n} {k : ℕ} (hj : j ∈ w.jobs) (hk : k ∈ (d j).localTime) :
    (d j).block k ⊆ a.times j := (h.span j hj).symm ▸ (d j).subset hk

include h in
private theorem ordered {i j : Job n} {k l : ℕ} (hi : i ∈ w.jobs) (hj : j ∈ w.jobs)
    (hk : k ∈ (d i).localTime) (hl : l ∈ (d j).localTime)
    (ne : i.child k ≠ j.child l) (eq : i.1 = j.1) :
    Before ((d i).block k) ((d j).block l) ∨ Before ((d j).block l) ((d i).block k) := by
  by_cases same : i = j
  · subst j
    rcases lt_or_gt_of_ne (show k ≠ l by rintro rfl; contradiction) with lt | gt
    · exact .inl ((d i).ordered _ hk _ hl lt)
    · exact .inr ((d i).ordered _ hl _ hk gt)
  · exact (a.serial _ hi _ hj same eq).imp
      (fun z => z.mono (h.inside hi hk) (h.inside hj hl))
      (fun z => z.mono (h.inside hj hl) (h.inside hi hk))

def place (h : w.Split d a impl T p) : Placement (w.children d).jobs where
  times v := (d (parent v)).block (index v)
  apart := by
    intro x hx y hy ne
    obtain ⟨i, hi, k, hk, rfl⟩ := (w.mem_children d).mp hx
    obtain ⟨j, hj, l, hl, rfl⟩ := (w.mem_children d).mp hy
    simp only [parent_child, index_child]
    by_cases same : i = j
    · subst j
      exact (h.ordered hi hj hk hl ne rfl).elim Before.disjoint
        (fun z => z.disjoint.symm)
    · exact (a.apart _ hi _ hj same).mono (h.inside hi hk) (h.inside hj hl)
  serial := by
    intro x hx y hy ne eq
    obtain ⟨i, hi, k, hk, rfl⟩ := (w.mem_children d).mp hx
    obtain ⟨j, hj, l, hl, rfl⟩ := (w.mem_children d).mp hy
    simp only [parent_child, index_child]
    exact h.ordered hi hj hk hl ne eq

@[simp] theorem times_child (j : Job n) (k : ℕ) :
    h.place.times (j.child k) = (d j).block k := by simp [place]

theorem steps : h.place.steps = a.steps := by
  ext t
  rw [Placement.mem_steps, Placement.mem_steps]
  constructor
  · rintro ⟨v, hv, ht⟩
    obtain ⟨j, hj, k, hk, rfl⟩ := (w.mem_children d).mp hv
    rw [h.times_child] at ht
    exact ⟨_, hj, h.inside hj hk ht⟩
  · rintro ⟨j, hj, ht⟩
    rw [h.span j hj, Expansion.span] at ht
    obtain ⟨k, hk, htk⟩ := mem_biUnion.mp ht
    exact ⟨_, w.child_mem d hj hk, by rw [h.times_child]; exact htk⟩

theorem runs : (w.children d).Runs h.place T impl := by
  intro v hv
  obtain ⟨j, hj, k, hk, rfl⟩ := (w.mem_children d).mp hv
  rw [input_child, output_child, h.times_child]
  exact h.library j hj k hk

end Split
end Calls
end CommonTwoQueueImpl
