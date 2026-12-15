module

public import CommonTwoQueueImpl.Simulation
public import CommonTwoQueueImpl.Criterion

/-!
# Transfer of linearizability and wait-freedom

The same completion and the same sequential order work in the two
executions. The hypothesis on the owner's ticks in the progress
condition is unchanged as well.
-/

public section

namespace CommonTwoQueueImpl.Wire

variable {L K V : Type} {n : ℕ} [Codec V] [Inhabited V]
  {c : Layout L K} {e : Event n (RAM.Op L K V) (V × Bool)} {f : Event n Raw RawReply}

theorem Related.start_iff (h : Related c e f) (j : Job n) (x : Request) :
    e = .start j x ↔ f = .start j x := by cases h <;> simp

theorem Related.finish_iff (h : Related c e f) (j : Job n) (y : Answer) :
    e = .finish j y ↔ f = .finish j y := by cases h <;> simp

variable [DecidableEq L] [DecidableEq K]

theorem correct (c : Layout L K) {d : Driver n (RAM.Op L K V) (V × Bool)}
    (h : Correct RAM.hardware d) :
    Correct RAM.hardware (compile c d) := by
  intro a
  obtain ⟨lin, wf⟩ := h a
  have starts := fun t => (events c d a t).start_iff
  have ends := fun t => (events c d a t).finish_iff
  constructor
  · intro l
    obtain ⟨w, cov, ok⟩ := lin l
    refine ⟨w, ⟨fun j => ?_, fun t lt j x g => ?_, fun t lt j y g => ?_⟩, ok.mono ?_⟩
    · rw [cov.jobs]
      constructor
      · rintro ⟨t, lt, x, g⟩
        exact ⟨t, lt, x, (starts t j x).mp g⟩
      · rintro ⟨t, lt, x, g⟩
        exact ⟨t, lt, x, (starts t j x).mpr g⟩
    · exact cov.arguments t lt j x ((starts t j x).mpr g)
    · exact cov.responses t lt j y ((ends t j y).mpr g)
    · rintro i _ j _ (localOrder | ⟨s, hs, t, ht, lt, ⟨y, u⟩, x, v⟩)
      · exact .inl localOrder
      · exact .inr ⟨s, hs, t, ht, lt, ⟨y, (ends s i y).mpr u⟩, x, (starts t j x).mpr v⟩
  · intro t j x start more
    obtain ⟨k, lt, y, g⟩ := wf t j x ((starts t j x).mpr start) more
    exact ⟨k, lt, y, (ends k j y).mp g⟩

end CommonTwoQueueImpl.Wire
