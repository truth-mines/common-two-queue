module

public import CommonTwoQueueImpl.Serialize

/-!
# Using the log in a client program

'abstract_run' eliminates the whole intermediate object from an
arbitrary completed hardware execution. Its conclusions refer to
the same calls and answers, and no new real-time inversion is allowed.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] [Inhabited M]

namespace Run

theorem linear (z : Run n M) :
    ∃ U : Tape M (View n M), z.order.Matches U ∧ Atomic z.work.jobs.card U := by
  have pick : ∀ t < z.work.jobs.card, ∃ x : M,
      ∀ j ∈ z.work.jobs, z.order.rank j = t → x = z.work.input j := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := z.order.onto ht
    exact ⟨z.work.input i, fun j hj eq => congrArg z.work.input (z.order.unique hi hj eq.symm)⟩
  choose! q hq using pick
  refine ⟨⟨q, prior z.work z.order.rank⟩, fun j hj => ⟨hq _ (z.order.lt hj) _ hj rfl,
    (serialized (z := z) ⟨j, hj⟩).symm⟩, ?_, ?_⟩
  · simp [prior]
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := z.order.onto ht
    change ∃ j, (j, q _) ∉ prior _ _ _ ∧ prior _ _ _ = insert _ (prior _ _ _)
    refine ⟨i, ?_, ?_⟩
    · intro h
      obtain ⟨j, _, lt, eq⟩ := mem_prior.mp h
      obtain rfl := (Prod.mk.inj eq).1
      exact lt_irrefl _ lt
    · dsimp only
      rw [hq _ ht _ hi rfl]
      ext e
      rw [mem_prior, mem_insert, mem_prior]
      constructor
      · rintro ⟨j, hj, lt, rfl⟩
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq | less
        · exact .inl (congrArg (fun a => (a, z.work.input a)) (z.order.unique hj hi eq))
        · exact .inr ⟨_, hj, less, rfl⟩
      · rintro (rfl | ⟨j, hj, lt, rfl⟩)
        · exact ⟨_, hi, Nat.lt_succ_self _, rfl⟩
        · exact ⟨_, hj, Nat.lt_succ_of_lt lt, rfl⟩

end Run

/-- Substitution for arbitrary clients with finite completed histories. -/
theorem abstract_run {A B : Type} {w : Calls n A B} {a : Placement w.jobs} {T : Strip n M}
    {p : Job n → A → Plan M (View n M) B}
    (mem : RAM.Run a.steps T) (h : w.Runs a T (Calls.Inlined append p)) :
    ∃ (b : Placement w.jobs) (U : Tape M (View n M)) (length : ℕ),
      a.Preserves b ∧ b.steps = range length ∧ w.Runs b U p ∧ Atomic length U := by
  obtain ⟨d, exp⟩ := h.split
  let mem' : RAM.Run exp.place.steps T := exp.steps.symm ▸ mem
  let z : Run n M := ⟨w.children d, exp.place, T, mem', exp.runs⟩
  obtain ⟨U, agree, atomic⟩ := z.linear
  exact ⟨Calls.Split.projected (h := exp) z.order, U, _, Calls.Split.preserves (h := exp) z.order,
    Calls.Split.total (h := exp) z.order, Calls.Split.substitute (h := exp) z.order agree, atomic⟩

end CommonTwoQueueImpl.Log
