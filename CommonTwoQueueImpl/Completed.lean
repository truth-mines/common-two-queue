module

public import CommonTwoQueueImpl.Blocks

/-!
# Exact FIFO for every completed hardware execution

The proof orders calls by their assigned instants, then forgets those
instants. It first assembles the list for an abstract log execution.
Substitution gives a list of the same invocations with the same answers
respecting every real-time separation in the hardware execution.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

variable {n : ℕ}

namespace Run

variable {z : Run n} {t : ℕ}

theorem Ordering.history (o : Ordering z) (ht : t ≤ z.length) :
    ∃ js : List (Job n), js.Nodup ∧ (∀ j, j ∈ js ↔ ∃ k < t, z.Due k j) ∧
      js.Pairwise (fun i j => ¬Before (z.pos.times j) (z.pos.times i)) ∧
      Legal z.work js [] (o.contents t) := by
  induction t with
  | zero =>
    have nil : o.contents 0 = [] := by
      rw [contents, init]
      rfl
    rw [nil]
    exact ⟨[], by simp, by simp, .nil, .nil _⟩
  | succ t ih =>
    obtain ⟨s, ns, ms, ps, ls⟩ := ih (by omega)
    obtain ⟨u, nu, mu, lu⟩ := o.block ht
    refine ⟨s ++ u, List.nodup_append.mpr ⟨ns, nu, ?_⟩, fun j => ?_,
      List.pairwise_append.mpr ⟨ps, ?_, ?_⟩, ls.append lu⟩
    · rintro i hi j hj rfl
      obtain ⟨k, lt, due⟩ := (ms i).mp hi
      exact lt.ne (due.unique ((mu i).mp hj))
    · rw [List.mem_append, ms, mu]
      constructor
      · rintro (⟨k, lt, h⟩ | h)
        · exact ⟨k, Nat.lt_succ_of_lt lt, h⟩
        · exact ⟨t, Nat.lt_succ_self _, h⟩
      · rintro ⟨k, lt, h⟩
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | l
        · exact .inr h
        · exact .inl ⟨_, l, h⟩
    · exact List.pairwise_of_forall_mem_list fun i hi j hj =>
        ((mu i).mp hi).compatible ((mu j).mp hj) le_rfl
    · intro i hi j hj
      obtain ⟨k, lt, h⟩ := (ms i).mp hi
      exact h.compatible ((mu j).mp hj) lt.le

theorem linear (z : Run n) :
    Linear z.work (fun i j => Before (z.pos.times i) (z.pos.times j)) := by
  obtain ⟨o⟩ := ordering z
  obtain ⟨js, nd, mem, ord, run⟩ := o.history (t := z.length) le_rfl
  exact ⟨js, nd, fun j => (mem j).trans due_iff.symm, ord, _, run⟩

end Run

theorem completed {w : Work n} {a : Placement w.jobs} {T : Log.Strip n (Message n)}
    (mem : RAM.Run a.steps T) (h : w.Runs a T program) :
    Linear w (fun i j => Before (a.times i) (a.times j)) := by
  obtain ⟨b, U, l, preserves, total, runs, atomic⟩ := Log.abstract_run (p := client) mem h
  let z : Run n := ⟨w, b, U, l, total, runs, atomic⟩
  exact z.linear.mono preserves

end CommonTwoQueueImpl.Queue
