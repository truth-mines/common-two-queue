module

public import CommonTwoQueueImpl.FIFO

/-!
# Assembling legal blocks of calls

A block covers exactly the indicated predicate without repetitions.
The ranked constructor appends a sequence of operations with consecutive
numbers while threading the exact queue contents through the sequence.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

variable {n : ℕ} {w : Work n} {P Q : Job n → Prop} {a b c : List Bits}

def Chunk (w : Work n) (P : Job n → Prop) (a b : List Bits) : Prop :=
  ∃ js : List (Job n), js.Nodup ∧ (∀ j, j ∈ js ↔ P j) ∧ Legal w js a b

namespace Chunk

theorem change (h : Chunk w P a b) (eq : ∀ j, P j ↔ Q j) : Chunk w Q a b := by
  obtain ⟨js, nd, mem, run⟩ := h
  exact ⟨js, nd, fun j => (mem j).trans (eq j), run⟩

theorem join (h : Chunk w P a b) (g : Chunk w Q b c) (apart : ∀ i, P i → ¬Q i) :
    Chunk w (fun j => P j ∨ Q j) a c := by
  obtain ⟨s, ns, ms, ls⟩ := h
  obtain ⟨t, nt, mt, lt⟩ := g
  refine ⟨s ++ t, List.nodup_append.mpr ⟨ns, nt, ?_⟩,
    fun j => List.mem_append.trans (or_congr (ms j) (mt j)), ls.append lt⟩
  rintro i hs j ht rfl
  exact apart _ ((ms _).mp hs) ((mt _).mp ht)

theorem one (j : Job n) (h : FIFO a (w.input j) (w.output j) b) :
    Chunk w (fun i => i = j) a b :=
  ⟨[j], by simp, fun _ => List.mem_singleton, .cons h (.nil _)⟩

theorem ranked {I : Type} (job : I → Job n) (rank : I → ℕ)
    (ij : Function.Injective job) (ir : Function.Injective rank)
    (state : ℕ → List Bits) {l u : ℕ} (le : l ≤ u)
    (covers : ∀ r, l ≤ r → r < u → ∃ i, rank i = r)
    (action : ∀ i, l ≤ rank i → rank i < u →
      FIFO (state (rank i)) (w.input (job i)) (w.output (job i)) (state (rank i + 1))) :
    Chunk w (fun j => ∃ i, job i = j ∧ l ≤ rank i ∧ rank i < u) (state l) (state u) := by
  induction u, le using Nat.le_induction with
  | base =>
    refine ⟨[], by simp, fun j => ?_, .nil _⟩
    exact iff_of_false (List.not_mem_nil) (by rintro ⟨i, _, a, b⟩; omega)
  | succ u le ih =>
    obtain ⟨i, eq⟩ := covers u le (Nat.lt_succ_self _)
    have h := ih (fun r a b => covers r a (Nat.lt_succ_of_lt b))
      (fun j a b => action j a (Nat.lt_succ_of_lt b))
    have step := action i (eq.symm ▸ le) (by omega)
    rw [eq] at step
    have sep : ∀ j, (∃ k, job k = j ∧ l ≤ rank k ∧ rank k < u) → j ≠ job i := by
      rintro j ⟨k, rfl, _, lt⟩ e
      obtain rfl := ij e
      exact lt.ne eq
    apply (h.join (one _ step) sep).change
    intro j
    constructor
    · rintro (⟨k, rfl, a, b⟩ | rfl)
      · exact ⟨k, rfl, a, Nat.lt_succ_of_lt b⟩
      · exact ⟨i, rfl, by omega, by omega⟩
    · rintro ⟨k, rfl, a, b⟩
      rcases (Nat.le_of_lt_succ b).eq_or_lt with same | lt
      · exact .inr (congrArg job (ir (same.trans eq.symm)))
      · exact .inl ⟨k, rfl, a, lt⟩

end Chunk
end CommonTwoQueueImpl.Queue
