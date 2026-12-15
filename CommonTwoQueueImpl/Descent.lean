module

public import CommonTwoQueueImpl.Program

/-!
# Descending finite loops

'down f a n' runs stages n−1 through 0, stopping on the first successful
stage. It is total on arbitrary replies. Separate arguments will rule
out the fallback value a on actual executions.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

variable {Q R A : Type}

def Plan.down (f : ℕ → Plan Q R (Option A)) (a : A) : ℕ → Plan Q R A
  | 0 => .done a
  | n + 1 => (f n).bind fun r => match r with
    | some x => .done x
    | none => down f a n

namespace Tape

/-- 'lo' is the lowest stage reached, or zero in the empty loop. -/
structure Descent (T : Tape Q R) (f : ℕ → Plan Q R (Option A)) (n : ℕ)
    (s : Finset ℕ) (b a : A) where
  lo : ℕ
  part : ℕ → Finset ℕ
  out : ℕ → Option A
  bound : lo ≤ n
  strict : 0 < n → lo < n
  sub : ∀ i, lo ≤ i → i < n → part i ⊆ s
  cover : ∀ t ∈ s, ∃ i, lo ≤ i ∧ i < n ∧ t ∈ part i
  plays : ∀ i, lo ≤ i → i < n → T.Plays (f i) (part i) (out i)
  passed : ∀ i, lo < i → i < n → out i = none
  last : (out lo = some b ∧ lo < n) ∨ (lo = 0 ∧ out lo = none ∧ b = a)

variable {T : Tape Q R} {n : ℕ} {a b : A} {f : ℕ → Plan Q R (Option A)} {s : Finset ℕ}

theorem Plays.down (h : T.Plays (Plan.down f a n) s b) : Nonempty (Descent T f n s b a) := by
  induction n generalizing s with
  | zero =>
    rw [Plan.down, plays_done] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨0, default, fun _ => none, le_rfl, by simp, by simp, by simp, by simp, by simp,
      .inr ⟨rfl, rfl, rfl⟩⟩⟩
  | succ n ih =>
    rw [Plan.down] at h
    obtain ⟨u, v, r, rfl, _, stage, tail⟩ := h.split
    cases r with
    | some x =>
      obtain ⟨rfl, rfl⟩ := plays_done.mp tail
      rw [union_empty]
      refine ⟨⟨n, fun _ => u, fun _ => some b, by omega, by omega,
        fun _ _ _ => Subset.refl _, fun t ht => ⟨n, by omega, by omega, ht⟩, ?_, ?_,
        .inl ⟨rfl, by omega⟩⟩⟩
      · intro i l g
        obtain rfl : i = n := by omega
        exact stage
      · intro i l g
        omega
    | none =>
      obtain ⟨d⟩ := ih tail
      have le := d.bound
      refine ⟨⟨d.lo, fun i => if i = n then u else d.part i,
        fun i => if i = n then none else d.out i, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i l g
        split
        · exact subset_union_left
        · exact (d.sub i l (by omega)).trans subset_union_right
      · intro t ht
        rcases mem_union.mp ht with ht | ht
        · exact ⟨n, le, by omega, by simpa⟩
        · obtain ⟨i, l, g, h⟩ := d.cover t ht
          exact ⟨i, l, by omega, by simpa [g.ne]⟩
      · intro i l g
        split
        · next e => subst i; exact stage
        · exact d.plays i l (by omega)
      · intro i l g
        split
        · rfl
        · exact d.passed i l (by omega)
      · by_cases z : n = 0
        · have e : d.lo = n := by omega
          have last := d.last
          simp [e, z] at last
          simp [e, z, last]
        · have lt := d.strict (Nat.pos_of_ne_zero z)
          simpa [lt.ne, lt, Nat.lt_succ_of_lt lt] using d.last

end Tape
end CommonTwoQueueImpl
