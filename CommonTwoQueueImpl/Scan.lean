module

public import CommonTwoQueueImpl.Program
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite scans

A scan is a loop over a fixed finite set of indices. Each iteration
can itself be a nontrivial program. In particular reading a vector of
registers is always a sequence of individual reads.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

variable {Q R A : Type} {m : ℕ}

namespace Plan

def scan : (m : ℕ) → (Fin m → Plan Q R A) → Plan Q R (Fin m → A)
  | 0, _ => .done Fin.elim0
  | m + 1, p => (p 0).bind fun a =>
      (scan m fun i => p i.succ).bind fun b => .done (Fin.cons a b)

end Plan

namespace Tape

structure Sections (m : ℕ) (s : Finset ℕ) where
  times : Fin m → Finset ℕ
  sub : ∀ i, times i ⊆ s
  cover : ∀ t ∈ s, ∃ i, t ∈ times i
  ord : ∀ i j, i < j → Before (times i) (times j)

variable {T : Tape Q R} {s : Finset ℕ} {p : Fin m → Plan Q R A} {b : Fin m → A}

theorem Plays.scan (h : T.Plays (Plan.scan m p) s b) :
    ∃ a : Sections m s, ∀ i, T.Plays (p i) (a.times i) (b i) := by
  induction m generalizing s with
  | zero =>
    rw [Plan.scan, plays_done] at h
    obtain ⟨rfl, _⟩ := h
    exact ⟨⟨Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ m ih =>
    rw [Plan.scan] at h
    obtain ⟨u, v, x, rfl, uv, first, rest⟩ := h.split
    obtain ⟨v, w, y, rfl, _, hscan, last⟩ := rest.split
    obtain ⟨rfl, rfl⟩ := plays_done.mp last
    rw [union_empty] at uv ⊢
    obtain ⟨a, ha⟩ := ih hscan
    refine ⟨⟨Fin.cons u a.times, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using (a.sub i).trans (subset_union_right (s₁ := u) (s₂ := v))
    · intro t ht
      rcases mem_union.mp ht with h | h
      · exact ⟨0, by simpa⟩
      · obtain ⟨i, hi⟩ := a.cover _ h
        exact ⟨i.succ, by simpa⟩
    · intro i j lt
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ lt)
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using uv.mono (Subset.refl _) (a.sub j)
        | succ i => simpa using a.ord i j (Fin.succ_lt_succ_iff.mp lt)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using first
      | succ i => simpa using ha i

/-- All the reads of a simple collect, with times and source positions. -/
theorem Plays.collect {q : Fin m → Q} {f : Fin m → R}
    (h : T.Plays (.scan m fun i => .once (q i)) s f) :
    ∃ t : Fin m → ℕ, (∀ i, t i ∈ s ∧ T.query (t i) = q i ∧ T.reply (t i) = f i) ∧
      (∀ j ∈ s, ∃ i, t i = j) := by
  obtain ⟨a, ha⟩ := h.scan
  choose t ht hq hr using fun i => plays_once.mp (ha i)
  refine ⟨t, fun i => ⟨a.sub i (by rw [ht]; simp), hq i, hr i⟩, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := a.cover _ hj
  rw [ht, mem_singleton] at hi
  exact ⟨i, hi.symm⟩

end Tape
end CommonTwoQueueImpl
