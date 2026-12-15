module

public import CommonTwoQueueImpl.Counter.Copy

/-!
# Compiling projections and composition

Inputs may repeat or alias one another. The result goes in counter d.
All lower counters and both streams are preserved. Higher counters can
be arbitrary on entry and may be used for scratch.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

open List.Vector

variable {n m d : ℕ} {a : Fin n → ℕ} {s t : Store}

def read (s : Store) (a : Fin n → ℕ) := ofFn fun i => s.cell (a i)

theorem Keeps.read_eq (h : Keeps s t d) (lt : ∀ i, a i < d) : read t a = read s a := by
  unfold read
  congr 1
  funext i
  exact h.below _ (lt i)

def Computes (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (d : ℕ) (a : Fin n → ℕ), (∀ i, a i < d) →
    ∃ p, ∀ s, ∃ t, Run p s t ∧ Keeps s t d ∧ t.cell d = f (read s a)

theorem computes_zero : @Computes 0 (fun _ => 0) := by
  intro d a _
  exact ⟨clear d, fun s => ⟨_, run_clear s d, Keeps.set _ _ le_rfl, Store.get_set ..⟩⟩

theorem computes_get (i : Fin n) : Computes (fun v => v.get i) := by
  intro d a lt
  refine ⟨copy (a i) d, fun s => ⟨_, run_copy s (lt i), ?_, ?_⟩⟩
  · exact (Keeps.set _ _ le_rfl).trans (Keeps.set _ _ (by omega))
  · simp [read]

theorem computes_succ : @Computes 1 (fun v => v.head.succ) := by
  intro d a lt
  obtain ⟨p, hp⟩ := computes_get 0 d a lt
  refine ⟨.seq p (.add d), fun s => ?_⟩
  obtain ⟨t, h, k, e⟩ := hp s
  exact ⟨_, .seq h (.add t d), k.trans (Keeps.set _ _ le_rfl), by simp [Store.inc, e, get_zero]⟩

/-- Each next component may overwrite higher scratch, but not earlier
components or any of the original inputs. -/
theorem computes_many (g : Fin m → List.Vector ℕ n → ℕ) (hg : ∀ i, Computes (g i))
    (d : ℕ) (a : Fin n → ℕ) (lt : ∀ i, a i < d) :
    ∃ p, ∀ s, ∃ t, Run p s t ∧ Keeps s t d ∧
      ∀ i : Fin m, t.cell (d + i.val) = g i (read s a) := by
  induction m generalizing d with
  | zero => exact ⟨.skip, fun s => ⟨_, .skip s, .refl _ _, fun i => i.elim0⟩⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := hg 0 d a lt
    obtain ⟨q, hq⟩ := ih (fun i => g i.succ) (fun i => hg i.succ) (d + 1)
      (fun i => Nat.lt_succ_of_lt (lt i))
    refine ⟨.seq p q, fun s => ?_⟩
    obtain ⟨t, h, k, e⟩ := hp s
    obtain ⟨u, h', k', e'⟩ := hq t
    refine ⟨u, .seq h h', k.trans (k'.mono (by omega)), ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (k'.below d (by omega)).trans e
    | succ i =>
      rw [show d + i.succ.val = d + 1 + i.val by rw [Fin.val_succ]; omega, e' i, k.read_eq lt]

theorem computes_comp {f : List.Vector ℕ m → ℕ} (g : Fin m → List.Vector ℕ n → ℕ)
    (hf : Computes f) (hg : ∀ i, Computes (g i)) :
    Computes fun v => f (ofFn fun i => g i v) := by
  intro d a lt
  let b := fun i : Fin m => d + 1 + i.val
  obtain ⟨p, hp⟩ := computes_many g hg (d + 1) a fun i => Nat.lt_succ_of_lt (lt i)
  obtain ⟨q, hq⟩ := hf (d + 1 + m) b (fun i => by unfold b; omega)
  refine ⟨.seq p (.seq q (move (d + 1 + m) d)), fun s => ?_⟩
  obtain ⟨t, h, k, e⟩ := hp s
  obtain ⟨u, h', k', e'⟩ := hq t
  have r : read t b = ofFn fun i => g i (read s a) := congrArg ofFn (funext e)
  refine ⟨_, .seq h (.seq h' (run_move u (by omega))), ?_, ?_⟩
  · exact (k.mono (by omega)).trans ((k'.mono (by omega)).trans
      ((Keeps.set _ _ (by omega)).trans (Keeps.set _ _ le_rfl)))
  · rw [Store.get_set, e', r]

end CommonTwoQueueImpl.Counter
