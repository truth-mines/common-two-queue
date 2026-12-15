module

public import CommonTwoQueueImpl.Counter.Composition

/-!
# Compiling primitive recursion

The four registers starting at d contain the accumulator, the current
index, the number of iterations remaining, and the next accumulator.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

open List.Vector

variable {n : ℕ}

theorem read_cons (s : Store) (i : ℕ) (a : Fin n → ℕ) :
    read s (Fin.cons i a) = s.cell i ::ᵥ read s a := by
  apply List.Vector.ext
  intro j
  cases j using Fin.cases with
  | zero => rw [get_cons_zero]; simp [read]
  | succ j => rw [get_cons_succ]; simp [read]

def step (d : ℕ) (q : Cmd) : Cmd :=
  .seq q (.seq (move (d + 3) d) (.add (d + 1)))

variable {d : ℕ} {a : Fin n → ℕ} {q : Cmd} {g : List.Vector ℕ (n + 2) → ℕ}

/-- The step procedure was compiled on the index, accumulator and the
original data registers. -/
def Body (q : Cmd) (g : List.Vector ℕ (n + 2) → ℕ) (d : ℕ) (a : Fin n → ℕ) : Prop :=
  ∀ s, ∃ t, Run q s t ∧ Keeps s t (d + 3) ∧
    t.cell (d + 3) = g (s.cell (d + 1) ::ᵥ s.cell d ::ᵥ read s a)

theorem run_step (lt : ∀ i, a i < d) (hq : Body q g d a) (s : Store) :
    ∃ t, Run (step d q) (s.dec (d + 2)) t ∧ Keeps s t d ∧
      t.cell d = g (s.cell (d + 1) ::ᵥ s.cell d ::ᵥ read s a) ∧
      t.cell (d + 1) = s.cell (d + 1) + 1 ∧ t.cell (d + 2) = s.cell (d + 2) - 1 := by
  have k : Keeps s (s.dec (d + 2)) d := Keeps.set _ _ (by omega)
  obtain ⟨u, h, k', e⟩ := hq (s.dec (d + 2))
  rw [k.read_eq lt] at e
  have j := k'.below (d + 1) (by omega)
  have l := k'.below (d + 2) (by omega)
  refine ⟨_, .seq h (.seq (run_move u (by omega)) (.add _ _)), ?_, ?_⟩
  · exact k.trans ((k'.mono (by omega)).trans ((Keeps.set _ _ (by omega)).trans
      ((Keeps.set _ _ le_rfl).trans (Keeps.set _ _ (by omega)))))
  · simp [Store.inc, Store.dec, e, j, l]

theorem run_loop (lt : ∀ i, a i < d) (hq : Body q g d a)
    (v : List.Vector ℕ n) (f : ℕ → ℕ) (hf : ∀ y, f (y + 1) = g (y ::ᵥ f y ::ᵥ v))
    (k y : ℕ) (s : Store) (data : read s a = v) (acc : s.cell d = f y)
    (index : s.cell (d + 1) = y) (left : s.cell (d + 2) = k) :
    ∃ t, Run (.loop (d + 2) (step d q)) s t ∧ Keeps s t d ∧ t.cell d = f (y + k) := by
  induction k generalizing y s with
  | zero => exact ⟨s, .stop left, .refl _ _, acc⟩
  | succ k ih =>
    obtain ⟨u, h, keep, e, j, l⟩ := run_step lt hq s
    rw [acc, index, data, ← hf] at e
    obtain ⟨t, h', keep', out⟩ := ih (y + 1) u ((keep.read_eq lt).trans data) e
      (by omega) (by omega)
    exact ⟨t, .more (by omega) h h', keep.trans keep', by rw [out]; congr 1; omega⟩

theorem computes_prec {f : List.Vector ℕ n → ℕ} (hf : Computes f) (hg : Computes g) :
    Computes fun v : List.Vector ℕ (n + 1) =>
      v.head.rec (f v.tail) fun y w => g (y ::ᵥ w ::ᵥ v.tail) := by
  intro d a lt
  let b := fun i : Fin n => a i.succ
  have lb : ∀ i, b i < d := fun i => lt i.succ
  obtain ⟨p, hp⟩ := hf d b lb
  obtain ⟨q, hq⟩ := hg (d + 3) (Fin.cons (d + 1) (Fin.cons d b)) (by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using (lb i).trans (show d < d + 3 by omega))
  have body : Body q g d b := by simpa [Body, read_cons] using hq
  refine ⟨.seq p (.seq (clear (d + 1)) (.seq (copy (a 0) (d + 2))
    (.loop (d + 2) (step d q)))), fun s => ?_⟩
  obtain ⟨u, h, k, e⟩ := hp s
  have c := run_clear u (d + 1)
  have cp := run_copy (u.set (d + 1) 0) (show a 0 < d + 2 by have := lt 0; omega)
  let t := (((u.set (d + 1) 0).set (d + 2) ((u.set (d + 1) 0).cell (a 0))).set (d + 2 + 1) 0)
  have keep : Keeps u t (d + 1) :=
    (Keeps.set _ _ le_rfl).trans ((Keeps.set _ _ (by omega)).trans (Keeps.set _ _ (by omega)))
  have ks := k.trans (keep.mono (by omega))
  let v := read s b
  let w := fun r : ℕ => r.rec (motive := fun _ => ℕ) (f v) fun y x => g (y ::ᵥ x ::ᵥ v)
  obtain ⟨z, r, k', fin⟩ := run_loop lb body v w (fun _ => rfl) (s.cell (a 0)) 0 t
    (ks.read_eq lb) ((keep.below d (by omega)).trans e) (by simp [t])
    (by have ne : a 0 ≠ d + 1 := by have := lt 0; omega
        simp [t, ne, k.below _ (lt 0)])
  refine ⟨z, .seq h (.seq c (.seq cp r)), ks.trans k', ?_⟩
  rw [fin, Nat.zero_add]
  simp only [read, head_ofFn, tail_ofFn]
  rfl

theorem computes {f : List.Vector ℕ n → ℕ} (h : Primrec f) : Computes f := by
  have deriv := Nat.Primrec'.of_prim h
  clear h
  induction deriv with
  | zero => exact computes_zero
  | succ => exact computes_succ
  | get i => exact computes_get i
  | comp g _ _ hf hg => exact computes_comp g hf hg
  | prec _ _ hf hg => exact computes_prec hf hg

end CommonTwoQueueImpl.Counter
