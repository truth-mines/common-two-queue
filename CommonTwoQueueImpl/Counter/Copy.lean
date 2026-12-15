module

public import CommonTwoQueueImpl.Counter.Language

/-!
# Copying counters with increment and conditional decrement
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

open Store

def clear (i : ℕ) : Cmd := .loop i .skip

def pour (i j : ℕ) : Cmd := .loop i (.add j)

def splitTo (i j k : ℕ) : Cmd := .loop i (.seq (.add j) (.add k))

def move (i j : ℕ) : Cmd := .seq (clear j) (pour i j)

/-- Copy to a higher register, using one more register for scratch. -/
def copy (i j : ℕ) : Cmd :=
  .seq (clear j) (.seq (clear (j + 1)) (.seq (splitTo i j (j + 1)) (pour (j + 1) i)))

variable {i j k : ℕ}

theorem run_clear (s : Store) (i : ℕ) : Run (clear i) s (s.set i 0) := by
  induction e : s.cell i generalizing s with
  | zero =>
    have h : s.set i 0 = s := by rw [← e]; simp [Store.set]
    rw [h]
    exact .stop e
  | succ a ih =>
    refine .more (by omega) (.skip _) ?_
    have h := ih (s.dec i) (by simp [dec, e])
    simpa [clear, dec, Store.set] using h

theorem run_pour (s : Store) (ne : i ≠ j) :
    Run (pour i j) s ((s.set i 0).set j (s.cell j + s.cell i)) := by
  induction e : s.cell i generalizing s with
  | zero =>
    have eq : (s.set i 0).set j (s.cell j + 0) = s := by
      ext l
      · by_cases a : l = i
        · subst l; simp [ne, e]
        · by_cases b : l = j <;> simp [a, b]
      · rfl
      · rfl
    rw [eq]
    exact .stop e
  | succ a ih =>
    refine .more (by omega) (.add _ _) ?_
    have h := ih ((s.dec i).inc j) (by simp [inc, dec, ne, e])
    unfold pour at h
    convert h using 1
    ext l
    · by_cases b : l = i
      · subst l; simp [ne]
      · by_cases c : l = j
        · subst l; simp [inc, dec, ne.symm]; omega
        · simp [inc, dec, b, c]
    · rfl
    · rfl

theorem run_splitTo (s : Store) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    Run (splitTo i j k) s
      (((s.set i 0).set j (s.cell j + s.cell i)).set k (s.cell k + s.cell i)) := by
  induction e : s.cell i generalizing s with
  | zero =>
    have eq : ((s.set i 0).set j (s.cell j + 0)).set k (s.cell k + 0) = s := by
      ext l
      · by_cases a : l = i
        · subst l; simp [ij, ik, e]
        · by_cases b : l = j
          · subst l; simp [jk]
          · by_cases c : l = k <;> simp [a, b, c]
      · rfl
      · rfl
    rw [eq]
    exact .stop e
  | succ a ih =>
    refine .more (by omega) (.seq (.add _ _) (.add _ _)) ?_
    have h := ih (((s.dec i).inc j).inc k) (by simp [inc, dec, ij, ik, e])
    unfold splitTo at h
    convert h using 1
    ext l
    · by_cases x : l = i
      · subst l; simp [ij, ik]
      · by_cases y : l = j
        · subst l; simp [inc, dec, jk, ij.symm]; omega
        · by_cases z : l = k
          · subst l; simp [inc, dec, ik.symm, jk.symm]; omega
          · simp [inc, dec, x, y, z]
    · rfl
    · rfl

theorem run_move (s : Store) (ne : i ≠ j) :
    Run (move i j) s ((s.set i 0).set j (s.cell i)) := by
  refine .seq (run_clear _ _) ?_
  have h := run_pour (s.set j 0) ne
  convert h using 1
  ext l
  · by_cases a : l = j
    · subst l; simp [ne]
    · by_cases b : l = i <;> simp [a, b, ne]
  · rfl
  · rfl

theorem run_copy (s : Store) (lt : i < j) :
    Run (copy i j) s ((s.set j (s.cell i)).set (j + 1) 0) := by
  have a : i ≠ j := lt.ne
  have b : i ≠ j + 1 := by omega
  have c : j ≠ j + 1 := by omega
  refine .seq (run_clear _ _) (.seq (run_clear _ _)
    (.seq (run_splitTo _ a b c) ?_))
  convert run_pour _ b.symm using 1
  ext l
  · by_cases x : l = i
    · subst l; simp [a, b]
    · by_cases y : l = j
      · subst l; simp [a, b, a.symm]
      · by_cases z : l = j + 1
        · subst l; simp [b.symm]
        · simp [x, y, z]
  · rfl
  · rfl

end CommonTwoQueueImpl.Counter
