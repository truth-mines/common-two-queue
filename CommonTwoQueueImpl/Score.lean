module

public import CommonTwoQueueImpl.Parking

/-!
# Counting pending removals

A certificate for a prefix of size k observed after c enrollments credits
every enrollment with index at least c with access to at least k items.
At any instant q i is the best such certified bound for index i. The score
counts removals in a chronological replay with these bounds, including the
enrolled attempts that have not yet posted.

A post discloses its exact upper bound. Its lower bound is the score for
the preceding enrollments as computed *at enrollment*. Later certificates
can only raise that score. The two inequalities in 'bounds' quantify what
this implies about the observable set of allocated removal numbers.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Parking

open Finset

def score (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => let g := score q i; if g < q i then g + 1 else g

theorem score_mono {q r : ℕ → ℕ} (h : ∀ i, q i ≤ r i) (c : ℕ) :
    score q c ≤ score r c := by
  induction c with
  | zero => exact le_rfl
  | succ c ih =>
    have := h c
    rw [score, score]
    split_ifs <;> omega

theorem score_step (q : ℕ → ℕ) (c : ℕ) : score q c ≤ score q (c + 1) := by
  rw [score]
  split <;> omega

theorem score_le {q : ℕ → ℕ} (h : Monotone q) (c : ℕ) : score q c ≤ q c := by
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih =>
    have step : q c ≤ q (c + 1) := h (Nat.le_succ c)
    rw [score]
    split <;> omega

/-- Count of enrolled requests still private. -/
def missing (p : Table) : ℕ → ℕ
  | 0 => 0
  | i + 1 => match p i with
    | none => missing p i + 1
    | some _ => missing p i

theorem missing_congr {p t : Table} {c : ℕ} (e : ∀ i < c, p i = t i) :
    missing p c = missing t c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [missing, missing, ih (fun i hi => e i (by omega)), e c (by omega)]

theorem missing_post {p t : Table} {i c : ℕ} {b : Bid}
    (lt : i < c) (before : p i = none) (after : t i = some b)
    (same : ∀ j, j ≠ i → p j = t j) :
    missing p c = missing t c + 1 := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases e : c = i
    · subst c
      rw [missing, missing, before, after,
        missing_congr (p := t) (t := p) (c := i) (fun j hj => (same j (by omega)).symm)]
    · rw [missing, missing, same c e]
      have h := ih (by omega)
      cases t c <;> simp only [h]

def Accurate (q : ℕ → ℕ) (p : Table) (c : ℕ) : Prop :=
  ∀ i < c, ∀ b, p i = some b → b.lower ≤ score q i ∧ b.upper = q i

private theorem slot_le {s : Slots} {g l : ℕ} (sub : s ⊆ range g) (a : l ≤ g) :
    free s l ≤ g :=
  first a (fun h => (Nat.lt_irrefl g) (mem_range.mp (sub h)))

/-- Each new opportunity to increase the score either produces a slot
or can be charged to an unposted request. -/
theorem bounds {q : ℕ → ℕ} {p : Table} {c : ℕ} (v : Accurate q p c) :
    occupied p c ⊆ range (score q c) ∧
    score q c ≤ (occupied p c).card + missing p c := by
  induction c with
  | zero => simp [score, occupied, missing]
  | succ c ih =>
    obtain ⟨sub, le⟩ := ih (fun i hi => v i (by omega))
    have step := score_step q c
    have big := sub.trans (range_mono step)
    rw [occupied, missing]
    cases e : p c with
    | none =>
      refine ⟨big, ?_⟩
      simp only [score]
      split <;> omega
    | some b =>
      obtain ⟨low, high⟩ := v c (by omega) b e
      have fr := slot_le sub low
      constructor
      · intro x hx
        change x ∈ put (occupied p c) b at hx
        unfold put at hx
        split at hx
        · rcases mem_insert.mp hx with rfl | hx
          · rw [mem_range, score]
            split <;> omega
          · exact big hx
        · exact big hx
      · change score q (c+1) ≤ (put (occupied p c) b).card + missing p c
        rw [score]
        split
        · rw [put, ite_eq_left (by omega), card_insert_of_notMem (unused _ _)]
          omega
        · exact le.trans (Nat.add_le_add_right (card_le_card (delta_put _ _).subset) _)

theorem score_sandwich {q : ℕ → ℕ} {p : Table} {c : ℕ} (v : Accurate q p c) :
    (occupied p c).card ≤ score q c ∧
    score q c ≤ (occupied p c).card + missing p c := by
  obtain ⟨s, h⟩ := bounds v
  exact ⟨(card_le_card s).trans (card_range _).le, h⟩

theorem complete {q : ℕ → ℕ} {p : Table} {c : ℕ} (v : Accurate q p c)
    (all : missing p c = 0) : occupied p c = range (score q c) := by
  obtain ⟨s, h⟩ := bounds v
  apply eq_of_subset_of_card_le s
  simpa only [card_range, all, Nat.add_zero] using h

end CommonTwoQueueImpl.Parking
