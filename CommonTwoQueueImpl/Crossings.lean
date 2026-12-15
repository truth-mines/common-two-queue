module

public import CommonTwoQueueImpl.Views

/-!
# Crossing times

Both counts are monotone, possibly with jumps. A removal of number r
is placed at the step when the guard first exceeds r, after any new
enqueues at the same step. An empty response can be placed just before
the step supplied by the saturation witness.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

structure Counter (length : ℕ) where
  read : ℕ → ℕ
  zero : read 0 = 0
  mono : ∀ {s t}, s ≤ t → t ≤ length → read s ≤ read t

namespace Counter

variable {m t r s : ℕ} {c : Counter m}

structure Cross (c : Counter m) (r t : ℕ) : Prop where
  live : t < m
  lo : c.read t ≤ r
  hi : r < c.read (t + 1)

theorem reached (ht : t ≤ m) (hr : r < c.read t) : ∃ s, c.Cross r s := by
  induction t with
  | zero => simp [c.zero] at hr
  | succ t ih =>
    by_cases small : r < c.read t
    · exact ih (by omega) small
    · exact ⟨t, ht, le_of_not_gt small, hr⟩

theorem Cross.past (h : c.Cross r s) (ht : t ≤ m) : r < c.read t ↔ s < t :=
  ⟨fun lt => lt_of_not_ge fun le => lt.not_ge ((c.mono le h.live.le).trans h.lo),
    fun lt => h.hi.trans_le (c.mono lt ht)⟩

theorem Cross.future (h : c.Cross r s) (ht : t ≤ m) : c.read t ≤ r ↔ t ≤ s :=
  le_iff_le_iff_lt_iff_lt.mpr (h.past ht)

theorem Cross.unique (h : c.Cross r s) (k : c.Cross r t) : s = t :=
  ((k.future h.live.le).mp h.lo).antisymm ((h.future k.live.le).mp k.lo)

end Counter

namespace Run

variable {n : ℕ} {z : Run n}

def supply (z : Run n) : Counter z.length where
  read t := (z.state t).limit
  zero := by rw [init]; rfl
  mono := limit_mono

def demand (z : Run n) : Counter z.length where
  read t := (z.state t).guard
  zero := by rw [init]; rfl
  mono := guard_mono

theorem activates (e : Sender z) : ∃ t, z.supply.Cross (original e) t :=
  Counter.reached le_rfl (active e)

noncomputable def activation (e : Sender z) : ℕ := (activates e).choose

theorem activation_spec (e : Sender z) : z.supply.Cross (original e) (activation e) :=
  (activates e).choose_spec

theorem activation_during (e : Sender z) : z.During e.val (activation e) := by
  have h := activation_spec e
  exact ⟨_, put_mem e, _, cert_mem e, (h.future (put_lt e).le).mp (limit_le (put_lt e).le),
    Nat.le_of_lt_succ ((h.past (cert_lt e)).mp (cert_activates e))⟩

abbrev Winner (z : Run n) := {d : Receiver z // ∃ r, Award d r}

noncomputable def number (w : Winner z) : ℕ := w.property.choose

theorem awarded (w : Winner z) : Award w.val (number w) := w.property.choose_spec

theorem number_unique : Function.Injective (number (z := z)) := by
  intro i j h
  exact Subtype.ext ((awarded i).unique (h.symm ▸ awarded j))

theorem number_surj {r : ℕ} (hr : r < (z.state z.length).guard) :
    ∃ w : Winner z, number w = r := by
  obtain ⟨d, a⟩ := award_exists hr
  let w : Winner z := ⟨d, r, a⟩
  exact ⟨w, (awarded w).functional a⟩

theorem releases (w : Winner z) : ∃ t, z.demand.Cross (number w) t :=
  Counter.reached le_rfl (awarded w).lt

noncomputable def release (w : Winner z) : ℕ := (releases w).choose

theorem release_spec (w : Winner z) : z.demand.Cross (number w) (release w) :=
  (releases w).choose_spec

theorem release_during (w : Winner z) : z.During w.val.val (release w) := by
  have h := release_spec w
  obtain ⟨a, ha, g⟩ := awarded w
  obtain ⟨lo, hi, _⟩ := grant_step ha g
  exact ⟨_, attempt_first ha, _, attempt_last ha,
    (h.future ((pairing ha).lt.trans (attempt_lt ha)).le).mp lo,
    Nat.le_of_lt_succ ((h.past (attempt_lt ha)).mp hi)⟩

theorem represented (w : Winner z) : ∃ e : Sender z, original e = number w :=
  original_surj le_rfl (((awarded w).lt.trans_le (guard_le le_rfl)).trans_le (limit_le le_rfl))

noncomputable def rep (w : Winner z) : Sender z := (represented w).choose

theorem rep_spec (w : Winner z) : original (rep w) = number w := (represented w).choose_spec

theorem rep_inj : Function.Injective (rep (z := z)) :=
  fun i j h => number_unique ((rep_spec i).symm.trans ((congrArg original h).trans (rep_spec j)))

theorem available_by_release (w : Winner z) : activation (rep w) ≤ release w := by
  have h := release_spec w
  apply Nat.le_of_lt_succ
  rw [← (activation_spec (rep w)).past h.live, rep_spec]
  exact h.hi.trans_le (guard_le h.live)

end Run
end CommonTwoQueueImpl.Queue
