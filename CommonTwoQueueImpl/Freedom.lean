module

public import CommonTwoQueueImpl.Phases
public import Mathlib.Data.Nat.Find

/-!
# Individual wait-freedom

From any pending state consider the next tick of its owner. All
intervening steps preserve the private state of that call. A tick either
returns or moves to a strict continuation. Structural induction on the
remaining plan suffices, even if a future read can have arbitrarily
many different values.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

variable {Q R M : Type} {n : ℕ} {a : Execution n Q R M}
  {l t : ℕ} {j : Job n} {x : Request} {rs : List R} {p : Protocol n Q R}

def Continues (s : Schedule n) (i : Fin n) : Prop :=
  ∀ m : ℕ, ∃ t ≥ m, s t = .tick i

def WaitFree (a : Execution n Q R M) : Prop :=
  ∀ t j x, a.event t = .start j x → Continues a.schedule j.1 →
    ∃ k > t, ∃ y, a.event k = .finish j y

theorem paused (h : a.localAt t j.1 = ⟨j.2, some (x, rs)⟩) (no : a.schedule t ≠ .tick j.1) :
    a.localAt (t + 1) j.1 = ⟨j.2, some (x, rs)⟩ := by
  refine Eq.trans (unchanged j.1 ?_) h
  unfold event
  unfold localAt at h
  cases eq : a.schedule t with
  | pause => simp [System.issue]
  | invoke i arg =>
    by_cases same : j.1 = i
    · subst i
      simp [System.issue, h]
    · cases st : ((a.config t).thread i).busy <;> simp [System.issue, st, same]
  | tick i =>
    have ne : j.1 ≠ i := fun same => no (same.symm ▸ eq)
    cases st : ((a.config t).thread i).busy with
    | none => simp [System.issue, st]
    | some arg =>
      obtain ⟨y, us⟩ := arg
      cases op : a.next (i, ((a.config t).thread i).count) y us <;>
        simp [System.issue, st, op, ne]

theorem scheduled (h : a.localAt t j.1 = ⟨j.2, some (x, rs)⟩)
    (tick : a.schedule t = .tick j.1) :
    a.event t = match a.next j x rs with
      | .inl y => .finish j y
      | .inr q => .use j q (a.device.action (a.memory t) q).2 := by
  unfold localAt at h
  simp [event, tick, System.issue, h, memory]
  cases a.next j x rs <;> rfl

private theorem next_tick (h : a.localAt l j.1 = ⟨j.2, some (x, rs)⟩)
    (more : Continues a.schedule j.1) :
    ∃ t ≥ l, a.schedule t = .tick j.1 ∧ a.localAt t j.1 = ⟨j.2, some (x, rs)⟩ := by
  have hits := more l
  obtain ⟨le, tick⟩ := Nat.find_spec hits
  refine ⟨_, le, tick, ?_⟩
  suffices ∀ u, l ≤ u → u ≤ Nat.find hits → a.localAt u j.1 = ⟨j.2, some (x, rs)⟩ from
    this _ le le_rfl
  intro u ge
  induction u, ge using Nat.le_induction with
  | base => exact fun _ => h
  | succ u lu ih =>
    intro lt
    exact paused (ih (Nat.le_of_succ_le lt)) fun e => Nat.find_min hits lt ⟨lu, e⟩

theorem complete_pending (code : a.next = driver p)
    (h : a.localAt l j.1 = ⟨j.2, some (x, rs)⟩) (more : Continues a.schedule j.1) :
    ∃ t ≥ l, ∃ y, a.event t = .finish j y := by
  suffices ∀ q : Plan Q R Answer, ∀ {l : ℕ} {rs : List R},
      (p j x).follow rs = q → a.localAt l j.1 = ⟨j.2, some (x, rs)⟩ →
      ∃ t ≥ l, ∃ y, a.event t = .finish j y from this _ rfl h
  intro q
  induction q with
  | done y =>
    intro l rs plan busy
    obtain ⟨t, le, tick, stable⟩ := next_tick busy more
    have e := scheduled stable tick
    rw [code, driver, plan] at e
    exact ⟨t, le, y, e⟩
  | ask q f ih =>
    intro l rs plan busy
    obtain ⟨t, le, tick, stable⟩ := next_tick busy more
    let r := (a.device.action (a.memory t) q).2
    have e : a.event t = .use j q r := by
      have step := scheduled stable tick
      rw [code, driver, plan] at step
      exact step
    have next : a.localAt (t + 1) j.1 = ⟨j.2, some (x, rs ++ [r])⟩ := by
      unfold localAt at stable ⊢
      simp [next_config, e, System.respond, stable]
    have cont : (p j x).follow (rs ++ [r]) = f r := by
      rw [Plan.follow_append, plan, Plan.follow, Plan.follow]
    obtain ⟨u, lt, y, done⟩ := ih r cont next
    exact ⟨u, le.trans (Nat.le_of_succ_le lt), y, done⟩

theorem wait_free (code : a.next = driver p) : a.WaitFree := by
  intro t j x start more
  exact complete_pending code (started start).2 more

end CommonTwoQueueImpl.Execution
