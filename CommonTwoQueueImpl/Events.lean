module

public import CommonTwoQueueImpl.Scheduler

/-!
# Consequences of the operational semantics

Every accepted invocation starts with an empty private transcript.
A hardware operation adds exactly its reply and cannot affect any
other process's private state. A return advances only its owner's serial.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Execution

variable {Q R M : Type} {n : ℕ} {a : Execution n Q R M}
  {t : ℕ} {j : Job n} {x : Request} {y : Answer} {q : Q} {r : R}

inductive Issued (a : Execution n Q R M) (t : ℕ) : Event n Q R → Prop where
  | idle : Issued a t .idle
  | start (j : Job n) (x : Request) :
      a.localAt t j.1 = ⟨j.2, none⟩ → Issued a t (.start j x)
  | use (j : Job n) (x : Request) (rs : List R) (q : Q) (r : R) :
      a.localAt t j.1 = ⟨j.2, some (x, rs)⟩ → a.next j x rs = .inr q →
      (a.device.action (a.memory t) q).2 = r → Issued a t (.use j q r)
  | finish (j : Job n) (x : Request) (rs : List R) (y : Answer) :
      a.localAt t j.1 = ⟨j.2, some (x, rs)⟩ → a.next j x rs = .inl y →
      Issued a t (.finish j y)

theorem issued (a : Execution n Q R M) (t : ℕ) : Issued a t (a.event t) := by
  unfold event
  cases e : a.schedule t with
  | pause => exact .idle
  | invoke i x =>
    simp only [System.issue]
    split
    · next h => exact .start _ _ (by dsimp only [localAt]; rw [← h])
    · exact .idle
  | tick i =>
    simp only [System.issue]
    split
    · exact .idle
    · next x rs h =>
      split
      · next y e => exact .finish _ x rs y (by dsimp only [localAt]; rw [← h]) e
      · next q e => exact .use _ x rs q _ (by dsimp only [localAt]; rw [← h]) e rfl

theorem started (h : a.event t = .start j x) :
    a.localAt t j.1 = ⟨j.2, none⟩ ∧ a.localAt (t + 1) j.1 = ⟨j.2, some (x, [])⟩ := by
  have act := a.issued t
  rw [h] at act
  cases act with
  | start _ _ pre => exact ⟨pre, by simp [localAt, next_config, h, System.respond]⟩

theorem finished (h : a.event t = .finish j y) :
    (∃ x rs, a.localAt t j.1 = ⟨j.2, some (x, rs)⟩ ∧ a.next j x rs = .inl y) ∧
    a.localAt (t + 1) j.1 = ⟨j.2 + 1, none⟩ := by
  have act := a.issued t
  rw [h] at act
  cases act with
  | finish _ x rs _ pre d =>
    exact ⟨⟨x, rs, pre, d⟩, by simp [localAt, next_config, h, System.respond]⟩

theorem used (h : a.event t = .use j q r) :
    (∃ x rs, a.localAt t j.1 = ⟨j.2, some (x, rs)⟩ ∧ a.next j x rs = .inr q ∧
      a.localAt (t + 1) j.1 = ⟨j.2, some (x, rs ++ [r])⟩) ∧
    a.device.action (a.memory t) q = (a.memory (t + 1), r) := by
  have act := a.issued t
  rw [h] at act
  cases act with
  | use _ x rs _ _ pre d b =>
    refine ⟨⟨x, rs, pre, d, ?_⟩, Prod.ext ?_ b⟩
    · unfold localAt at pre ⊢
      simp [next_config, h, System.respond, pre]
    · simp [memory, next_config, h, System.respond]

theorem unchanged (i : Fin n) (no : (match a.event t with
    | .idle => True
    | .start j _ | .use j _ _ | .finish j _ => i ≠ j.1)) :
    a.localAt (t + 1) i = a.localAt t i := by
  unfold localAt
  rw [next_config]
  cases e : a.event t <;> rw [e] at no
  · rfl
  all_goals exact Function.update_of_ne no _ _

theorem no_access (h : ∀ j q r, a.event t ≠ .use j q r) :
    a.memory (t + 1) = a.memory t := by
  unfold memory
  rw [next_config]
  cases e : a.event t with
  | use j q r => exact False.elim (h j q r e)
  | _ => rfl

end CommonTwoQueueImpl.Execution
