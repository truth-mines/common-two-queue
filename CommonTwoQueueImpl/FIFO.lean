module

public import CommonTwoQueueImpl.Records
public import Mathlib.Data.List.Nodup

/-!
# Sequential specification and linearization

A queue state is a list of arbitrary finite binary strings. Only the
three transitions below are allowed. The sequential order must contain
each invocation once and cannot invert a return-before-invocation edge.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

variable {n : ℕ}

abbrev Work (n : ℕ) := Calls n Request Answer

inductive FIFO : List Bits → Request → Answer → List Bits → Prop where
  | enqueue (q : List Bits) (x : Bits) : FIFO q (.enqueue x) .ack (q ++ [x])
  | item (x : Bits) (q : List Bits) : FIFO (x :: q) .dequeue (.item x) q
  | empty : FIFO [] .dequeue .empty []

inductive Legal (w : Work n) : List (Job n) → List Bits → List Bits → Prop where
  | nil (q) : Legal w [] q q
  | cons {j js q u v} : FIFO q (w.input j) (w.output j) u → Legal w js u v →
      Legal w (j :: js) q v

def Linear (w : Work n) (earlier : Job n → Job n → Prop) : Prop :=
  ∃ js : List (Job n), js.Nodup ∧ (∀ j, j ∈ js ↔ j ∈ w.jobs) ∧
    js.Pairwise (fun i j => ¬earlier j i) ∧ ∃ q, Legal w js [] q

variable {w : Work n} {q u v : List Bits} {s t : List (Job n)}

theorem Legal.append (h : Legal w s q u) (g : Legal w t u v) : Legal w (s ++ t) q v := by
  induction h with
  | nil => exact g
  | cons a _ ih => exact .cons a (ih g)

theorem Legal.empty_list (h : ∀ j ∈ s, w.input j = .dequeue ∧ w.output j = .empty) :
    Legal w s [] [] := by
  induction s with
  | nil => exact .nil _
  | cons j s ih =>
    obtain ⟨i, o⟩ := h j List.mem_cons_self
    exact .cons (by rw [i, o]; exact FIFO.empty) (ih (fun k hk => h k (List.mem_cons_of_mem j hk)))

theorem Linear.mono {a b : Job n → Job n → Prop} (h : Linear w a)
    (le : ∀ i ∈ w.jobs, ∀ j ∈ w.jobs, b i j → a i j) : Linear w b := by
  obtain ⟨js, nd, mem, ord, run⟩ := h
  refine ⟨js, nd, mem, ?_, run⟩
  exact ord.imp_of_mem fun {i j} hi hj not_a bji =>
    not_a (le j ((mem j).mp hj) i ((mem i).mp hi) bji)

/-- The contents after h enqueues and l nonempty removals. -/
def segment (x : ℕ → Bits) (l h : ℕ) : List Bits :=
  (List.range' l (h - l)).map x

@[simp] theorem segment_self (x : ℕ → Bits) (l : ℕ) : segment x l l = [] := by simp [segment]

theorem segment_enqueue (x : ℕ → Bits) {l h : ℕ} (le : l ≤ h) :
    segment x l (h + 1) = segment x l h ++ [x h] := by
  simp [segment, show h + 1 - l = h - l + 1 by omega, List.range'_concat, Nat.add_sub_of_le le]

theorem segment_item (x : ℕ → Bits) {l h : ℕ} (lt : l < h) :
    segment x l h = x l :: segment x (l + 1) h := by
  unfold segment
  rw [show h - l = h - (l + 1) + 1 by omega, List.range'_succ]
  rfl

end CommonTwoQueueImpl.Queue
