module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Pairing

/-!
# Processes and their individual transcripts

'Plan Q R A' is a deterministic program that issues queries of type Q,
receives replies of type R and ultimately returns an A. Branching need
not be finite. For example, the number of steps after a read can depend
on the entire value read. The inductive type enforces well-founded control
even with adversarial replies. Concrete programs below use only finite
data and executable functions to generate their next instructions.

A complete transcript on a tape specifies the *set* of times occupied by
a call. It says nothing about the steps of other processes interleaved
with them. Times increase strictly down each branch.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

/-- Process identifier and a private invocation number. -/
abbrev Job (n : ℕ) := Fin n × ℕ

namespace Job

variable {n : ℕ}

def tag (j : Job n) : ℕ := Nat.pair j.1.val j.2

theorem tag_injective : Function.Injective (tag (n := n)) := by
  rintro ⟨p, i⟩ ⟨q, k⟩ h
  obtain ⟨e, rfl⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (Fin.ext e) rfl

/-- Supply distinct names to subcalls using only process-private data. -/
def child (j : Job n) (k : ℕ) : Job n := (j.1, Nat.pair j.2 k)

theorem child_eq {i j : Job n} {k l : ℕ} (e : i.child k = j.child l) :
    i = j ∧ k = l := by
  obtain ⟨a, b⟩ := Prod.mk.inj e
  obtain ⟨c, d⟩ := Nat.pair_eq_pair.mp b
  exact ⟨Prod.ext a c, d⟩

end Job

inductive Plan (Q R A : Type) where
  | done (output : A)
  | ask (query : Q) (next : R → Plan Q R A)

variable {Q R A B X Y : Type} {n : ℕ}

namespace Plan

def bind : Plan Q R A → (A → Plan Q R B) → Plan Q R B
  | .done a, f => f a
  | .ask q k, f => .ask q fun r => bind (k r) f

def once (q : Q) : Plan Q R R := .ask q .done

/-- Inline a library procedure for every query. No communication occurs
between consecutive procedures except via their ordinary steps. -/
def compile (impl : Job n → Q → Plan X Y R) (j : Job n) :
    ℕ → Plan Q R A → Plan X Y A
  | _, .done a => .done a
  | i, .ask q k => (impl (j.child i) q).bind fun r => compile impl j (i + 1) (k r)

end Plan

structure Tape (Q R : Type) where
  query : ℕ → Q
  reply : ℕ → R

/-- Every step of the first call precedes every step of the second. -/
def Before (s t : Finset ℕ) : Prop := ∀ i ∈ s, ∀ j ∈ t, i < j

namespace Before

variable {s t u v : Finset ℕ} {a : ℕ}

theorem mono (h : Before s t) (l : u ⊆ s) (r : v ⊆ t) : Before u v :=
  fun i hi j hj => h i (l hi) j (r hj)

theorem disjoint (h : Before s t) : Disjoint s t :=
  disjoint_left.mpr fun i hi hj => lt_irrefl _ (h i hi i hj)

@[simp] theorem empty_left (t : Finset ℕ) : Before ∅ t := by simp [Before]
@[simp] theorem empty_right (s : Finset ℕ) : Before s ∅ := by simp [Before]

theorem union_left : Before (s ∪ t) u ↔ Before s u ∧ Before t u := by
  simp [Before, or_imp, forall_and]

theorem union_right : Before s (t ∪ u) ↔ Before s t ∧ Before s u := by
  simp [Before, or_imp, forall_and]

@[simp] theorem singleton_left : Before {a} t ↔ ∀ j ∈ t, a < j := by simp [Before]

end Before

namespace Tape

/-- All of a call's steps and replies in their actual order. -/
inductive Plays (T : Tape Q R) : Plan Q R A → Finset ℕ → A → Prop where
  | done {a : A} : Plays T (.done a) ∅ a
  | ask {i : ℕ} {s : Finset ℕ} {f : R → Plan Q R A} {a : A} :
      Before {i} s → Plays T (f (T.reply i)) s a →
      Plays T (.ask (T.query i) f) (insert i s) a

variable {T : Tape Q R} {s t : Finset ℕ} {a : A} {b : B}
  {p : Plan Q R A} {q : Q} {f : R → Plan Q R A}

theorem plays_done {x : A} : T.Plays (.done x) s a ↔ s = ∅ ∧ a = x := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .done

theorem plays_ask : T.Plays (.ask q f) s a ↔
    ∃ i u, s = insert i u ∧ Before {i} u ∧ T.query i = q ∧
      T.Plays (f (T.reply i)) u a := by
  constructor
  · intro h
    cases h with
    | ask hi h => exact ⟨_, _, rfl, hi, rfl, h⟩
  · rintro ⟨i, u, rfl, hi, rfl, h⟩
    exact .ask hi h

theorem plays_once {a : R} : T.Plays (.once q) s a ↔
    ∃ i, s = {i} ∧ T.query i = q ∧ T.reply i = a := by
  simp [Plan.once, plays_ask, plays_done, eq_comm]

theorem Plays.split {g : A → Plan Q R B} (h : T.Plays (p.bind g) s b) :
    ∃ u v x, s = u ∪ v ∧ Before u v ∧ T.Plays p u x ∧ T.Plays (g x) v b := by
  induction p generalizing s with
  | done a => exact ⟨∅, s, a, (empty_union _).symm, Before.empty_left _, .done, h⟩
  | ask q f ih =>
    rw [Plan.bind, plays_ask] at h
    obtain ⟨i, t, rfl, hi, rfl, h⟩ := h
    obtain ⟨u, v, x, rfl, hu, hp, hg⟩ := ih _ h
    obtain ⟨l, r⟩ := Before.union_right.mp hi
    refine ⟨insert i u, v, x, by simp, ?_, .ask l hp, hg⟩
    rw [← singleton_union, Before.union_left]
    exact ⟨r, hu⟩

end Tape
end CommonTwoQueueImpl
