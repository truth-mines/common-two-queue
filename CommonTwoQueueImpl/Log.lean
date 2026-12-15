module

public import CommonTwoQueueImpl.Registers
public import CommonTwoQueueImpl.Scan
public import CommonTwoQueueImpl.Descent
public import Mathlib.Data.Fintype.Basic

/-!
# An executable unordered log from registers and test-and-set

Each operation contributes one named record and returns a finite set of
records. The desired specification is the set of all *earlier* contributions
in some total order extending real time.

We use two descending loops, in the spirit of Algorithm 3 of Afek, Gafni
and Morrison (PODC 2006). News is cumulative per process. A raw snapshot
of news is published at the level given by its size. At each lower level
a one-shot contest orders the visitors and communicates snapshots of
that size that have already become visible. The outer loop can stop when
a level has been seen and does not already contain the caller.

All writes are of finite sets of ordinary data. When M is the queue's
record type, the only contents are finite strings, numbers, process
names and finite collections of those. No register holds a continuation.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log

open Finset RAM

abbrev Entry (n : ℕ) (M : Type) := Job n × M
abbrev View (n : ℕ) (M : Type) := Finset (Entry n M)
abbrev Report (n : ℕ) (M : Type) := Entry n M × View n M
abbrev Sheet (n : ℕ) (M : Type) := Finset (Report n M)

inductive Address (n : ℕ) where
  | news (i : Fin n)
  | level (k : ℕ)
  | mark (k l : ℕ) (i : Fin n)
  deriving DecidableEq

abbrev Bit := ℕ × ℕ

structure Cell (n : ℕ) (M : Type) where
  now : View n M
  help : View n M
  reports : Sheet n M
  deriving DecidableEq

instance {n : ℕ} {M : Type} : Inhabited (Cell n M) := ⟨⟨∅, ∅, ∅⟩⟩

abbrev Command (n : ℕ) (M : Type) := Op (Address n) Bit (Cell n M)
abbrev Reply (n : ℕ) (M : Type) := Cell n M × Bool
abbrev Code (n : ℕ) (M A : Type) := Plan (Command n M) (Reply n M) A
abbrev Strip (n : ℕ) (M : Type) := Tape (Command n M) (Reply n M)

variable {n : ℕ} {M : Type} [DecidableEq M]

/-- The extra write after collecting changes only the helping field. -/
def bulletin (u v : View n M) : Cell n M := ⟨u, v, ∅⟩
def installed (u : View n M) : Cell n M := ⟨u, ∅, ∅⟩
def mark (r : Report n M) : Cell n M := ⟨∅, ∅, {r}⟩

/-- There are n+1 adjacent pairs of collects. -/
abbrev Samples (n : ℕ) (M : Type) := Fin (n + 2) → Fin n → Reply n M

def gather : Code n M (Samples n M) :=
  .scan (n + 2) fun _ => .scan n fun i => .once (.read (.news i))

def stable (s : Samples n M) : Finset (Fin (n + 1)) :=
  univ.filter fun k => ∀ i, (s k.castSucc i).1.now = (s k.succ i).1.now

def helpers (s : Samples n M) : Finset (Fin n) :=
  univ.filter fun i => (s 0 i).1.now.card + 2 ≤ (s (Fin.last _) i).1.now.card

def choose (s : Samples n M) : View n M :=
  if h : (stable s).Nonempty then
    univ.biUnion fun i => (s ((stable s).min' h).castSucc i).1.now
  else if g : (helpers s).Nonempty then
    (s (Fin.last _) ((helpers s).min' g)).1.help
  else ∅

def postings (s : Fin n → Reply n M) : Sheet n M :=
  univ.biUnion fun i => (s i).1.reports

def finish (k l : ℕ) (u : Sheet n M) : Code n M (Option (Sheet n M)) :=
  if u.card = l + 1 then
    .ask (.test (k, l)) fun t => .done (if t.2 then none else some u)
  else .done none

/-- At stage l, win the right to return the l+1 visitors seen.
The scan need not be atomic. -/
def stage (k : ℕ) (r : Report n M) (l : ℕ) : Code n M (Option (Sheet n M)) :=
  .ask (.write (.mark k l r.1.1.1) (mark r)) fun _ =>
    (.scan n fun i => .once (.read (.mark k l i)) : Code n M _).bind fun s =>
    finish k l (postings s)

def contest (k : ℕ) (r : Report n M) : Code n M (Sheet n M) :=
  .down (stage k r) ∅ n

def lower (w : Sheet n M) : View n M := w.biUnion Prod.snd
def names (w : Sheet n M) : View n M := w.image Prod.fst

/-- Keep one's own observation even on replies violating the contest
specification. This makes the proof of single participation independent
of the contest's progress proof. Level zero is installed from the start. -/
def decideLevel (e : Entry n M) (k : ℕ) (seen : View n M) (w : Sheet n M) :
    Option (View n M) :=
  let all := insert (e, seen) w
  let base := lower all
  if (k = 0 ∨ base.Nonempty) ∧ e ∉ base then some ((base ∪ names all).erase e) else none

def visit (e : Entry n M) (k : ℕ) : Code n M (Option (View n M)) :=
  .ask (.read (.level k)) fun v =>
    (contest k (e, v.1.now)).bind fun w => .done (decideLevel e k v.1.now w)

/-- Append and return the unordered set of preceding contributions. -/
def append (j : Job n) (x : M) : Code n M (View n M) :=
  .ask (.read (.news j.1)) fun a =>
    let e := (j, x)
    let fresh := insert e a.1.now
    .ask (.write (.news j.1) (bulletin fresh a.1.help)) fun _ =>
    (gather : Code n M _).bind fun s =>
    let raw := choose s
    .ask (.write (.news j.1) (bulletin fresh raw)) fun _ =>
    .ask (.write (.level raw.card) (installed raw)) fun _ =>
    .down (visit e) ∅ raw.card

end CommonTwoQueueImpl.Log
