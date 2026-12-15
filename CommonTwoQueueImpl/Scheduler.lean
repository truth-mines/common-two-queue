module

public import CommonTwoQueueImpl.Records

/-!
# An unrestricted process scheduler

Only the device is shared. A process stores a local serial number,
and, while busy, the argument and the finite list of replies from its
own hardware operations. The next-action function has no access to the
clock, other processes' states, or any part of the history outside this
list. In particular no function or oracle is kept in local memory.

Each tick is a return or one primitive operation when the process is
busy. An explicit pause, an idle tick and an attempt to invoke on a busy
process have no effect.
No fairness condition is imposed on the scheduler.
-/

@[expose] public section

namespace CommonTwoQueueImpl

variable {Q R M : Type} {n : ℕ}

namespace Plan

/-- Replay the finite local transcript. -/
def follow (p : Plan Q R Answer) : List R → Plan Q R Answer
  | [] => p
  | r :: rs =>
    match p with
    | .done y => .done y
    | .ask _ f => follow (f r) rs

def front : Plan Q R Answer → Answer ⊕ Q
  | .done y => .inl y
  | .ask q _ => .inr q

theorem follow_append (p : Plan Q R Answer) (rs vs : List R) :
    p.follow (rs ++ vs) = (p.follow rs).follow vs := by
  induction rs generalizing p with
  | nil => simp [follow]
  | cons r rs ih =>
    cases p with
    | done y => cases vs <;> rfl
    | ask q f => exact ih (f r)

end Plan

abbrev Protocol (n : ℕ) (Q R : Type) := Job n → Request → Plan Q R Answer
abbrev Driver (n : ℕ) (Q R : Type) := Job n → Request → List R → Answer ⊕ Q

def driver (p : Protocol n Q R) : Driver n Q R :=
  fun j x rs => ((p j x).follow rs).front

inductive Event (n : ℕ) (Q R : Type) where
  | idle
  | start (j : Job n) (x : Request)
  | use (j : Job n) (q : Q) (r : R)
  | finish (j : Job n) (y : Answer)

inductive Command (n : ℕ) where
  | pause
  | invoke (i : Fin n) (x : Request)
  | tick (i : Fin n)
  deriving DecidableEq

abbrev Schedule (n : ℕ) := ℕ → Command n

structure Thread (R : Type) where
  count : ℕ
  busy : Option (Request × List R)

def Thread.phase (l : Thread R) := 2 * l.count + if l.busy.isSome then 1 else 0

structure System (n : ℕ) (R M : Type) where
  memory : M
  thread : Fin n → Thread R

namespace System

def initial (D : Device Q R M) : System n R M := ⟨D.init, fun _ => ⟨0, none⟩⟩

def issue (D : Device Q R M) (d : Driver n Q R) (s : System n R M) :
    Command n → Event n Q R
  | .pause => .idle
  | .invoke i x =>
    match (s.thread i).busy with
    | none => .start (i, (s.thread i).count) x
    | some _ => .idle
  | .tick i =>
    match (s.thread i).busy with
    | none => .idle
    | some (x, rs) =>
      let j := (i, (s.thread i).count)
      match d j x rs with
      | .inl y => .finish j y
      | .inr q => .use j q (D.action s.memory q).2

def respond (D : Device Q R M) (s : System n R M) : Event n Q R → System n R M
  | .idle => s
  | .start j x =>
    ⟨s.memory, Function.update s.thread j.1 ⟨j.2, some (x, [])⟩⟩
  | .use j q r =>
    let next := (s.thread j.1).busy.map fun (x, rs) => (x, rs ++ [r])
    ⟨(D.action s.memory q).1, Function.update s.thread j.1 ⟨j.2, next⟩⟩
  | .finish j _ =>
    ⟨s.memory, Function.update s.thread j.1 ⟨j.2 + 1, none⟩⟩

end System

/-- All schedules, including those that stop scheduling any subset of
processes forever, define an execution. -/
structure Execution (n : ℕ) (Q R M : Type) where
  device : Device Q R M
  next : Driver n Q R
  schedule : Schedule n

namespace Execution

variable (a : Execution n Q R M)

def config : ℕ → System n R M
  | 0 => System.initial a.device
  | t + 1 =>
    let s := config t
    s.respond a.device (s.issue a.device a.next (a.schedule t))

def event (t : ℕ) := (a.config t).issue a.device a.next (a.schedule t)

abbrev localAt (t : ℕ) (i : Fin n) := (a.config t).thread i
abbrev phase (t : ℕ) (i : Fin n) := (a.localAt t i).phase
abbrev memory (t : ℕ) := (a.config t).memory

theorem next_config (t : ℕ) :
    a.config (t + 1) = (a.config t).respond a.device (a.event t) := rfl

end Execution
end CommonTwoQueueImpl
