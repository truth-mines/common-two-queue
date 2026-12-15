module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Wait-Free Linearizable Exact FIFO Queues in Common₂

This challenge file specifies a finite-process shared-memory model equipped only with atomic
read/write registers and atomic test-and-set bits (`Common₂`), ordinary linearizability,
individual wait-freedom, and primitive-recursive effectiveness of the local next-action rule.

- **Headline theorem** (`waitFreeExactFIFO`): for every finite `n ≥ 2`, there exists a
  deterministic driver `d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool)` satisfying
  `Effective.ActionRule d` and `Correct RAM.hardware d`.
- **Definition-fidelity checks**: `ram_hardware_read_write`, `ram_hardware_test_and_set`, and
  `fifo_sequential_example` certify register read/write semantics, test-and-set semantics, and
  exact sequential FIFO queue transitions and uniqueness.

## Scope and definition notes

- `Execution.Linearizable` formalizes ordinary Herlihy–Wing linearizability (each finite prefix
  `l` independently admits a legal FIFO linearization), not strong linearizability.
- `Execution.Covers` includes every invocation started strictly before `l` in the completion `w`
  (never dropping pending invocations); for this total FIFO specification, restricting the
  completion witness yields a linearizability predicate equivalent to Herlihy–Wing linearizability.
- Register and test-and-set addresses range over `ℕ`, register words are arbitrary finite
  bitstrings `Bits := List Bool` (initially `[]`), and no uniform step-complexity bound across
  histories is claimed. The driver witness `d` depends on the fixed finite `n ≥ 2`.
- A single-word finite-instruction-table `Controller` for the same driver is proved inside
  `CommonTwoQueueImpl/Main.lean`; optional transfer to `AtlasA.Shared.TCS3416` resides upstream.
-/

@[expose] public section

namespace CommonTwoQueue

/-- Finite binary strings used as queue payloads and register words. -/
abbrev Bits := List Bool
/-- Process identifier together with its process-local invocation counter. -/
abbrev Job (n : ℕ) := Fin n × ℕ

/-- Client queue requests (`enqueue` a bitstring or `dequeue`). -/
inductive Request where
  | enqueue (value : Bits)
  | dequeue

/-- Client queue responses (`ack`, `item`, or `empty`). -/
inductive Answer where
  | ack
  | item (value : Bits)
  | empty

/-- Deterministic sequential shared-memory device with initial state and atomic step function. -/
structure Device (Q R M : Type) where
  init : M
  action : M → Q → M × R

namespace RAM

/-- Atomic shared-memory operations: register read, register write, and test-and-set. -/
inductive Op (L K V : Type) where
  | read (address : L)
  | write (address : L) (word : V)
  | test (index : K)

/-- Shared memory bank of read/write registers and test-and-set bits. -/
structure Memory (L K V : Type) where
  reg : L → V
  bit : K → Bool

/-- Atomic read/write registers (initially `default`, i.e. `[]` for `Bits`) and test-and-set bits
(initially `false`). -/
def hardware {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V] :
    Device (Op L K V) (V × Bool) (Memory L K V) where
  init := ⟨fun _ => default, fun _ => false⟩
  action m
    | .read r => (m, m.reg r, false)
    | .write r v => ({ m with reg := Function.update m.reg r v }, default, false)
    | .test k => ({ m with bit := Function.update m.bit k true }, default, m.bit k)

end RAM

/-- Deterministic next-action rule mapping `(job, request, replies-so-far)` to an answer or query. -/
abbrev Driver (n : ℕ) (Q R : Type) := Job n → Request → List R → Answer ⊕ Q

/-- Observable transition event at one scheduler step. -/
inductive Event (n : ℕ) (Q R : Type) where
  | idle
  | start (j : Job n) (x : Request)
  | use (j : Job n) (q : Q) (r : R)
  | finish (j : Job n) (y : Answer)

/-- Adversarial scheduler step: pause, invoke a request on a process, or step a process. -/
inductive Command (n : ℕ) where
  | pause
  | invoke (i : Fin n) (x : Request)
  | tick (i : Fin n)

/-- Infinite schedule with no fairness restriction. -/
abbrev Schedule (n : ℕ) := ℕ → Command n

/-- Process-local state: completed-call counter and active call transcript, if any. -/
structure Thread (R : Type) where
  count : ℕ
  busy : Option (Request × List R)

/-- Global system configuration: shared memory and per-process local states. -/
structure System (n : ℕ) (R M : Type) where
  memory : M
  thread : Fin n → Thread R

namespace System
variable {Q R M : Type} {n : ℕ}

/-- Initial configuration with device initial memory and all processes idle at counter `0`. -/
def initial (D : Device Q R M) : System n R M := ⟨D.init, fun _ => ⟨0, none⟩⟩

/-- Event produced by applying a scheduler command to the current configuration. -/
def issue (D : Device Q R M) (d : Driver n Q R) (s : System n R M) : Command n → Event n Q R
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

/-- Next configuration after applying an issued event. -/
def respond (D : Device Q R M) (s : System n R M) : Event n Q R → System n R M
  | .idle => s
  | .start j x => ⟨s.memory, Function.update s.thread j.1 ⟨j.2, some (x, [])⟩⟩
  | .use j q r =>
    let next := (s.thread j.1).busy.map fun (x, rs) => (x, rs ++ [r])
    ⟨(D.action s.memory q).1, Function.update s.thread j.1 ⟨j.2, next⟩⟩
  | .finish j _ => ⟨s.memory, Function.update s.thread j.1 ⟨j.2 + 1, none⟩⟩

end System

/-- Execution determined by a device, a driver, and an arbitrary schedule. -/
structure Execution (n : ℕ) (Q R M : Type) where
  device : Device Q R M
  next : Driver n Q R
  schedule : Schedule n

/-- Finite workload of queue invocations together with their inputs and outputs. -/
structure Work (n : ℕ) where
  jobs : Finset (Job n)
  input : Job n → Request
  output : Job n → Answer

/-- Exact sequential FIFO queue transition relation on lists of bitstrings. -/
inductive FIFO : List Bits → Request → Answer → List Bits → Prop where
  | enqueue (q : List Bits) (x : Bits) : FIFO q (.enqueue x) .ack (q ++ [x])
  | item (x : Bits) (q : List Bits) : FIFO (x :: q) .dequeue (.item x) q
  | empty : FIFO [] .dequeue .empty []

/-- Sequential validity of an ordered list of queue invocations under `FIFO`. -/
inductive Legal {n : ℕ} (w : Work n) : List (Job n) → List Bits → List Bits → Prop where
  | nil (q) : Legal w [] q q
  | cons {j js q u v} : FIFO q (w.input j) (w.output j) u → Legal w js u v → Legal w (j :: js) q v

/-- Existence of a sequential FIFO ordering of `w.jobs` respecting the partial order `earlier`. -/
def Linear {n : ℕ} (w : Work n) (earlier : Job n → Job n → Prop) : Prop :=
  ∃ js : List (Job n), js.Nodup ∧ (∀ j, j ∈ js ↔ j ∈ w.jobs) ∧
    js.Pairwise (fun i j => ¬earlier j i) ∧ ∃ q, Legal w js [] q

namespace Execution
variable {Q R M : Type} {n : ℕ}

/-- System configuration immediately before step `t`. -/
def config (a : Execution n Q R M) : ℕ → System n R M
  | 0 => System.initial a.device
  | t + 1 => let s := config a t; s.respond a.device (s.issue a.device a.next (a.schedule t))

/-- Event occurring at step `t`. -/
def event (a : Execution n Q R M) (t : ℕ) : Event n Q R :=
  (a.config t).issue a.device a.next (a.schedule t)

/-- Invocation `j` started strictly before step `l`. -/
def Invoked (a : Execution n Q R M) (l : ℕ) (j : Job n) : Prop :=
  ∃ t < l, ∃ x, a.event t = .start j x

/-- Real-time and program-order precedence between invocations in the prefix `[0, l)`. -/
def Earlier (a : Execution n Q R M) (l : ℕ) (i j : Job n) : Prop :=
  (i.1 = j.1 ∧ i.2 < j.2) ∨ ∃ t < l, ∃ u < l, t < u ∧
    (∃ y, a.event t = .finish i y) ∧ (∃ x, a.event u = .start j x)

/-- Workload `w` completes every invocation in `[0, l)` and agrees with all observed events. -/
structure Covers (a : Execution n Q R M) (l : ℕ) (w : Work n) : Prop where
  jobs : ∀ j, j ∈ w.jobs ↔ a.Invoked l j
  arguments : ∀ t < l, ∀ j x, a.event t = .start j x → w.input j = x
  responses : ∀ t < l, ∀ j y, a.event t = .finish j y → j ∈ w.jobs ∧ w.output j = y

/-- Ordinary linearizability of the execution prefix `[0, l)` with respect to `FIFO`. -/
def Linearizable (a : Execution n Q R M) (l : ℕ) : Prop :=
  ∃ w, a.Covers l w ∧ Linear w (a.Earlier l)

/-- Process `i` receives infinitely many ticks under `s`. -/
def Continues (s : Schedule n) (i : Fin n) : Prop :=
  ∀ m : ℕ, ∃ t ≥ m, s t = .tick i

/-- Individual wait-freedom: every started invocation whose owner continues taking ticks returns. -/
def WaitFree (a : Execution n Q R M) : Prop :=
  ∀ t j x, a.event t = .start j x → Continues a.schedule j.1 →
    ∃ k > t, ∃ y, a.event k = .finish j y

end Execution

/-- Correctness of driver `d` on device `D`: linearizable at every prefix and wait-free. -/
def Correct {Q R M : Type} {n : ℕ} (D : Device Q R M) (d : Driver n Q R) : Prop :=
  ∀ s : Schedule n, let a : Execution n Q R M := ⟨D, d, s⟩
    (∀ l, a.Linearizable l) ∧ a.WaitFree

namespace Effective

/-- Canonical bijection encoding `Request` into Mathlib's `Option Bits`. -/
def request : Request ≃ Option Bits where
  toFun | .enqueue x => some x | .dequeue => none
  invFun | some x => .enqueue x | none => .dequeue
  left_inv | .enqueue _ => rfl | .dequeue => rfl
  right_inv | some _ => rfl | none => rfl

/-- Canonical bijection encoding `Answer` into Mathlib's `Unit ⊕ Option Bits`. -/
def answer : Answer ≃ Unit ⊕ Option Bits where
  toFun | .ack => .inl () | .item x => .inr (some x) | .empty => .inr none
  invFun | .inl _ => .ack | .inr (some x) => .item x | .inr none => .empty
  left_inv | .ack => rfl | .item _ => rfl | .empty => rfl
  right_inv | .inl () => rfl | .inr (some _) => rfl | .inr none => rfl

/-- Canonical bijection encoding `RAM.Op` into Mathlib's nested sum/product type. -/
def op {L K V : Type} : RAM.Op L K V ≃ L ⊕ (L × V) ⊕ K where
  toFun | .read l => .inl l | .write l v => .inr (.inl (l, v)) | .test k => .inr (.inr k)
  invFun | .inl l => .read l | .inr (.inl v) => .write v.1 v.2 | .inr (.inr k) => .test k
  left_inv | .read _ => rfl | .write _ _ => rfl | .test _ => rfl
  right_inv | .inl _ => rfl | .inr (.inl (_, _)) => rfl | .inr (.inr _) => rfl

/-- Primitive recursiveness of a `Common₂` driver over Mathlib's standard `Primcodable` instances. -/
def ActionRule {n : ℕ} (d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool)) : Prop :=
  Primrec fun u : Job n × Option Bits × List (Bits × Bool) =>
    (d u.1 (request.symm u.2.1) u.2.2).map answer op

end Effective

/-! ### Definition-Fidelity Sanity-Check Theorems -/

/-- Writing `v` to register `r` then reading `r` returns `v` without mutating state, leaving
distinct registers `r' ≠ r` and all test-and-set bits unchanged. -/
theorem ram_hardware_read_write {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V]
    (m : RAM.Memory L K V) (r r' : L) (k : K) (v : V) (hne : r' ≠ r) :
    let m₁ := (RAM.hardware.action m (.write r v)).1
    let res := RAM.hardware.action m₁ (.read r)
    res.1 = m₁ ∧ res.2.1 = v ∧ m₁.reg r' = m.reg r' ∧ m₁.bit k = m.bit k := by sorry

/-- On `RAM.hardware.init`, the first `test k` returns `false` and sets bit `k` to `true`, a
second `test k` returns `true`, and distinct bits `k' ≠ k` and registers remain initial. -/
theorem ram_hardware_test_and_set {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V]
    (k k' : K) (r : L) (hne : k' ≠ k) :
    let init : RAM.Memory L K V := RAM.hardware.init
    let step₁ := RAM.hardware.action init (.test k)
    let step₂ := RAM.hardware.action step₁.1 (.test k)
    step₁.2.2 = false ∧ step₁.1.bit k = true ∧ step₂.2.2 = true ∧ step₂.1.bit k = true ∧
    step₁.1.bit k' = false ∧ step₁.1.reg r = default := by sorry

/-- Sequential transitions `enqueue x ↦ ack`, `enqueue y ↦ ack`, `dequeue ↦ item x`,
`dequeue ↦ item y`, `dequeue ↦ empty` are legal under `FIFO`, with unique dequeue outcomes. -/
theorem fifo_sequential_example (x y : Bits) :
    FIFO [] (.enqueue x) .ack [x] ∧ FIFO [x] (.enqueue y) .ack [x, y] ∧
    FIFO [x, y] .dequeue (.item x) [y] ∧ FIFO [y] .dequeue (.item y) [] ∧
    FIFO [] .dequeue .empty [] ∧
    (∀ a q, FIFO [x, y] .dequeue a q → a = .item x ∧ q = [y]) ∧
    (∀ a q, FIFO [] .dequeue a q → a = .empty ∧ q = []) := by sorry

/-! ### Headline Theorem -/

/-- For every finite `n ≥ 2`, there exists a deterministic wait-free linearizable exact FIFO queue
driver in `Common₂` with a primitive recursive next-action rule. -/
theorem waitFreeExactFIFO (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool),
      Effective.ActionRule d ∧ Correct RAM.hardware d := by sorry

end CommonTwoQueue
