# Wait-Free Linearizable Exact FIFO Queues in Common₂

A standalone, machine-checked Lean 4 formalization establishing that for every finite number of processes `n ≥ 2`, there exists a deterministic, wait-free, linearizable, exact FIFO queue implementation over arbitrary finite binary payloads using only atomic read/write registers and atomic test-and-set bits (`Common₂`), with a primitive recursive local next-action rule.

This repository is packaged for independent verification via [`leanprover/comparator`](https://github.com/leanprover/comparator) and follows the [Palomar Registry](https://palomar-registry.org/) standalone specification layout. All operational definitions in [Challenge.lean](Challenge.lean) are defined locally over Mathlib primitives (with zero local project imports).

## Main Theorems

The four theorems compared by [comparator.json](comparator.json) are declared in [Challenge.lean](Challenge.lean) and proved without `sorry` in [CommonTwoQueue.lean](CommonTwoQueue.lean) (re-exported by [Solution.lean](Solution.lean)):

### Headline Result

```lean
theorem CommonTwoQueue.waitFreeExactFIFO (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool),
      Effective.ActionRule d ∧ Correct RAM.hardware d
```

For every finite `n ≥ 2`, there exists a deterministic driver `d` operating on `RAM.hardware` (atomic read/write registers indexed by `ℕ` storing finite bitstrings `Bits := List Bool`, initially `[]`, together with atomic test-and-set bits indexed by `ℕ`, initially `false`) such that:
1. `Effective.ActionRule d`: the local next-action function `(job, request, replies-so-far) ↦ answer ⊕ op` is primitive recursive (`Primrec`) over Mathlib's standard `Primcodable` encodings (`Job n × Option Bits × List (Bits × Bool)`).
2. `Correct RAM.hardware d`: under every infinite adversarial schedule `s : Schedule n` (with no fairness assumption), every finite execution prefix `[0, l)` is linearizable with respect to the exact sequential FIFO transition relation `FIFO` (`Execution.Linearizable`), and every started invocation whose owner receives infinitely many ticks eventually returns (`Execution.WaitFree`).

### Definition-Fidelity Checks

Three companion theorems in [Challenge.lean](Challenge.lean) certify the primitive semantics and sequential specification directly:

- `CommonTwoQueue.ram_hardware_read_write`: writing `v` to register `r` and immediately reading `r` returns `v` without mutating state, leaving every distinct register `r' ≠ r` and every test-and-set bit unchanged.
- `CommonTwoQueue.ram_hardware_test_and_set`: starting from `RAM.hardware.init`, the first `test k` returns `false` and sets bit `k` to `true`, a second `test k` returns `true` and keeps bit `k` equal to `true`, and all distinct bits `k' ≠ k` and all registers remain at their initial values.
- `CommonTwoQueue.fifo_sequential_example`: starting from the empty queue `[]`, the sequential transitions `enqueue x ↦ ack`, `enqueue y ↦ ack`, `dequeue ↦ item x`, `dequeue ↦ item y`, and `dequeue ↦ empty` are legal under `FIFO`, and dequeue outcomes from `[x, y]` and `[]` are uniquely determined (distinguishing exact FIFO order, repeated/arbitrary payloads, and exact empty responses).

## Operational Model Summary

All model definitions live in [Challenge.lean](Challenge.lean) (and identically in [CommonTwoQueue/ChallengeDefs.lean](CommonTwoQueue/ChallengeDefs.lean)) inside `namespace CommonTwoQueue`:

- **Payloads, requests, and responses**: `Bits := List Bool`, `Job n := Fin n × ℕ` (process identifier paired with process-local invocation count), `Request` (`enqueue (value : Bits)` or `dequeue`), and `Answer` (`ack`, `item (value : Bits)`, or `empty`).
- **Shared memory (`RAM.hardware`)**: `Device` over operations `RAM.Op ℕ ℕ Bits` (`read`, `write`, `test`) and memory state `RAM.Memory ℕ ℕ Bits` (`reg : ℕ → Bits` initialized to `[]`, `bit : ℕ → Bool` initialized to `false`). Each step atomically updates either one register or one test-and-set bit and returns a `Bits × Bool` reply.
- **Processes and scheduler**: a `Driver n Q R` maps `(j : Job n)`, the active `Request`, and the chronological `List R` of replies received during the current invocation to `Answer ⊕ Q`. A `Schedule n := ℕ → Command n` issues `pause`, `invoke i x` (ignored if process `i` is busy), or `tick i` (ignored if process `i` is idle) at each discrete step.
- **Linearizability and wait-freedom**: `FIFO` defines the exact sequential queue transitions (`enqueue`, `item`, `empty`). For a prefix `[0, l)`, `Execution.Covers` requires a finite workload `w : Work n` whose domain `w.jobs` is the exact set of invocations started strictly before `l`, matching every observed invocation argument and return value. `Execution.Linearizable` requires such a `w` together with a duplicate-free list `js` of `w.jobs` respecting `Execution.Earlier` (both process order and strict return-before-start real-time order) and satisfying `Legal w js [] q` for some final queue state `q`. `Execution.WaitFree` requires every started invocation whose owning process satisfies `Execution.Continues` (infinitely many `tick` commands) to finish at some later step `k > t`.
- **Effectiveness**: `Effective.ActionRule` states `Primrec` for the driver conjugated by the canonical bijections `Effective.request`, `Effective.answer`, and `Effective.op` into Mathlib's `Primcodable` sum/product/option/list types.

## Scope Boundaries and Literature Context

### Scope Boundaries

- **Ordinary vs. strong linearizability**: `Execution.Linearizable` formalizes ordinary Herlihy–Wing linearizability (each finite prefix `l` independently admits a legal FIFO linearization), not strong linearizability. Strong linearizability for wait-free queues in `Common₂` is impossible in general (Attiya, Castañeda, and Enea, [arXiv:2506.18401](https://arxiv.org/abs/2506.18401)).
- **Completion of pending invocations**: `Execution.Covers` includes every invocation started strictly before `l` in `w.jobs` and assigns each pending invocation a linearized response rather than dropping any pending call. Because `FIFO` is a total sequential specification and a pending call has neither a subsequent invocation on its own process nor an observed return event imposing an outgoing `Execution.Earlier` constraint, restricting the completion witness in this way yields a linearizability predicate (`Execution.Linearizable`) equivalent to ordinary Herlihy–Wing linearizability.
- **Resource model**: register and test-and-set addresses range over `ℕ` (unbounded address space), register words are arbitrary finite bitstrings `Bits := List Bool` (unbounded word length), and no uniform per-operation step-complexity bound across histories is claimed.
- **Finite process count**: the theorem proves existence for each fixed finite `n ≥ 2` (`∀ n, 2 ≤ n → ∃ d, ...`); unbounded-concurrency arrival models are not covered.
- **Stronger internal interfaces**: the underlying implementation in [CommonTwoQueueImpl/Main.lean](CommonTwoQueueImpl/Main.lean) (`CommonTwoQueueImpl.waitFreeExactFIFO`) additionally constructs a single-word finite-instruction-table `CommonTwoQueueImpl.Controller` for the same driver. To keep [Challenge.lean](Challenge.lean) concise and self-contained over Mathlib, `Controller` is not part of the compared `Challenge.lean` signature. An optional bridge to the external `AtlasA.Shared.TCS3416` problem statement lives in the upstream development repository (`tomato414941/truth-mines`, PR `#473`) rather than this standalone package.

### Literature Context

In the shared-memory synchronization hierarchy (Herlihy 1991, [doi:10.1145/114005.102808](https://doi.org/10.1145/114005.102808); Herlihy and Wing 1990, [doi:10.1145/78969.78972](https://doi.org/10.1145/78969.78972)), the class `Common₂` of consensus-number-2 primitives (Afek, Weisberger, and Weisman 1993, [doi:10.1145/164051.164071](https://doi.org/10.1145/164051.164071)) is known to implement wait-free stacks and restricted queues, including single-dequeuer queues, two-enqueuer queues, and single-enqueuer queues (David 2004, [MSc thesis](https://www.cs.toronto.edu/~matei/docs/msc-thesis.pdf); Afek, Gafni, and Morrison 2006/2007, [doi:10.1145/1146381.1146415](https://doi.org/10.1145/1146381.1146415), [doi:10.1007/s00446-007-0023-3](https://doi.org/10.1007/s00446-007-0023-3); Eisenstat 2008/2009, [arXiv:0805.0444](https://arxiv.org/abs/0805.0444)), as well as relaxed queues (Castañeda, Rajsbaum, and Raynal 2020/2021, [doi:10.4230/LIPIcs.OPODIS.2020.13](https://doi.org/10.4230/LIPIcs.OPODIS.2020.13)) and efficient multi-enqueuer multi-dequeuer queues using universal primitives such as compare-and-swap (alongside fetch-and-increment and registers) to optimize step complexity (Johnen, Khattabi, and Milani 2022/2023, [doi:10.4230/LIPIcs.OPODIS.2022.4](https://doi.org/10.4230/LIPIcs.OPODIS.2022.4)).

Whether unrestricted multi-enqueuer, multi-dequeuer, wait-free linearizable exact FIFO queues exist in `Common₂` was posed as a negative conjecture by Li (recorded as Conjecture 1.2 in David 2004), highlighted as an open problem in the introduction of Attiya, Castañeda, and Hendler (OPODIS 2015, [doi:10.4230/LIPIcs.OPODIS.2015.31](https://doi.org/10.4230/LIPIcs.OPODIS.2015.31)), and cataloged as problem [TCS-3416](https://vaclavrozhon.github.io/TCS500/index.html#TCS-3416) by Koucký and Rozhoň. `CommonTwoQueue.waitFreeExactFIFO` gives a positive resolution in the formal operational model specified above and refutes Li's conjecture for every finite `n ≥ 2` under that model. Priority relative to unindexed work outside the cited literature is unverified.

## Repository Structure and Module Index

| File / Directory | Role & Key Declarations |
| --- | --- |
| [Challenge.lean](Challenge.lean) | Self-contained Mathlib-only specification (289 lines) declaring the operational model and the four compared theorem statements (`ram_hardware_read_write`, `ram_hardware_test_and_set`, `fifo_sequential_example`, `waitFreeExactFIFO`). |
| [CommonTwoQueue/ChallengeDefs.lean](CommonTwoQueue/ChallengeDefs.lean) | Byte-identical copy of the header and definition prefix of [Challenge.lean](Challenge.lean), imported by the solution side. |
| [CommonTwoQueue.lean](CommonTwoQueue.lean) | Proves `ram_hardware_read_write`, `ram_hardware_test_and_set`, and `fifo_sequential_example` directly from `CommonTwoQueue.ChallengeDefs`, and proves `waitFreeExactFIFO` by transferring `CommonTwoQueueImpl.waitFreeExactFIFO` across the exact type correspondence. |
| [Solution.lean](Solution.lean) | Comparator solution root module (`public import CommonTwoQueue`). |
| [CommonTwoQueueImpl.lean](CommonTwoQueueImpl.lean) | Root re-export of the underlying implementation (`public import CommonTwoQueueImpl.Main`). |
| [CommonTwoQueueImpl/Main.lean](CommonTwoQueueImpl/Main.lean) | Main internal assembly proving `CommonTwoQueueImpl.Queue.binary_effective`, `CommonTwoQueueImpl.Queue.binary_correct`, and `CommonTwoQueueImpl.waitFreeExactFIFO` (including `CommonTwoQueueImpl.Controller`). |
| [CommonTwoQueueImpl/Implementation.lean](CommonTwoQueueImpl/Implementation.lean) | Structured-register queue driver `CommonTwoQueueImpl.Queue.implementation` and correctness theorem `CommonTwoQueueImpl.Queue.implementation_correct`. |
| [CommonTwoQueueImpl/Criterion.lean](CommonTwoQueueImpl/Criterion.lean) | Completion-to-all-schedules reduction `CommonTwoQueueImpl.correct_of_completed` for `CommonTwoQueueImpl.Correct`. |
| [CommonTwoQueueImpl/Transfer.lean](CommonTwoQueueImpl/Transfer.lean) | Binary-register simulation transfer theorem `CommonTwoQueueImpl.Wire.correct`. |
| [CommonTwoQueueImpl/Effective/Interface.lean](CommonTwoQueueImpl/Effective/Interface.lean) | Primitive-recursive interface `CommonTwoQueueImpl.Effective.ActionRule`, `CommonTwoQueueImpl.Effective.Local`, and `CommonTwoQueueImpl.Effective.actionRule`. |
| [CommonTwoQueueImpl/Effective/Controller.lean](CommonTwoQueueImpl/Effective/Controller.lean) | Compilation to a single-word controller `CommonTwoQueueImpl.Frame.controller` and effectiveness theorem `CommonTwoQueueImpl.Frame.effective`. |
| `CommonTwoQueueImpl/` (99 modules total) | Complete Lean 4 development ported from `tomato414941/truth-mines` PR `#473` (commit `ecdf5b842fadd8c0838d3d60b77165b2375c49c7`), including subpackages `CommonTwoQueueImpl/Counter/` (6 modules) and `CommonTwoQueueImpl/Effective/` (23 modules). |
| [comparator.json](comparator.json) | `leanprover/comparator` configuration listing all four compared theorems and permitting only `[propext, Quot.sound, Classical.choice]`. |
| [formalization.yaml](formalization.yaml) | Formalization metadata (schema v0.4), bibliographic sources, related formalizations, AI disclosure, and review status. |
| [.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) | Pinned `PalomarRegistry/PalomarSubmission` mechanical preflight workflow (`mode: full`). |

## Verification

- **Toolchain**: `leanprover/lean4:v4.35.0` with `mathlib` at `v4.35.0` ([lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json)).
- **Build**:
  ```bash
  lake build Challenge Solution
  ```
- **Comparator check**:
  ```bash
  lake comparator --config comparator.json
  ```
- **Axioms**: Every compared theorem in [Solution.lean](Solution.lean) uses only a subset of the standard Lean axioms `{propext, Classical.choice, Quot.sound}`, with zero `sorryAx` and zero custom or `Lean.ofReduceBool` axioms.

## Provenance, Authorship, and Review Status

- **Author & Maintainer**: Toru Tanaka (MIT License; see [LICENSE](LICENSE)).
- **AI Assistance Disclosure**: The Lean 4 formalization and proofs were developed using AI-assisted agentic coding workflows under human supervision by Toru Tanaka (see `automation` in [formalization.yaml](formalization.yaml)).
- **Upstream & Related Formalizations**: This standalone repository packages the `CommonTwoQueue` development from `tomato414941/truth-mines` PR `#473` (commit `ecdf5b842fadd8c0838d3d60b77165b2375c49c7`) without external project dependencies. It relates to the independent TCS-3416 problem statement `AtlasA.Shared.TCS3416` in `vaclavrozhon/TCS500` (commit `b8c7c680650176a0e5b4a613c7f16a5b1df24065`).
- **Companion Paper**: Toru Tanaka, *Wait-free FIFO queues from registers and test-and-set*, Hexagon preprint [hexagon:2612.02981v1](https://hexagonmath.org/2612.02981v1) (2026-12-16).
- **Review Status**: `agent-reviewed` (mechanically verified by Lean 4.35.0, `leanprover/comparator`, and PalomarSubmission full preflight, and screened in a distinct read-only pre-submission six-pass automated editorial review by `claude-opus-5-5`; no independent human mathematical peer review has yet been completed).
