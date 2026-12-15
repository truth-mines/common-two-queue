module

public import CommonTwoQueue.ChallengeDefs
public import CommonTwoQueueImpl.Main

/-!
# Proof of `Challenge.lean` Statements via `CommonTwoQueueImpl`

This module proves the three definition-fidelity checks directly against `CommonTwoQueue.ChallengeDefs`
and transfers `CommonTwoQueueImpl.waitFreeExactFIFO` across the exact 1-to-1 structural equivalence
between `CommonTwoQueue` and `CommonTwoQueueImpl`.
-/

public section

namespace CommonTwoQueue

private def toReq : Request → CommonTwoQueueImpl.Request
  | .enqueue x => .enqueue x
  | .dequeue => .dequeue

private def ofReq : CommonTwoQueueImpl.Request → Request
  | .enqueue x => .enqueue x
  | .dequeue => .dequeue

private theorem ofReq_toReq (x : Request) : ofReq (toReq x) = x := by cases x <;> rfl
private theorem toReq_ofReq (x : CommonTwoQueueImpl.Request) : toReq (ofReq x) = x := by
  cases x <;> rfl

private def toAns : Answer → CommonTwoQueueImpl.Answer
  | .ack => .ack
  | .item x => .item x
  | .empty => .empty

private def ofAns : CommonTwoQueueImpl.Answer → Answer
  | .ack => .ack
  | .item x => .item x
  | .empty => .empty

private theorem ofAns_toAns (y : Answer) : ofAns (toAns y) = y := by cases y <;> rfl
private theorem toAns_ofAns (y : CommonTwoQueueImpl.Answer) : toAns (ofAns y) = y := by
  cases y <;> rfl

private def toOp : RAM.Op ℕ ℕ Bits → CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits
  | .read l => .read l
  | .write l v => .write l v
  | .test k => .test k

private def ofOp : CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits → RAM.Op ℕ ℕ Bits
  | .read l => .read l
  | .write l v => .write l v
  | .test k => .test k

private theorem toOp_ofOp (q : CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) : toOp (ofOp q) = q := by
  cases q <;> rfl

private def ofDriver {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool)) :
    Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool) :=
  fun j x rs => (d j (toReq x) rs).map ofAns ofOp

private def toCmd {n : ℕ} : Command n → CommonTwoQueueImpl.Command n
  | .pause => .pause
  | .invoke i x => .invoke i (toReq x)
  | .tick i => .tick i

private def toSched {n : ℕ} (s : Schedule n) : CommonTwoQueueImpl.Schedule n :=
  fun t => toCmd (s t)

private def toMem (m : RAM.Memory ℕ ℕ Bits) : CommonTwoQueueImpl.RAM.Memory ℕ ℕ Bits :=
  ⟨m.reg, m.bit⟩

private def toThread (th : Thread (Bits × Bool)) : CommonTwoQueueImpl.Thread (Bits × Bool) :=
  ⟨th.count, th.busy.map fun (x, rs) => (toReq x, rs)⟩

private def toSys {n : ℕ} (s : System n (Bits × Bool) (RAM.Memory ℕ ℕ Bits)) :
    CommonTwoQueueImpl.System n (Bits × Bool) (CommonTwoQueueImpl.RAM.Memory ℕ ℕ Bits) :=
  ⟨toMem s.memory, fun i => toThread (s.thread i)⟩

private def toEvent {n : ℕ} :
    Event n (RAM.Op ℕ ℕ Bits) (Bits × Bool) →
      CommonTwoQueueImpl.Event n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool)
  | .idle => .idle
  | .start j x => .start j (toReq x)
  | .use j q r => .use j (toOp q) r
  | .finish j y => .finish j (toAns y)

private theorem toMem_action (m : RAM.Memory ℕ ℕ Bits) (q : RAM.Op ℕ ℕ Bits) :
    toMem (RAM.hardware.action m q).1 =
      (CommonTwoQueueImpl.RAM.hardware.action (toMem m) (toOp q)).1 ∧
    (RAM.hardware.action m q).2 =
      (CommonTwoQueueImpl.RAM.hardware.action (toMem m) (toOp q)).2 := by
  cases q <;> exact ⟨rfl, rfl⟩

private theorem toEvent_issue {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool))
    (s : System n (Bits × Bool) (RAM.Memory ℕ ℕ Bits)) (c : Command n) :
    toEvent (s.issue RAM.hardware (ofDriver d) c) =
      (toSys s).issue CommonTwoQueueImpl.RAM.hardware d (toCmd c) := by
  cases c with
  | pause => rfl
  | invoke i x =>
    cases h : (s.thread i).busy <;>
      simp [System.issue, CommonTwoQueueImpl.System.issue, toSys, toThread, toCmd, toEvent, h]
  | tick i =>
    cases h : (s.thread i).busy with
    | none =>
      simp [System.issue, CommonTwoQueueImpl.System.issue, toSys, toThread, toCmd, toEvent, h]
    | some p =>
      rcases p with ⟨x, rs⟩
      simp only [System.issue, CommonTwoQueueImpl.System.issue, toSys, toThread, toCmd, h,
        Option.map_some, ofDriver]
      cases hd : d (i, (s.thread i).count) (toReq x) rs with
      | inl y => simp [toEvent, toAns_ofAns]
      | inr q =>
        simp only [Sum.map_inr, toEvent, toOp_ofOp]
        have hact := (toMem_action s.memory (ofOp q)).2
        rw [toOp_ofOp] at hact
        exact congrArg (CommonTwoQueueImpl.Event.use (i, (s.thread i).count) q) hact

private theorem toSys_respond {n : ℕ}
    (s : System n (Bits × Bool) (RAM.Memory ℕ ℕ Bits))
    (e : Event n (RAM.Op ℕ ℕ Bits) (Bits × Bool)) :
    toSys (s.respond RAM.hardware e) =
      (toSys s).respond CommonTwoQueueImpl.RAM.hardware (toEvent e) := by
  cases e with
  | idle => rfl
  | start j x =>
    simp only [System.respond, CommonTwoQueueImpl.System.respond, toSys, toEvent]
    congr 1
    funext i
    by_cases hi : i = j.1
    · subst hi; simp [toThread]
    · simp [Function.update_of_ne hi]
  | use j q r =>
    simp only [System.respond, CommonTwoQueueImpl.System.respond, toSys, toEvent]
    refine congrArg₂ CommonTwoQueueImpl.System.mk (toMem_action s.memory q).1 ?_
    funext i
    by_cases hi : i = j.1
    · subst hi
      simp only [Function.update_self, toThread]
      cases h : (s.thread j.1).busy with
      | none => rfl
      | some p => rcases p with ⟨x, rs⟩; rfl
    · simp [Function.update_of_ne hi]
  | finish j y =>
    simp only [System.respond, CommonTwoQueueImpl.System.respond, toSys, toEvent]
    congr 1
    funext i
    by_cases hi : i = j.1
    · subst hi; simp [toThread]
    · simp [Function.update_of_ne hi]

private theorem toSys_config {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool))
    (s : Schedule n) (t : ℕ) :
    toSys ((Execution.mk RAM.hardware (ofDriver d) s).config t) =
      (CommonTwoQueueImpl.Execution.mk CommonTwoQueueImpl.RAM.hardware d (toSched s)).config t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Execution.config, CommonTwoQueueImpl.Execution.config]
    rw [toSys_respond, toEvent_issue, ih]
    rfl

private theorem toEvent_event {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool))
    (s : Schedule n) (t : ℕ) :
    toEvent ((Execution.mk RAM.hardware (ofDriver d) s).event t) =
      (CommonTwoQueueImpl.Execution.mk CommonTwoQueueImpl.RAM.hardware d (toSched s)).event t := by
  simp only [Execution.event, CommonTwoQueueImpl.Execution.event]
  rw [toEvent_issue, toSys_config]
  rfl

private theorem event_start_iff {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool))
    (s : Schedule n) (t : ℕ) (j : Job n) (x : Request) :
    (Execution.mk RAM.hardware (ofDriver d) s).event t = .start j x ↔
      (CommonTwoQueueImpl.Execution.mk CommonTwoQueueImpl.RAM.hardware d (toSched s)).event t =
        .start j (toReq x) := by
  constructor
  · intro h; rw [← toEvent_event, h]; rfl
  · intro h
    rw [← toEvent_event] at h
    cases he : (Execution.mk RAM.hardware (ofDriver d) s).event t with
    | start j' x' =>
      rw [he] at h
      simp only [toEvent, CommonTwoQueueImpl.Event.start.injEq] at h
      rcases h with ⟨rfl, hx⟩
      have hx' : x' = x := by rw [← ofReq_toReq x', hx, ofReq_toReq]
      rw [hx']
    | _ => rw [he] at h; cases h

private theorem event_finish_iff {n : ℕ}
    (d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool))
    (s : Schedule n) (t : ℕ) (j : Job n) (y : Answer) :
    (Execution.mk RAM.hardware (ofDriver d) s).event t = .finish j y ↔
      (CommonTwoQueueImpl.Execution.mk CommonTwoQueueImpl.RAM.hardware d (toSched s)).event t =
        .finish j (toAns y) := by
  constructor
  · intro h; rw [← toEvent_event, h]; rfl
  · intro h
    rw [← toEvent_event] at h
    cases he : (Execution.mk RAM.hardware (ofDriver d) s).event t with
    | finish j' y' =>
      rw [he] at h
      simp only [toEvent, CommonTwoQueueImpl.Event.finish.injEq] at h
      rcases h with ⟨rfl, hy⟩
      have hy' : y' = y := by rw [← ofAns_toAns y', hy, ofAns_toAns]
      rw [hy']
    | _ => rw [he] at h; cases h

private theorem ofFIFO {q q' : List Bits} {x : CommonTwoQueueImpl.Request}
    {y : CommonTwoQueueImpl.Answer} (h : CommonTwoQueueImpl.Queue.FIFO q x y q') :
    FIFO q (ofReq x) (ofAns y) q' := by
  cases h with
  | enqueue => exact FIFO.enqueue _ _
  | item => exact FIFO.item _ _
  | empty => exact FIFO.empty

private def ofWork {n : ℕ} (w : CommonTwoQueueImpl.Queue.Work n) : Work n where
  jobs := w.jobs
  input j := ofReq (w.input j)
  output j := ofAns (w.output j)

private theorem ofLegal {n : ℕ} {w : CommonTwoQueueImpl.Queue.Work n}
    {js : List (Job n)} {q q' : List Bits}
    (h : CommonTwoQueueImpl.Queue.Legal w js q q') : Legal (ofWork w) js q q' := by
  induction h with
  | nil => exact Legal.nil _
  | cons hstep _ ih => exact Legal.cons (ofFIFO hstep) ih

private theorem actionRule_ofDriver {n : ℕ}
    {d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool)}
    (hd : CommonTwoQueueImpl.Effective.ActionRule d) :
    Effective.ActionRule (ofDriver d) := by
  refine hd.of_eq fun u => ?_
  have hreq : toReq (Effective.request.symm u.2.1) =
      CommonTwoQueueImpl.Effective.request.symm u.2.1 := by
    cases u.2.1 <;> rfl
  simp only [ofDriver, hreq]
  cases d u.1 (CommonTwoQueueImpl.Effective.request.symm u.2.1) u.2.2 with
  | inl y =>
    simp only [Sum.map_inl]
    cases y <;> rfl
  | inr q =>
    simp only [Sum.map_inr]
    cases q <;> rfl

private theorem correct_ofDriver {n : ℕ}
    {d : CommonTwoQueueImpl.Driver n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool)}
    (h : CommonTwoQueueImpl.Correct CommonTwoQueueImpl.RAM.hardware d) :
    Correct RAM.hardware (ofDriver d) := by
  intro s
  let a : Execution n (RAM.Op ℕ ℕ Bits) (Bits × Bool) (RAM.Memory ℕ ℕ Bits) :=
    ⟨RAM.hardware, ofDriver d, s⟩
  let b : CommonTwoQueueImpl.Execution n (CommonTwoQueueImpl.RAM.Op ℕ ℕ Bits) (Bits × Bool)
      (CommonTwoQueueImpl.RAM.Memory ℕ ℕ Bits) :=
    ⟨CommonTwoQueueImpl.RAM.hardware, d, toSched s⟩
  obtain ⟨hlin, hwf⟩ := h (toSched s)
  refine ⟨fun l => ?_, ?_⟩
  · obtain ⟨w, hcov, js, hnd, hmem, hpair, q, hleg⟩ := hlin l
    refine ⟨ofWork w, ⟨fun j => ?_, fun t lt j x hs => ?_, fun t lt j y hf => ?_⟩,
      js, hnd, hmem, ?_, q, ofLegal hleg⟩
    · change j ∈ w.jobs ↔ a.Invoked l j
      rw [hcov.jobs j]
      constructor
      · rintro ⟨t, lt, x, hx⟩
        refine ⟨t, lt, ofReq x, (event_start_iff d s t j (ofReq x)).mpr ?_⟩
        rwa [toReq_ofReq]
      · rintro ⟨t, lt, x, hx⟩
        exact ⟨t, lt, toReq x, (event_start_iff d s t j x).mp hx⟩
    · have h1 := hcov.arguments t lt j (toReq x) ((event_start_iff d s t j x).mp hs)
      change ofReq (w.input j) = x
      rw [h1, ofReq_toReq]
    · have h1 := hcov.responses t lt j (toAns y) ((event_finish_iff d s t j y).mp hf)
      exact ⟨h1.1, by change ofAns (w.output j) = y; rw [h1.2, ofAns_toAns]⟩
    · refine hpair.imp fun {i j} hnot hji => hnot ?_
      rcases hji with hloc | ⟨t, ht, u, hu, htu, ⟨y, hy⟩, ⟨x, hx⟩⟩
      · exact Or.inl hloc
      · exact Or.inr ⟨t, ht, u, hu, htu,
          ⟨toAns y, (event_finish_iff d s t j y).mp hy⟩,
          ⟨toReq x, (event_start_iff d s u i x).mp hx⟩⟩
  · intro t j x hstart hcont
    have hcont' : CommonTwoQueueImpl.Execution.Continues (toSched s) j.1 := by
      intro m
      obtain ⟨k, hkm, hk⟩ := hcont m
      change s k = .tick j.1 at hk
      exact ⟨k, hkm, by simp [toSched, hk, toCmd]⟩
    obtain ⟨k, hkt, y, hfin⟩ := hwf t j (toReq x) ((event_start_iff d s t j x).mp hstart) hcont'
    refine ⟨k, hkt, ofAns y, (event_finish_iff d s k j (ofAns y)).mpr ?_⟩
    rwa [toAns_ofAns]

/-- Writing `v` to register `r` then reading `r` returns `v` without mutating state, leaving
distinct registers `r' ≠ r` and all test-and-set bits unchanged. -/
theorem ram_hardware_read_write {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V]
    (m : RAM.Memory L K V) (r r' : L) (k : K) (v : V) (hne : r' ≠ r) :
    let m₁ := (RAM.hardware.action m (.write r v)).1
    let res := RAM.hardware.action m₁ (.read r)
    res.1 = m₁ ∧ res.2.1 = v ∧ m₁.reg r' = m.reg r' ∧ m₁.bit k = m.bit k := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [RAM.hardware]
  · simp [RAM.hardware, Function.update_of_ne hne]

/-- On `RAM.hardware.init`, the first `test k` returns `false` and sets bit `k` to `true`, a
second `test k` returns `true`, and distinct bits `k' ≠ k` and registers remain initial. -/
theorem ram_hardware_test_and_set {L K V : Type} [DecidableEq L] [DecidableEq K] [Inhabited V]
    (k k' : K) (r : L) (hne : k' ≠ k) :
    let init : RAM.Memory L K V := RAM.hardware.init
    let step₁ := RAM.hardware.action init (.test k)
    let step₂ := RAM.hardware.action step₁.1 (.test k)
    step₁.2.2 = false ∧ step₁.1.bit k = true ∧ step₂.2.2 = true ∧ step₂.1.bit k = true ∧
    step₁.1.bit k' = false ∧ step₁.1.reg r = default := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl⟩
  · simp [RAM.hardware]
  · simp [RAM.hardware]
  · simp [RAM.hardware]
  · simp [RAM.hardware, Function.update_of_ne hne]

/-- Sequential transitions `enqueue x ↦ ack`, `enqueue y ↦ ack`, `dequeue ↦ item x`,
`dequeue ↦ item y`, `dequeue ↦ empty` are legal under `FIFO`, with unique dequeue outcomes. -/
theorem fifo_sequential_example (x y : Bits) :
    FIFO [] (.enqueue x) .ack [x] ∧ FIFO [x] (.enqueue y) .ack [x, y] ∧
    FIFO [x, y] .dequeue (.item x) [y] ∧ FIFO [y] .dequeue (.item y) [] ∧
    FIFO [] .dequeue .empty [] ∧
    (∀ a q, FIFO [x, y] .dequeue a q → a = .item x ∧ q = [y]) ∧
    (∀ a q, FIFO [] .dequeue a q → a = .empty ∧ q = []) := by
  refine ⟨FIFO.enqueue [] x, FIFO.enqueue [x] y, FIFO.item x [y], FIFO.item y [], FIFO.empty,
    ?_, ?_⟩
  · rintro a q h; cases h; exact ⟨rfl, rfl⟩
  · rintro a q h; cases h; exact ⟨rfl, rfl⟩

/-- For every finite `n ≥ 2`, there exists a deterministic wait-free linearizable exact FIFO queue
driver in `Common₂` with a primitive recursive next-action rule. -/
theorem waitFreeExactFIFO (n : ℕ) (hn : 2 ≤ n) :
    ∃ d : Driver n (RAM.Op ℕ ℕ Bits) (Bits × Bool),
      Effective.ActionRule d ∧ Correct RAM.hardware d := by
  obtain ⟨d, heff, hcorr, _⟩ := CommonTwoQueueImpl.waitFreeExactFIFO n hn
  exact ⟨ofDriver d, actionRule_ofDriver heff, correct_ofDriver hcorr⟩

end CommonTwoQueue
