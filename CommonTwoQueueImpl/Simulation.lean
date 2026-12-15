module

public import CommonTwoQueueImpl.Wire

/-!
# Simulation of all scheduler commands

Decode the registers and the saved transcripts. With the same external
schedule the two executions then agree on all user-visible events, at
exactly the same times. The relation also tracks individual memory
actions to allow induction across arbitrary interruptions.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Wire

variable {L K V : Type} {n : ℕ} [Codec V] [Inhabited V]

def thread (r : Thread RawReply) : Thread (V × Bool) :=
  ⟨r.count, r.busy.map fun (x, rs) => (x, rs.map reply)⟩

variable (c : Layout L K)

def project (s : System n RawReply RawMemory) :
    System n (V × Bool) (RAM.Memory L K V) :=
  ⟨memory c s.memory, fun i => thread (s.thread i)⟩

inductive Related : Event n (RAM.Op L K V) (V × Bool) → Event n Raw RawReply → Prop
  | idle : Related .idle .idle
  | start (j : Job n) (x : Request) : Related (.start j x) (.start j x)
  | finish (j : Job n) (y : Answer) : Related (.finish j y) (.finish j y)
  | use (j : Job n) (q : RAM.Op L K V) (r : RawReply) :
    Related (.use j q (reply r)) (.use j (command c q) r)

variable [DecidableEq L] [DecidableEq K]
  (d : Driver n (RAM.Op L K V) (V × Bool)) (s : System n RawReply RawMemory)

theorem issue (u : Command n) :
    Related c ((project c s).issue RAM.hardware d u)
      (s.issue RAM.hardware (compile c d) u) := by
  cases u with
  | pause => exact .idle
  | invoke i x =>
    cases h : (s.thread i).busy with
    | none => simpa [System.issue, project, thread, h] using
        (Related.start (V := V) (c := c) (i, (s.thread i).count) x)
    | some a => simp [System.issue, project, thread, h]; exact .idle
  | tick i =>
    cases h : (s.thread i).busy with
    | none => simp [System.issue, project, thread, h]; exact .idle
    | some a =>
      obtain ⟨x, rs⟩ := a
      cases op : d (i, (s.thread i).count) x (rs.map reply) with
      | inl y =>
        simp [System.issue, project, thread, h, compile, op]
        exact .finish _ _
      | inr q =>
        simp [System.issue, project, thread, h, compile, op, action]
        exact .use _ _ _

theorem respond {e : Event n (RAM.Op L K V) (V × Bool)} {f : Event n Raw RawReply}
    (h : Related c e f) :
    (project c s).respond RAM.hardware e = project c (s.respond RAM.hardware f) := by
  cases h with
  | idle => rfl
  | start j x | finish j x =>
    simp only [project, System.respond, System.mk.injEq, true_and]
    funext i
    by_cases eq : i = j.1
    · subst i; simp [thread]
    · simp [eq]
  | use j q r =>
    simp only [project, System.respond, action, System.mk.injEq, true_and]
    funext i
    by_cases eq : i = j.1
    · subst i
      cases h : (s.thread j.1).busy <;> simp [thread, h]
    · simp [eq]

variable (a : Schedule n)

abbrev source : Execution n (RAM.Op L K V) (V × Bool) (RAM.Memory L K V) :=
  ⟨RAM.hardware, d, a⟩

abbrev target : Execution n Raw RawReply RawMemory :=
  ⟨RAM.hardware, compile c d, a⟩

theorem configs (t : ℕ) :
    (source d a).config t = project c ((target c d a).config t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Execution.next_config, Execution.next_config, Execution.event, ih]
    exact respond c _ (issue c d _ _)

theorem events (t : ℕ) :
    Related c ((source d a).event t) ((target c d a).event t) := by
  rw [Execution.event, configs]
  exact issue c d _ _

end CommonTwoQueueImpl.Wire
