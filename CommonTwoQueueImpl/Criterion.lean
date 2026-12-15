module

public import CommonTwoQueueImpl.Replay

/-!
# From completed hardware executions to all schedules

Every call, response and step in a completed prefix has been derived
from the machine, including the clock gaps for invocations and returns.
For a general prefix we may apply the completed-execution proof after
extending it and then preserve the chosen answers to pending calls.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Queue

variable {Q R M : Type} {n : ℕ}

def Correct (D : Device Q R M) (d : Driver n Q R) : Prop :=
  ∀ s : Schedule n, let a : Execution n Q R M := ⟨D, d, s⟩
    (∀ l, a.Linearizable l) ∧ a.WaitFree

def CompleteOrder (D : Device Q R M) (p : Protocol n Q R) : Prop :=
  ∀ {w : Work n} {a : Placement w.jobs} {T : Tape Q R},
    Trace D a.steps T → w.Runs a T p →
    Linear w (fun i j => Before (a.times i) (a.times j))

theorem correct_of_completed [Inhabited Q] [Inhabited R] (hn : 0 < n)
    {D : Device Q R M} {p : Protocol n Q R} (proof : CompleteOrder D p) :
    Correct D (driver p) := by
  intro s
  let a : Execution n Q R M := ⟨D, driver p, s⟩
  have code : a.next = driver p := rfl
  refine ⟨fun l => ?_, Execution.wait_free code⟩
  obtain ⟨b, u, dev, alg, ext, closed⟩ := Execution.completion code hn l
  obtain ⟨w, cov⟩ := Execution.closed_work closed
  have run := Execution.runs (alg.trans code) closed cov
  have mem := Execution.trace cov
  rw [dev] at mem
  exact ext.restrict ⟨w, cov, (proof mem run).mono (fun _ _ _ _ => Execution.times_before)⟩

end CommonTwoQueueImpl
