module

public import CommonTwoQueueImpl.Criterion
public import CommonTwoQueueImpl.Completed

/-!
# Queue implementation with finite structured register values

The concrete next-action routine only uses the calling process's
identifier, local serial, request and previous primitive replies.
This theorem is also the input to the binary register implementation.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

abbrev Action (n : ℕ) := Log.Command n (Message n)
abbrev Response (n : ℕ) := Log.Reply n (Message n)

def implementation (n : ℕ) : Driver n (Action n) (Response n) := driver program

theorem implementation_correct {n : ℕ} (hn : 0 < n) :
    Correct RAM.hardware (implementation n) := by
  let : Inhabited (Action n) := ⟨.read (.level 0)⟩
  apply correct_of_completed (p := program) hn
  exact fun mem run => completed mem run

end CommonTwoQueueImpl.Queue
