module

public import CommonTwoQueueImpl.Codec
public import CommonTwoQueueImpl.Scheduler

/-!
# One-for-one implementation by bit-string registers and test-and-set

Addresses in each bank are natural numbers. The empty string is the
initial register value. A write prefixes the self-delimiting code with
a bit to distinguish it from the initial state. The local program can
decode all earlier replies before selecting a command. No extra shared
actions are required.
-/

@[expose] public section

namespace CommonTwoQueueImpl

abbrev Raw := RAM.Op ℕ ℕ Bits
abbrev RawReply := Bits × Bool
abbrev RawMemory := RAM.Memory ℕ ℕ Bits

structure Layout (L K : Type) where
  address : L → ℕ
  index : K → ℕ
  address_inj : Function.Injective address
  index_inj : Function.Injective index

namespace Wire

variable {L K V : Type} {n : ℕ} [Codec V] [Inhabited V]

def store (v : V) : Bits := true :: Codec.emit v

def restore : Bits → V
  | [] => default
  | _ :: s => ((Codec.read s).map Prod.fst).getD default

theorem restore_store (v : V) : restore (store v) = v := by
  have inv := Codec.recover v []
  rw [List.append_nil] at inv
  simp [store, restore, inv]

def reply (r : RawReply) : V × Bool := (restore r.1, r.2)

variable (c : Layout L K)

def command : RAM.Op L K V → Raw
  | .read l => .read (c.address l)
  | .write l v => .write (c.address l) (store v)
  | .test k => .test (c.index k)

def compile (d : Driver n (RAM.Op L K V) (V × Bool)) : Driver n Raw RawReply :=
  fun j x rs => (d j x (rs.map reply)).map id (command c)

def memory (m : RawMemory) : RAM.Memory L K V :=
  ⟨fun l => restore (m.reg (c.address l)), fun k => m.bit (c.index k)⟩

variable [DecidableEq L] [DecidableEq K]

theorem action (m : RawMemory) (q : RAM.Op L K V) :
    RAM.hardware.action (memory c m) q =
      (memory c (RAM.hardware.action m (command c q)).1,
       reply (RAM.hardware.action m (command c q)).2) := by
  cases q with
  | read => rfl
  | write l v =>
    refine Prod.ext ?_ rfl
    simp only [RAM.hardware, command, memory, RAM.Memory.mk.injEq, and_true]
    funext a
    by_cases h : a = l
    · subst a
      simp [restore_store]
    · simp [Function.update_of_ne h, Function.update_of_ne (c.address_inj.ne h)]
  | test k =>
    refine Prod.ext ?_ rfl
    simp only [RAM.hardware, command, memory, RAM.Memory.mk.injEq, true_and]
    funext i
    by_cases h : i = k
    · subst i
      simp
    · simp [Function.update_of_ne h, Function.update_of_ne (c.index_inj.ne h)]

end Wire
end CommonTwoQueueImpl
