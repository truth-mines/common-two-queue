module

public import CommonTwoQueueImpl.Counter.Control
public import CommonTwoQueueImpl.Effective.Frames
public import CommonTwoQueueImpl.Wire

/-!
# Single-word process interface

The process receives just one private binary string and returns an
instruction with a continuation word. The first field of a new private
input distinguishes an invocation from a hardware reply. Writes have no
reply payload. The scheduler copies the continuation word unchanged in
that case. The tags, addresses, payloads and private state follow the
TCS-3416 convention.
-/

@[expose] public section

namespace CommonTwoQueueImpl

namespace Frame

def argument : Request → Bits
  | .enqueue x => false :: false :: x
  | .dequeue => [false,true]

def result : Answer → Bits
  | .ack => [false,false]
  | .empty => [false,true]
  | .item x => true :: x

def ready {n : ℕ} (j : Job n) : Bits :=
  triple (digits n) (digits j.2) (digits (j.1.val + 1))

def invoke (p : Bits) (x : Request) : Bits := triple [false] p (argument x)

def reply (p r : Bits) : Bits := triple [true] p r

inductive Action where
  | read (r : ℕ) (p : Bits)
  | write (r : ℕ) (v p : Bits)
  | test (r : ℕ) (p : Bits)
  | ret (v p : Bits)

def Action.code : Action → Bits
  | .read r p => Frame.code 1 ++ Frame.code r ++ p
  | .write r v p => Frame.code 2 ++ Frame.code r ++ (field v ++ p)
  | .test r p => Frame.code 3 ++ Frame.code r ++ p
  | .ret v p => Frame.code 4 ++ (field v ++ p)

end Frame

open Frame

/-- A private machine for d. The busy relation is an invariant, not
an input to the machine. It must hold on entry and after each action,
including a read of an arbitrary binary string. -/
structure Controller {n : ℕ} (d : Driver n Raw RawReply) where
  next : Bits → Action
  computed : Counter.Computed (fun s => (next s).code)
  busy : Job n → Request → List RawReply → Bits → Prop
  start : ∀ j x, busy j x [] (invoke (ready j) x)
  finish : ∀ {j x rs s y}, busy j x rs s → d j x rs = .inl y →
    next s = .ret (result y) (ready (j.1, j.2 + 1))
  read : ∀ {j x rs s r}, busy j x rs s → d j x rs = .inr (.read r) →
    ∃ p, next s = .read r p ∧ ∀ v, busy j x (rs ++ [(v,false)]) (reply p v)
  write : ∀ {j x rs s r v}, busy j x rs s → d j x rs = .inr (.write r v) →
    ∃ p, next s = .write r v p ∧ busy j x (rs ++ [([],false)]) p
  test : ∀ {j x rs s r}, busy j x rs s → d j x rs = .inr (.test r) →
    ∃ p, next s = .test r p ∧ ∀ b, busy j x (rs ++ [([],b)]) (reply p [b])

end CommonTwoQueueImpl
