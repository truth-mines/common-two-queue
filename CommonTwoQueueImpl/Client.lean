module

public import CommonTwoQueueImpl.Projection

/-!
# Queue implementation

All public information comes from the log. In particular a bid is
published with a certificate for the enqueue prefix already observed
by that caller. When probing, offers are cumulative per occurrence and
process. A test succeeds exactly when the set returned by that append
contains no previous test of the same occurrence.

All loops have explicit finite control, including on spurious replies.
The proofs distinguish a genuine empty response after failed bids
from the unreachable exhaustion of the probe budget.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

open Finset

variable {n : ℕ}

def posting (v : Feed n) : Message n :=
  .post v.ledger.count v.ledger.guard v.items

def offer (v : Feed n) : Bid := ⟨v.ledger.guard, v.items.card⟩

def issue (v w : Feed n) : Option ℕ := w.ledger.grant v.ledger.count (offer v)

def available (v w : Feed n) : Views := insert v.items w.views

def instruction (p : Fin n) (q : Probe) : Message n :=
  match q.phase with
  | .offer => .offer q.search.next p q.search.pool
  | .test => .test q.search.next
  | .read _ _ => .read

def advance (p : Fin n) (q : Probe) (v : Feed n) : ℕ ⊕ Probe :=
  (Probe.step p 0 (v.board p) q).2

def probe (p : Fin n) : ℕ → Probe → Client n Answer
  | 0, _ => .done .empty
  | k + 1, q => .ask (instruction p q) fun v =>
      match advance p q v with
      | .inl x => .done (.item (payload x))
      | .inr q' => probe p k q'

def fuel (n : ℕ) (u : Views) : ℕ := (u.biUnion id).card * (n + 3) + n + 3

def remove (p : Fin n) (u : Views) (r : ℕ) : Client n Answer :=
  probe p (fuel n u) (Probe.start u r)

def resolve (p : Fin n) (v w : Feed n) (retry : Client n Answer) : Client n Answer :=
  match issue v w with
  | none => retry
  | some r => remove p (available v w) r

/-- Each retry starts with a new enrollment. -/
def retries (p : Fin n) : ℕ → Client n Answer
  | 0 => .done .empty
  | k + 1 => .ask .enroll fun v =>
      .ask (posting v) fun w => resolve p v w (retries p k)

/-- Take a first attempt, reserving one additional attempt per
unposted enrollment seen in its initial response. -/
def dequeue (p : Fin n) : Client n Answer :=
  .ask .enroll fun v =>
    .ask (posting v) fun w => resolve p v w (retries p v.ledger.waiting)

def enqueue (x : ℕ) : Client n Answer :=
  .ask (.put x) fun v =>
    .ask (.certify v.ledger.count (insert x v.items)) fun _ => .done .ack

def client (j : Job n) : Request → Client n Answer
  | .enqueue x => enqueue (occurrence j x)
  | .dequeue => dequeue j.1

/-- The actual queue, using only reads, writes and tests. -/
def program (j : Job n) (request : Request) : Log.Code n (Message n) Answer :=
  Calls.Inlined Log.append client j request

end CommonTwoQueueImpl.Queue
