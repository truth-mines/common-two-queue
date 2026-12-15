module

public import CommonTwoQueueImpl.Attempts

/-!
# Completed client executions

Use 'Log.abstract_run' to obtain this form from hardware. Jobs here
are process names paired with local invocation numbers. The abstract
tape has no gaps and no events outside those jobs.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

open Finset

structure Run (n : ℕ) where
  work : Calls n Request Answer
  pos : Placement work.jobs
  tape : Stream n
  length : ℕ
  total : pos.steps = range length
  runs : work.Runs pos tape client
  atomic : Log.Atomic length tape

namespace Run

variable {n : ℕ} {z : Run n}

def enqs (z : Run n) := z.work.jobs.filter fun j => z.work.input j ≠ .dequeue
def deqs (z : Run n) := z.work.jobs.filter fun j => z.work.input j = .dequeue

abbrev Sender (z : Run n) := { j : Job n // j ∈ z.enqs }
abbrev Receiver (z : Run n) := { j : Job n // j ∈ z.deqs }

theorem sender_mem (e : Sender z) : e.val ∈ z.work.jobs := (mem_filter.mp e.property).1
theorem receiver_mem (d : Receiver z) : d.val ∈ z.work.jobs := (mem_filter.mp d.property).1

theorem sender_ne (e : Sender z) (d : Receiver z) : e.val ≠ d.val := by
  intro eq
  have v := (mem_filter.mp e.property).2
  rw [eq] at v
  exact v (mem_filter.mp d.property).2

def value (e : Sender z) : Bits :=
  match z.work.input e.val with
  | .enqueue x => x
  | .dequeue => []

def name (e : Sender z) := occurrence e.val (value e)

theorem name_inj : Function.Injective (name (z := z)) :=
  fun _ _ h => Subtype.ext (occurrence_inj h).1

theorem sender_input (e : Sender z) : z.work.input e.val = .enqueue (value e) := by
  unfold value
  cases h : z.work.input e.val with
  | enqueue _ => rfl
  | dequeue => exact False.elim ((mem_filter.mp e.property).2 h)

theorem receiver_input (d : Receiver z) : z.work.input d.val = .dequeue :=
  (mem_filter.mp d.property).2

abbrev feed (z : Run n) (t : ℕ) := z.tape.reply t
abbrev state (z : Run n) (t : ℕ) := (z.feed t).ledger
abbrev items (z : Run n) (t : ℕ) := (z.feed t).items
abbrev views (z : Run n) (t : ℕ) := (z.feed t).views

theorem live {j : Job n} {t : ℕ} (hj : j ∈ z.work.jobs) (ht : t ∈ z.pos.times j) :
    t < z.length := by
  have h := z.pos.subset hj ht
  rw [z.total, mem_range] at h
  exact h

theorem owner {t : ℕ} (ht : t < z.length) :
    ∃ j ∈ z.work.jobs, t ∈ z.pos.times j := by
  rw [← Placement.mem_steps, z.total, mem_range]
  exact ht

structure Submission (e : Sender z) where
  put : ℕ
  cert : ℕ
  steps : z.pos.times e.val = {put, cert}
  lt : put < cert
  start : z.tape.query put = .put (name e)
  finish : z.tape.query cert =
    .certify (z.state put).count (insert (name e) (z.items put))
  ack : z.work.output e.val = .ack

structure Removal (d : Receiver z) where
  first : ℕ
  mem : first ∈ z.pos.times d.val
  least : ∀ t ∈ z.pos.times d.val, first ≤ t
  trail : Trail z.tape d.val.1 (z.pos.times d.val) (z.work.output d.val)
    ((z.state first).waiting + 1)

theorem submitted (e : Sender z) : Nonempty (Submission e) := by
  have h := z.runs _ (sender_mem e)
  rw [sender_input e, client, enqueue, Tape.plays_ask] at h
  obtain ⟨l, s, eq, lt, a, h⟩ := h
  obtain ⟨r, u, rfl, _, b, h⟩ := Tape.plays_ask.mp h
  obtain ⟨rfl, ack⟩ := Tape.plays_done.mp h
  exact ⟨⟨l, r, eq, Before.singleton_left.mp lt _ (mem_insert_self _ _), a, b, ack⟩⟩

theorem removed (d : Receiver z) : Nonempty (Removal d) := by
  have h := z.runs _ (receiver_mem d)
  rw [receiver_input d, client] at h
  obtain ⟨t, ht, least, ⟨trail⟩⟩ := Trail.of_dequeue h
  exact ⟨⟨t, ht, least, trail⟩⟩

noncomputable def send (e : Sender z) : Submission e := Classical.choice (submitted e)
noncomputable def take (d : Receiver z) : Removal d := Classical.choice (removed d)
noncomputable abbrev tries (d : Receiver z) := (take d).trail.tries
noncomputable abbrev probes (d : Receiver z) := (take d).trail.tail

theorem put_mem (e : Sender z) : (send e).put ∈ z.pos.times e.val := by
  rw [(send e).steps]
  exact mem_insert_self _ _

theorem cert_mem (e : Sender z) : (send e).cert ∈ z.pos.times e.val := by
  rw [(send e).steps]
  exact mem_insert_of_mem (mem_singleton_self _)

theorem cert_lt (e : Sender z) : (send e).cert < z.length :=
  live (sender_mem e) (cert_mem e)

theorem put_lt (e : Sender z) : (send e).put < z.length := (send e).lt.trans (cert_lt e)

theorem attempt_first {d : Receiver z} {a : Span} (h : a ∈ tries d) :
    a.1 ∈ z.pos.times d.val := (take d).trail.subset (left h)

theorem attempt_last {d : Receiver z} {a : Span} (h : a ∈ tries d) :
    a.2 ∈ z.pos.times d.val := (take d).trail.subset (right h)

theorem pairing {d : Receiver z} {a : Span} (h : a ∈ tries d) :
    Pairing z.tape a := (take d).trail.valid _ h

theorem attempt_lt {d : Receiver z} {a : Span} (h : a ∈ tries d) :
    a.2 < z.length := live (receiver_mem d) (attempt_last h)

theorem probe_sub (d : Receiver z) : probes d ⊆ z.pos.times d.val := (take d).trail.tail_sub

end Run
end CommonTwoQueueImpl.Queue
