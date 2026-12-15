module

public import CommonTwoQueueImpl.Execution

/-!
# Recovering the source of each queue record

Every post comes from a two-step attempt and every certificate put by
an enqueuer comes from that enqueuer's earlier step. Only the probe
phase can advertise a pool or test an occurrence.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

open Finset

variable {n : ℕ}

private theorem probe_origin {T : Stream n} {p : Fin n} {s : Finset ℕ}
    {k : ℕ} {q : Probe} {y : Answer} (h : T.Plays (probe p k q) s y) :
    ∀ t ∈ s, ∃ q, T.query t = instruction p q := by
  induction k generalizing q s with
  | zero =>
    rw [probe, Tape.plays_done] at h
    simp [h.1]
  | succ k ih =>
    rw [probe, Tape.plays_ask] at h
    obtain ⟨a, r, rfl, _, e, h⟩ := h
    intro t ht
    rcases mem_insert.mp ht with rfl | hr
    · exact ⟨_, e⟩
    · split at h
      · obtain ⟨rfl, _⟩ := Tape.plays_done.mp h
        exact False.elim (notMem_empty _ hr)
      · exact ih h _ hr

namespace Run

variable {z : Run n} {t : ℕ}

theorem probe_query (d : Receiver z) (ht : t ∈ probes d) :
    ∃ q, z.tape.query t = instruction d.val.1 q := by
  rcases (take d).trail.outcome with ⟨_, e, _⟩ | ⟨_, _, _, _, _, h⟩
  · exact False.elim (notMem_empty _ (e.subset ht))
  · exact probe_origin h _ ht

def Origin (z : Run n) (t : ℕ) : Message n → Prop
  | .put x => ∃ e : Sender z, t = (send e).put ∧ x = name e
  | .certify i u => ∃ e : Sender z, t = (send e).cert ∧
      i = (z.state (send e).put).count ∧ u = insert (name e) (z.items (send e).put)
  | .enroll => ∃ d : Receiver z, ∃ a ∈ tries d, t = a.1
  | .post i g u => ∃ d : Receiver z, ∃ a ∈ tries d, t = a.2 ∧
      i = (z.state a.1).count ∧ g = (z.state a.1).guard ∧ u = z.items a.1
  | .offer _ _ _ | .test _ | .read => ∃ d : Receiver z, t ∈ probes d

theorem origin (ht : t < z.length) : z.Origin t (z.tape.query t) := by
  obtain ⟨j, hj, tj⟩ := owner ht
  by_cases e : z.work.input j = .dequeue
  · let d : Receiver z := ⟨j, mem_filter.mpr ⟨hj, e⟩⟩
    change t ∈ z.pos.times d.val at tj
    rw [(take d).trail.cover, mem_union, mem_points] at tj
    rcases tj with ⟨a, ha, rfl | rfl⟩ | hp
    · rw [(pairing ha).first]
      exact ⟨d, a, ha, rfl⟩
    · rw [(pairing ha).second, posting]
      exact ⟨d, a, ha, rfl, rfl, rfl, rfl⟩
    · obtain ⟨q, hq⟩ := probe_query d hp
      rw [hq]
      unfold instruction
      split <;> exact ⟨d, hp⟩
  · let a : Sender z := ⟨j, mem_filter.mpr ⟨hj, e⟩⟩
    change t ∈ z.pos.times a.val at tj
    rw [(send a).steps, mem_insert, mem_singleton] at tj
    rcases tj with rfl | rfl
    · rw [(send a).start]
      exact ⟨a, rfl, rfl⟩
    · rw [(send a).finish]
      exact ⟨a, rfl, rfl, rfl⟩

theorem post_source {i g : ℕ} {u : Pool} (ht : t < z.length)
    (q : z.tape.query t = .post i g u) :
    ∃ d : Receiver z, ∃ a ∈ tries d, t = a.2 ∧
      i = (z.state a.1).count ∧ g = (z.state a.1).guard ∧ u = z.items a.1 := by
  have h := origin ht
  rw [q] at h
  exact h

theorem attempt_unique {d e : Receiver z} {a b : Span}
    (ha : a ∈ tries d) (hb : b ∈ tries e) (eq : a.1 = b.1) : d = e ∧ a = b := by
  have same := z.pos.unique (receiver_mem d) (receiver_mem e)
    (attempt_first ha) (eq.symm ▸ attempt_first hb)
  obtain rfl := Subtype.ext same
  exact ⟨rfl, (take d).trail.first_inj ha hb eq⟩

theorem post_unique {d e : Receiver z} {a b : Span}
    (ha : a ∈ tries d) (hb : b ∈ tries e) (eq : a.2 = b.2) : d = e ∧ a = b := by
  have same := z.pos.unique (receiver_mem d) (receiver_mem e)
    (attempt_last ha) (eq.symm ▸ attempt_last hb)
  obtain rfl := Subtype.ext same
  exact ⟨rfl, (take d).trail.endpoint_inj ha hb eq⟩

end Run
end CommonTwoQueueImpl.Queue
