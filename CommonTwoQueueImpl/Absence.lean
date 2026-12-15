module

public import CommonTwoQueueImpl.Awards

/-!
# Locating empty returns

An exhausted call's post times form a set of distinct failed updates
inside its own span. The potential argument therefore supplies a cut
in that span at which the certified supply and removal counts coincide.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {d : Receiver z} {a : Span}

def During (z : Run n) (j : Job n) (t : ℕ) : Prop :=
  ∃ l ∈ z.pos.times j, ∃ u ∈ z.pos.times j, l ≤ t ∧ t ≤ u

theorem during_lt {j : Job n} {t : ℕ} (hj : j ∈ z.work.jobs) (h : z.During j t) :
    t < z.length := by
  obtain ⟨_, _, u, hu, _, le⟩ := h
  exact le.trans_lt (live hj hu)

theorem failed_post (ha : a ∈ tries d) (hg : grant z.tape a = none) :
    (z.window.state a.2).failures (z.window.event a.2) = 1 := by
  change (z.state a.2).failures (z.tape.query a.2).update = 1
  rw [(pairing ha).second, posting, Message.update, Ledger.failures]
  exact ite_eq_left hg

theorem absence (h : ¬∃ r, Award d r) : z.work.output d.val = .empty ∧
    probes d = ∅ ∧ ∃ t, z.During d.val t ∧ (z.state t).guard = (z.state t).limit := by
  rcases (take d).trail.outcome with ⟨ans, nil, budget, miss⟩ | ⟨a, ha, r, g, _⟩
  case inr => exact False.elim (h ⟨r, a, ha, g⟩)
  let s := z.pos.times d.val
  have ne : s.Nonempty := ⟨_, (take d).mem⟩
  let u := s.max' ne
  have mem : u ∈ z.pos.times d.val := s.max'_mem ne
  have last : ∀ t ∈ z.pos.times d.val, t ≤ u := fun t ht => s.le_max' t ht
  let p := (tries d).image Prod.snd
  have during : p ⊆ z.window.failed (take d).first (u + 1) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
    have hu := attempt_last ha
    exact (z.window.mem_failed).mpr ⟨⟨(take d).least _ hu, Nat.lt_succ_of_le (last _ hu)⟩,
      failed_post ha (miss _ ha)⟩
  have card : p.card = (tries d).card :=
    card_image_iff.mpr (take d).trail.endpoint_inj
  have many : (z.window.state (take d).first).waiting < p.card := by
    rw [card]
    exact budget.le
  obtain ⟨t, ht, _, sat⟩ := z.window.empty_witness (Nat.lt_succ_of_le ((take d).least _ mem))
    (live (receiver_mem d) mem) during many
  exact ⟨ans, nil, t, ⟨_, (take d).mem, _, mem, (mem_Ico.mp ht).1,
    Nat.le_of_lt_succ (mem_Ico.mp ht).2⟩, sat⟩

end CommonTwoQueueImpl.Queue.Run
