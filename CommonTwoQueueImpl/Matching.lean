module

public import CommonTwoQueueImpl.ProbeTrace

/-!
# Concurrent assignment of occurrences

Induct over the whole tape with one common board. At each cut keep
all future probes in the invariant, including calls whose numbers have
not yet been issued. Their proof-only starting states depend on the
completed trace. No implementation step reads those states.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {t : ℕ} {w v : Winner z}

noncomputable def remaining (w : Winner z) (t : ℕ) :=
  (probes w.val).filter fun s => t ≤ s

theorem remaining_next (ht : t ∈ probes w.val) :
    remaining w t = insert t (remaining w (t + 1)) ∧ Before {t} (remaining w (t + 1)) := by
  constructor
  · ext s
    simp only [remaining, mem_insert, mem_filter]
    by_cases h : s = t
    · subst s; simp [ht]
    · simp [h, show t + 1 ≤ s ↔ t ≤ s by omega]
  · exact Before.singleton_left.mpr fun _ h => (mem_filter.mp h).2

theorem remaining_same (ht : t ∉ probes w.val) :
    remaining w (t + 1) = remaining w t := by
  ext s
  simp only [remaining, mem_filter]
  by_cases h : s = t
  · subst s; simp [ht]
  · simp [show t + 1 ≤ s ↔ t ≤ s by omega]

theorem probe_unique (h : t ∈ probes w.val) (g : t ∈ probes v.val) : w = v :=
  Subtype.ext (Subtype.ext (z.pos.unique (receiver_mem w.val) (receiver_mem v.val)
    (probe_sub _ h) (probe_sub _ g)))

theorem simulate (ht : t ≤ z.length) :
    ∃ b : Board n, b.Valid z.batch ∧ Projects b (z.feed t) ∧
      ∀ w : Winner z, Progress w b (remaining w t) := by
  induction t with
  | zero =>
    refine ⟨Board.init, Board.init_valid, init_projects z, fun w => ?_⟩
    simpa [remaining] using initial w
  | succ t ih =>
    obtain ⟨b, valid, pr, all⟩ := ih (by omega)
    by_cases hit : ∃ w : Winner z, t ∈ probes w.val
    · obtain ⟨w, hw⟩ := hit
      obtain ⟨eq, lt⟩ := remaining_next hw
      have curr := all w
      rw [eq] at curr
      obtain ⟨c, ok, ex, keep, vis, new⟩ := curr.step lt ht valid pr
      refine ⟨c, ok, vis, fun v => ?_⟩
      by_cases e : v = w
      · subst v; exact new
      rw [remaining_same (show t ∉ probes v.val from fun h => e (probe_unique h hw))]
      exact (all v).extend ex (keep _ fun f => e (mine_inj f))
    · have none : ∀ w : Winner z, t ∉ probes w.val := fun w h => hit ⟨w, h⟩
      refine ⟨b, valid, other_query ht pr none, fun w => ?_⟩
      rw [remaining_same (none w)]
      exact all w

theorem final_board (z : Run n) :
    ∃ b : Board n, ∀ w : Winner z, ∃ x, Chosen w b x := by
  obtain ⟨b, _, _, all⟩ := simulate (z := z) le_rfl
  refine ⟨b, fun w => ?_⟩
  have eq : remaining w z.length = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    obtain ⟨h, le⟩ := mem_filter.mp ht
    exact (live (receiver_mem w.val) (probe_sub _ h)).not_ge le
  exact Progress.finish (eq ▸ all w)

theorem Chosen.sender {b : Board n} {x : ℕ} (h : Chosen w b x) :
    ∃ e : Sender z, b.won (name e) (mine w) ∧ activation e = activation (rep w) ∧
      z.work.output w.val.val = .item (value e) := by
  obtain ⟨win, mem, ans⟩ := h
  rw [mine, batch_name] at mem
  obtain ⟨e, rfl, eq⟩ := sender_of_band (activation_spec (rep w)).live mem
  exact ⟨e, win, eq, by simpa only [name, payload_occurrence] using ans⟩

theorem matching (z : Run n) : ∃ f : Winner z → Sender z, Function.Injective f ∧
    ∀ w, activation (f w) = activation (rep w) ∧
      z.work.output w.val.val = .item (value (f w)) := by
  obtain ⟨b, found⟩ := final_board z
  choose x hx using found
  choose f won props using fun w => (hx w).sender
  refine ⟨f, fun i j eq => ?_, props⟩
  obtain ⟨p, hi⟩ := won i
  obtain ⟨q, hj⟩ := won j
  rw [eq, hj] at hi
  exact mine_inj (Prod.mk.inj (Option.some.inj hi.symm)).2

end CommonTwoQueueImpl.Queue.Run
