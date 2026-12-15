module

public import CommonTwoQueueImpl.Single

/-!
# Winning a stage of a one-shot contest

There are at most l+1 visitors at stage l. If that number is reached,
the last writer can see all of them. A test must then occur and the
first tester wins. Thus at most l visitors can reach the next stage.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k l : ℕ}

noncomputable def roster (z : Run n M) (k l : ℕ) : Sheet n M :=
  univ.image fun b : Runner z k l => report b.val

theorem mem_roster {r : Report n M} : r ∈ roster z k l ↔
    ∃ b : Runner z k l, report b.val = r := by
  simp [roster]

theorem report_inj : Function.Injective (report (z := z) (k := k)) :=
  fun _ _ e => Subtype.ext (entry_injective (Prod.mk.inj e).1)

theorem roster_card : (roster z k l).card = Fintype.card (Runner z k l) := by
  unfold roster
  rw [card_image_of_injective _ (fun _ _ h => Subtype.ext (report_inj h)), card_univ]

theorem listed_sub (b : Runner z k l) : listed b ⊆ roster z k l :=
  fun _ h => mem_roster.mpr (listed_source h)

theorem last_writer (b : Runner z k l)
    (last : ∀ c : Runner z k l, (turn c).write ≤ (turn b).write) :
    listed b = roster z k l := by
  apply Subset.antisymm (listed_sub b)
  intro r hr
  obtain ⟨c, rfl⟩ := mem_roster.mp hr
  let p := pid c.val.val
  have t := (last c).trans_lt ((turn b).after p)
  have st : (z.mem.state ((turn b).read p)).reg (.mark k l p) = mark (report c.val) := by
    refine persistent z.mem (write_mem c) (turn c).put t ?_
    intro u hu _ _ v q
    obtain ⟨d, eq, _, m⟩ := mark_source hu q
    have same : c = d := runner_distinct eq
    exact m.trans (congrArg (fun x : Runner z k l => mark (report x.val)) same.symm)
  refine mem_biUnion.mpr ⟨p, mem_univ _, ?_⟩
  rw [read_mark, st]
  exact mem_singleton_self _

def Won (b : Runner z k l) : Prop := ∃ w, (game b.val).loop.out l = some w

theorem Won.stops {b : Runner z k l} (win : Won b) : (game b.val).loop.lo = l := by
  obtain ⟨w, hw⟩ := win
  rcases b.property.1.eq_or_lt with e | lt
  · exact e
  · rw [(game b.val).loop.passed _ lt b.property.2] at hw
    contradiction

theorem Won.first {b : Runner z k l} (win : Won b) :
    ∃ t ∈ (turn b).tail, ∀ u ∈ z.pos.steps, z.tape.query u = .test (k, l) → t ≤ u := by
  obtain ⟨w, hw⟩ := win
  rcases (turn b).finish_cases with ⟨_, _, e⟩ | ⟨_, t, e, q, eq⟩
  · rw [e] at hw; contradiction
  · have mem : t ∈ (turn b).tail := e.symm ▸ mem_singleton_self _
    have live := test_sub b mem
    refine ⟨t, mem, fun u hu qu => le_of_not_gt fun lt => ?_⟩
    have bit := (bit_iff z.mem (k, l) t).mpr ⟨u, hu, lt, qu⟩
    have set := (test_eq z.mem live q).1.trans bit
    cases hw.symm.trans (eq.trans (ite_eq_left set))

theorem Won.unique {b c : Runner z k l} (hb : Won b) (hc : Won c) : b = c := by
  obtain ⟨t, ht, lt⟩ := hb.first
  obtain ⟨u, hu, lu⟩ := hc.first
  have eq := le_antisymm (lt u (test_sub c hu) ((turn c).test hu).1)
    (lu t (test_sub b ht) ((turn b).test ht).1)
  subst u
  exact Subtype.ext (Subtype.ext (one (turn_sub b ((turn b).tail_sub ht))
    (turn_sub c ((turn c).tail_sub hu))))

private theorem winner (h : ∃ t ∈ z.pos.steps, z.tape.query t = .test (k, l)) :
    ∃ b : Runner z k l, Won b := by
  let tests := z.pos.steps.filter fun t => z.tape.query t = .test (k, l)
  have ne : tests.Nonempty := by
    obtain ⟨t, ht, q⟩ := h
    exact ⟨t, mem_filter.mpr ⟨ht, q⟩⟩
  let t := tests.min' ne
  obtain ⟨ht, q⟩ := mem_filter.mp (min'_mem _ ne)
  obtain ⟨b, hb⟩ := test_source ht q
  have clear : ¬(z.tape.reply t).2 = true := by
    rw [(test_eq z.mem ht q).1, bit_iff]
    rintro ⟨u, hu, lt, qu⟩
    exact lt.not_ge (min'_le _ _ (mem_filter.mpr ⟨hu, qu⟩))
  exact ⟨b, listed b, ((turn b).test hb).2.trans (ite_eq_right clear)⟩

theorem full (eq : Fintype.card (Runner z k l) = l + 1) :
    ∃ b : Runner z k l, Won b := by
  have ne : (univ : Finset (Runner z k l)).Nonempty :=
    card_pos.mp (by rw [card_univ, eq]; omega)
  obtain ⟨b, _, max⟩ := exists_max_image _ (fun a : Runner z k l => (turn a).write) ne
  have sz : (listed b).card = l + 1 := by
    rw [last_writer b (fun c => max c (mem_univ c)), roster_card, eq]
  rcases (turn b).finish_cases with ⟨h, _⟩ | ⟨_, t, e, q, _⟩
  · exact False.elim (h sz)
  · exact winner ⟨t, test_sub b (e.symm ▸ mem_singleton_self _), q⟩

end CommonTwoQueueImpl.Log.Run
