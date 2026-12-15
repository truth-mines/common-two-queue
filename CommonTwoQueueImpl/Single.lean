module

public import CommonTwoQueueImpl.Levels

/-!
# Each process visits a level at most once

This must be proved *before* using a bound of n participants in a
contest. Even if several visitors were to use the same mark register,
every report read would come from a visitor at that level. This weaker
fact suffices for proving the bound.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k l : ℕ}

noncomputable abbrev listed (b : Runner z k l) : Sheet n M := postings (turn b).replies

theorem read_mark (b : Runner z k l) (p : Fin n) :
    ((turn b).replies p).1 = (z.mem.state ((turn b).read p)).reg (.mark k l p) := by
  rw [← (turn b).reply p]
  exact read_eq z.mem (reads_mem b p) ((turn b).query p)

theorem listed_source {b : Runner z k l} {r : Report n M} (h : r ∈ listed b) :
    ∃ c : Runner z k l, report c.val = r := by
  obtain ⟨p, _, hm⟩ := mem_biUnion.mp h
  rw [read_mark] at hm
  rcases source z.mem (.mark k l p) ((turn b).read p) with e | ⟨t, ht, _, q⟩
  · rw [e] at hm
    exact False.elim (notMem_empty _ hm)
  · obtain ⟨c, _, _, e⟩ := mark_source ht q
    rw [e] at hm
    exact ⟨c, (mem_singleton.mp hm).symm⟩

theorem first_stage (a : Player z k) : (game a).loop.lo < n :=
  (game a).loop.strict (Fin.pos (pid a.val))

noncomputable abbrev finalist (a : Player z k) : Runner z k (game a).loop.lo :=
  ⟨a, le_rfl, first_stage a⟩

theorem winner_list (b : Runner z k l) {w : Sheet n M}
    (h : (game b.val).loop.out l = some w) : w = listed b ∧ w.card = l + 1 := by
  rcases (turn b).finish_cases with ⟨_, _, e⟩ | ⟨sz, t, _, _, e⟩
  · rw [e] at h; contradiction
  · replace e := h.symm.trans e
    split at e
    · contradiction
    · exact ⟨Option.some.inj e, (congrArg Finset.card (Option.some.inj e)).trans sz⟩

theorem result_report {a : Player z k} {r : Report n M} (h : r ∈ (game a).result) :
    ∃ p : Player z k, report p = r := by
  rcases (game a).loop.last with ⟨e, _⟩ | ⟨_, _, e⟩
  · rw [(winner_list (finalist a) e).1] at h
    obtain ⟨c, eq⟩ := listed_source h
    exact ⟨c.val, eq⟩
  · rw [e] at h
    exact False.elim (notMem_empty _ h)

noncomputable abbrev disclosed (a : Player z k) : Sheet n M := insert (report a) (game a).result
noncomputable abbrev base (a : Player z k) : View n M := lower (disclosed a)

theorem disclosure {a : Player z k} {r : Report n M} (h : r ∈ disclosed a) :
    ∃ p : Player z k, report p = r :=
  (mem_insert.mp h).elim (fun e => ⟨a, e.symm⟩) result_report

theorem base_sub (a : Player z k) : base a ⊆ layer z k := by
  intro e he
  obtain ⟨r, hr, h⟩ := mem_biUnion.mp he
  obtain ⟨p, rfl⟩ := disclosure hr
  exact seen_sub p h

theorem seen_in (a : Player z k) : seen a ⊆ base a :=
  fun _ h => mem_biUnion.mpr ⟨report a, mem_insert_self _ _, h⟩

theorem decision (a : Player z k) : (path a.val).tail.out k =
    if (k = 0 ∨ (base a).Nonempty) ∧ entry a.val ∉ base a then
      some (((base a) ∪ names (disclosed a)).erase (entry a.val)) else none :=
  (game a).decide

/-- A later call cannot go below the level installed by an earlier call. -/
theorem floor_after {i j : Visitor z} (lt : Before (steps i) (steps j)) :
    (raw i).card ≤ (path j).tail.lo := by
  by_contra! h
  obtain ⟨miss, less⟩ := raw_early lt
  let a : Player z (raw i).card := ⟨j, h.le, less⟩
  have sub : raw i ⊆ base a := (seen_after i a lt).symm.subset.trans (seen_in a)
  have has : (base a).Nonempty := ⟨entry i, sub (raw_entry i)⟩
  have out : entry j ∉ base a := fun e => miss (by simpa only [layer_eq] using base_sub a e)
  have no := (path j).tail.passed _ h less
  have d := decision a
  rw [ite_eq_left (And.intro (Or.inr has) out)] at d
  change (path j).tail.out _ = some _ at d
  rw [no] at d
  contradiction

theorem distinct : Function.Injective (fun a : Player z k => pid a.val) := by
  intro a b eq
  apply Subtype.ext
  by_contra ne
  rcases serial ne eq with lt | lt
  · exact a.property.2.not_ge ((floor_after lt).trans b.property.1)
  · exact b.property.2.not_ge ((floor_after lt).trans a.property.1)

theorem runner_distinct : Function.Injective (fun b : Runner z k l => pid b.val.val) :=
  fun _ _ e => Subtype.ext (distinct e)

end CommonTwoQueueImpl.Log.Run
