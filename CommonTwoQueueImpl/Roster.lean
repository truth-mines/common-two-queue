module

public import CommonTwoQueueImpl.Contest

/-!
# Each one-shot result is an inclusive prefix

The stage of the winning test uniquely numbers a participant. Its
returned set is exactly the reports of participants with numbers at
most its own. In particular every visitor learns its own report, even
if the execution of the contest is highly interleaved.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k l : ℕ}

/-- Dropping one stage cannot increase participation. When the upper
stage is full, its winner cannot be among those dropping. -/
private theorem drop_one (lt : l + 1 < n)
    (bound : Fintype.card (Runner z k (l + 1)) ≤ l + 2) :
    Fintype.card (Runner z k l) ≤ l + 1 := by
  let f : Runner z k l → Runner z k (l + 1) := fun b =>
    ⟨b.val, Nat.le_succ_of_le b.property.1, lt⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun b : Runner z k (l + 1) => b.val) e)
  rcases bound.eq_or_lt with eq | less
  · obtain ⟨b, hb⟩ := full eq
    have miss : b ∉ Set.range f := by
      rintro ⟨c, rfl⟩
      have e : (game c.val).loop.lo = l + 1 := hb.stops
      exact (Nat.not_succ_le_self l) (e.ge.trans c.property.1)
    have h := Fintype.card_lt_of_injective_of_notMem f inj miss
    omega
  · exact (Fintype.card_le_of_injective f inj).trans (Nat.le_of_lt_succ less)

theorem bound (z : Run n M) (k l : ℕ) (lt : l < n) :
    Fintype.card (Runner z k l) ≤ l + 1 := by
  by_cases h : l + 1 < n
  · exact drop_one h (bound z k (l + 1) h)
  · have a := Fintype.card_le_of_injective _ (runner_distinct (z := z) (k := k) (l := l))
    rw [Fintype.card_fin] at a
    omega
termination_by n - l

theorem bottom (b : Runner z k 0) : Won b := by
  have le := bound z k 0 b.property.2
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro b)
  obtain ⟨c, hc⟩ := full (show Fintype.card (Runner z k 0) = 0 + 1 by omega)
  have size : (univ : Finset (Runner z k 0)).card ≤ 1 := by rw [card_univ]; exact le
  have eq := card_le_one.mp size b (mem_univ _) c (mem_univ _)
  exact eq.symm ▸ hc

noncomputable abbrev ticket (a : Player z k) := (game a).loop.lo

theorem finishes (a : Player z k) :
    (game a).loop.out (ticket a) = some (game a).result := by
  rcases (game a).loop.last with ⟨e, _⟩ | ⟨zero, fail, _⟩
  · exact e
  · let b : Runner z k 0 := ⟨a, zero.le, Fin.pos (pid a.val)⟩
    obtain ⟨w, hw⟩ := bottom b
    change (game a).loop.out 0 = some w at hw
    rw [zero, hw] at fail
    contradiction

theorem ticket_injective : Function.Injective (ticket (z := z) (k := k)) := by
  intro a b eq
  let c : Runner z k (ticket a) := ⟨b, eq.ge, first_stage a⟩
  have win : Won c := ⟨_, eq.symm ▸ finishes b⟩
  have same := Won.unique (b := finalist a) ⟨_, finishes a⟩ win
  exact congrArg Subtype.val same

theorem exact_result (a : Player z k) : (game a).result = roster z k (ticket a) := by
  obtain ⟨e, sz⟩ := winner_list (finalist a) (finishes a)
  have sub : (game a).result ⊆ roster z k (ticket a) :=
    e.subset.trans (listed_sub (finalist a))
  apply eq_of_subset_of_card_le sub
  rw [sz, roster_card]
  exact bound _ _ _ (first_stage a)

theorem member_iff (a : Player z k) (r : Report n M) :
    r ∈ (game a).result ↔ ∃ b : Player z k, ticket b ≤ ticket a ∧ report b = r := by
  rw [exact_result, mem_roster]
  constructor
  · rintro ⟨c, e⟩
    exact ⟨c.val, c.property.1, e⟩
  · rintro ⟨b, le, e⟩
    exact ⟨⟨b, le, first_stage a⟩, e⟩

theorem disclosed_iff (a : Player z k) (r : Report n M) :
    r ∈ disclosed a ↔ ∃ b : Player z k, ticket b ≤ ticket a ∧ report b = r := by
  have self : report a ∈ (game a).result := (member_iff _ _).mpr ⟨a, le_rfl, rfl⟩
  rw [disclosed, insert_eq_of_mem self, member_iff]

theorem disclosed_sub {a b : Player z k} (h : ticket a ≤ ticket b) :
    disclosed a ⊆ disclosed b := by
  intro r hr
  obtain ⟨c, ca, e⟩ := (disclosed_iff _ _).mp hr
  exact (disclosed_iff _ _).mpr ⟨c, ca.trans h, e⟩

end CommonTwoQueueImpl.Log.Run
