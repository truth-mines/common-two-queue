module

public import CommonTwoQueueImpl.Batches

/-!
# Relating the log and the proof board

The board remembers the hidden representative of each winner. The
protocol itself sees only the advertisements and whether a previous
test record exists. All actions project to the same visible state.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

open Finset

variable {n : ℕ} {v : Feed n} {b : Board n}

def Projects (b : Board n) (v : Feed n) : Prop := Probe.visible b = (v.ad, v.taken)

theorem Projects.ad (h : Projects b v) (x : ℕ) (p : Fin n) : b.ad x p = v.ad x p :=
  congrFun (congrFun (Prod.mk.inj h).1 x) p

theorem Projects.taken (h : Projects b v) (x : ℕ) : (b.owner x).isSome = v.taken x :=
  congrFun (Prod.mk.inj h).2 x

theorem Projects.advance_eq (h : Projects b v) (p : Fin n) (y : ℕ) (q : Probe) :
    advance p q v = (Probe.step p y b q).2 :=
  (Probe.independent ((v.board_visible p).trans h.symm) p 0 y q).1

theorem Projects.skip (h : Projects b v) (j : Job n) (m : Message n)
    (ad : ∀ x p, m.ad x p = ∅) (test : ∀ x, m ≠ .test x) :
    Projects b (insert (j, m) v) := by
  apply Prod.ext
  · funext x p
    change b.ad x p = Feed.ad _ x p
    rw [Feed.ad_insert, ad, empty_union, h.ad]
  · funext x
    change (b.owner x).isSome = Feed.taken _ x
    simp [Feed.taken_insert, test, h.taken]

theorem Projects.offer (h : Projects b v) (j : Job n) (x : ℕ) (i : Fin n) (u : Pool) :
    Projects (b.announce x i u) (insert (j, Message.offer x i u) v) := by
  apply Prod.ext
  · funext z p
    change (b.announce x i u).ad z p = Feed.ad _ z p
    rw [Feed.ad_insert]
    by_cases hz : z = x
    · subst z
      by_cases hp : p = i
      · subst p
        simp [Message.ad, Board.announce, h.ad, union_comm]
      · simp [Message.ad, Board.announce, hp, Ne.symm hp, h.ad]
    · simp [Message.ad, Board.announce, hz, Ne.symm hz, h.ad]
  · funext z
    change (b.owner z).isSome = Feed.taken _ z
    simp [Feed.taken_insert, h.taken]

theorem Projects.test (h : Projects b v) (j : Job n) (x : ℕ) (i : Fin n) (y : ℕ) :
    Projects (if (b.owner x).isSome then b else b.claim x i y)
      (insert (j, Message.test x) v) := by
  apply Prod.ext
  · funext z p
    change Board.ad _ z p = Feed.ad _ z p
    split <;> simp [Feed.ad_insert, Message.ad, Board.claim, h.ad]
  · funext z
    change (Board.owner _ z).isSome = Feed.taken _ z
    by_cases eq : z = x
    · subst z
      split <;> simp_all only [Feed.taken_insert, decide_true, Bool.true_or,
        Board.claim, ite_true, Option.isSome_some]
    · split <;> simp [Feed.taken_insert, Board.claim, eq, Ne.symm eq, h.taken]

theorem Projects.step (h : Projects b v) (j : Job n) (i : Fin n) (y : ℕ) (q : Probe) :
    Projects (Probe.step i y b q).1 (insert (j, instruction i q) v) := by
  rcases q with ⟨s, _ | _ | ⟨_ | k, p⟩⟩
  · exact h.offer j _ _ _
  · simp only [Probe.step, instruction, apply_ite Prod.fst]
    exact h.test j _ _ _
  · exact h.skip j .read (fun _ _ => rfl) (by simp)
  · exact h.skip j .read (fun _ _ => rfl) (by simp)

namespace Run

variable {z : Run n} {t : ℕ}

theorem init_projects (z : Run n) : Projects Board.init (z.feed 0) := by
  unfold feed
  rw [z.atomic.start]
  apply Prod.ext
  · funext x p
    change ∅ = Feed.ad _ x p
    simp [Feed.ad]
  · funext x
    change false = Feed.taken _ x
    simp [Feed.taken]

theorem other_query (ht : t < z.length) (h : Projects b (z.feed t))
    (other : ∀ w : Winner z, t ∉ probes w.val) : Projects b (z.feed (t + 1)) := by
  have none : ¬∃ d : Receiver z, t ∈ probes d := by
    rintro ⟨d, hd⟩
    by_cases ok : ∃ r, Award d r
    · exact other ⟨d, ok⟩ hd
    · exact notMem_empty _ ((absence ok).2.1.subset hd)
  have org := origin ht
  obtain ⟨j, _, step⟩ := z.atomic.step _ ht
  unfold feed
  rw [step]
  cases eq : z.tape.query t with
  | offer | test => rw [eq] at org; exact False.elim (none org)
  | _ => exact h.skip j _ (fun _ _ => rfl) (by simp)

end Run
end CommonTwoQueueImpl.Queue
