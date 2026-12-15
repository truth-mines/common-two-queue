module

public import CommonTwoQueueImpl.Program

/-!
# Splitting a compiled call into library calls

The subcalls of a single invocation are numbered locally. They use
pairwise ordered, possibly nonconsecutive sets of physical step times.
After the library calls have been ordered, 'Plays.reindex' transports
the local transcript to the new timeline.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

variable {Q R A X Y : Type} {n : ℕ}

namespace Tape

/-- Renumbering within a single call, retaining its data and order. -/
theorem Plays.reindex {T U : Tape Q R} {p : Plan Q R A} {s : Finset ℕ} {a : A}
    (h : T.Plays p s a) (f : ℕ → ℕ)
    (lt : ∀ i ∈ s, ∀ j ∈ s, i < j → f i < f j)
    (same : ∀ i ∈ s, U.query (f i) = T.query i ∧ U.reply (f i) = T.reply i) :
    U.Plays p (s.image f) a := by
  induction h with
  | done =>
    rw [image_empty]
    exact .done
  | @ask i s k a hi h ih =>
    obtain ⟨q, r⟩ := same i (mem_insert_self _ _)
    have inc : s ⊆ insert i s := subset_insert _ _
    have rest := ih (fun x hx y hy => lt _ (inc hx) _ (inc hy))
      (fun x hx => same _ (inc hx))
    rw [image_insert, ← q]
    refine .ask ?_ (r.symm ▸ rest)
    rw [Before.singleton_left]
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    exact lt _ (mem_insert_self _ _) _ (inc ht) (Before.singleton_left.mp hi _ ht)

end Tape

structure Expansion (n : ℕ) (Q R : Type) where
  localTime : Finset ℕ
  tape : Tape Q R
  block : ℕ → Finset ℕ
  ordered : ∀ i ∈ localTime, ∀ j ∈ localTime, i < j → Before (block i) (block j)

namespace Expansion

variable (e : Expansion n Q R)

def span : Finset ℕ := e.localTime.biUnion e.block

def Runs (impl : Job n → Q → Plan X Y R) (T : Tape X Y) (j : Job n) : Prop :=
  ∀ i ∈ e.localTime, T.Plays (impl (j.child i) (e.tape.query i)) (e.block i) (e.tape.reply i)

theorem subset {i : ℕ} (hi : i ∈ e.localTime) : e.block i ⊆ e.span :=
  fun _ h => mem_biUnion.mpr ⟨_, hi, h⟩

private def extend (i : ℕ) (s : Finset ℕ) (q : Q) (r : R)
    (lo : ∀ t ∈ e.localTime, i < t) (ord : Before s e.span) : Expansion n Q R where
  localTime := insert i e.localTime
  tape := ⟨fun t => if t = i then q else e.tape.query t,
           fun t => if t = i then r else e.tape.reply t⟩
  block t := if t = i then s else e.block t
  ordered := by
    intro x hx y hy lt
    rw [mem_insert] at hx hy
    rcases hy with rfl | hy
    · rcases hx with rfl | hx
      · exact False.elim (lt_irrefl _ lt)
      · exact False.elim ((lo _ hx).not_ge lt.le)
    · rw [ite_eq_right (lo _ hy).ne']
      rcases hx with rfl | hx
      · rw [ite_eq_left rfl]
        exact ord.mono (Subset.refl _) (e.subset hy)
      · rw [ite_eq_right (lo _ hx).ne']
        exact e.ordered _ hx _ hy lt

private theorem extend_span (i : ℕ) (s : Finset ℕ) (q : Q) (r : R)
    (lo : ∀ t ∈ e.localTime, i < t) (ord : Before s e.span) :
    (e.extend i s q r lo ord).span = s ∪ e.span := by
  ext x
  simp only [span, extend, mem_biUnion, mem_insert, mem_union]
  constructor
  · rintro ⟨y, rfl | hy, hx⟩
    · exact .inl (by simpa using hx)
    · exact .inr ⟨y, hy, by simpa [(lo _ hy).ne'] using hx⟩
  · rintro (hx | ⟨y, hy, hx⟩)
    · exact ⟨_, .inl rfl, by simpa⟩
    · exact ⟨_, .inr hy, by simpa [(lo _ hy).ne']⟩

theorem extract [Inhabited Q] [Inhabited R] {impl : Job n → Q → Plan X Y R}
    {j : Job n} {T : Tape X Y} {p : Plan Q R A} {i : ℕ} {a : A} {s : Finset ℕ}
    (h : T.Plays (p.compile impl j i) s a) :
    ∃ d : Expansion n Q R, (∀ t ∈ d.localTime, i ≤ t) ∧ s = d.span ∧
      d.Runs impl T j ∧ d.tape.Plays p d.localTime a := by
  induction p generalizing i s with
  | done x =>
    rw [Plan.compile, Tape.plays_done] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨∅, ⟨default, default⟩, default, by simp⟩, by simp, ?_, ?_, .done⟩
    · simp [span]
    · simp [Runs]
  | ask q f ih =>
    rw [Plan.compile] at h
    obtain ⟨u, v, r, rfl, ord, left, right⟩ := h.split
    obtain ⟨d, lo, rfl, steps, pg⟩ := ih _ right
    let d' := d.extend i u q r lo ord
    refine ⟨d', ?_, (d.extend_span i u q r lo ord).symm, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · exact le_rfl
      · exact Nat.le_of_lt (lo _ ht)
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · simpa [d', extend] using left
      · simpa [d', extend, (show i < t from lo _ ht).ne'] using steps _ ht
    · have again : d'.tape.Plays (f r) d.localTime a := by
        simpa using pg.reindex (U := d'.tape) id (fun _ _ _ _ h => h)
          (fun t ht => by simp [d', extend, (show i < t from lo _ ht).ne'])
      refine Tape.plays_ask.mpr ⟨i, d.localTime, rfl, Before.singleton_left.mpr lo, ?_, ?_⟩
      · simp [d', extend]
      · simpa [d', extend] using again

end Expansion
end CommonTwoQueueImpl
