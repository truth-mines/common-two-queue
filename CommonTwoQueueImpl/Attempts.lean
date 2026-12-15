module

public import CommonTwoQueueImpl.Client

/-!
# Decomposing a dequeue

Every attempt consists of two steps in the caller's transcript. The
first is an enrollment and the second submits a bid computed solely
from the first response. Either every attempt failed and the budget
was exhausted, or exactly one bid was granted and a probe followed.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue

open Finset

abbrev Span := ℕ × ℕ
abbrev Attempts := Finset Span

variable {n : ℕ} {T : Stream n} {s : Finset ℕ} {p : Fin n} {y : Answer}

def points (a : Attempts) : Finset ℕ := a.biUnion fun t => {t.1, t.2}

theorem mem_points {a : Attempts} {t : ℕ} :
    t ∈ points a ↔ ∃ z ∈ a, t = z.1 ∨ t = z.2 := by simp [points]

theorem left {a : Attempts} {z : Span} (h : z ∈ a) : z.1 ∈ points a :=
  mem_points.mpr ⟨z, h, .inl rfl⟩

theorem right {a : Attempts} {z : Span} (h : z ∈ a) : z.2 ∈ points a :=
  mem_points.mpr ⟨z, h, .inr rfl⟩

theorem points_insert (z : Span) (a : Attempts) :
    points (insert z a) = insert z.1 (insert z.2 (points a)) := by simp [points]

structure Pairing (T : Stream n) (z : Span) : Prop where
  lt : z.1 < z.2
  first : T.query z.1 = .enroll
  second : T.query z.2 = posting (T.reply z.1)

def grant (T : Stream n) (z : Span) := issue (T.reply z.1) (T.reply z.2)
def pools (T : Stream n) (z : Span) := available (T.reply z.1) (T.reply z.2)

structure Trail (T : Stream n) (p : Fin n) (s : Finset ℕ) (y : Answer) (budget : ℕ) where
  tries : Attempts
  tail : Finset ℕ
  cover : s = points tries ∪ tail
  earlier : Before (points tries) tail
  valid : ∀ a ∈ tries, Pairing T a
  separated : ∀ a ∈ tries, ∀ b ∈ tries, a ≠ b → a.2 < b.1 ∨ b.2 < a.1
  outcome :
    (y = .empty ∧ tail = ∅ ∧ budget = tries.card ∧ ∀ a ∈ tries, grant T a = none) ∨
    (∃ a ∈ tries, ∃ r, grant T a = some r ∧
      (∀ b ∈ tries, b ≠ a → grant T b = none) ∧ T.Plays (remove p (pools T a) r) tail y)

namespace Trail

variable {budget : ℕ} {a : Span}

def nil (T : Stream n) (p : Fin n) : Trail T p ∅ .empty 0 :=
  ⟨∅, ∅, by simp [points], Before.empty_right _, by simp, by simp, .inl (by simp)⟩

theorem subset (d : Trail T p s y budget) : points d.tries ⊆ s := by
  intro t ht
  rw [d.cover]
  exact mem_union_left _ ht

theorem tail_sub (d : Trail T p s y budget) : d.tail ⊆ s := by
  intro t ht
  rw [d.cover]
  exact mem_union_right _ ht

theorem endpoint_inj (d : Trail T p s y budget) :
    Set.InjOn Prod.snd (↑d.tries : Set Span) := by
  intro u hu v hv e
  have lu := (d.valid _ hu).lt
  have lv := (d.valid _ hv).lt
  by_contra ne
  rcases d.separated _ hu _ hv ne with f | f <;> omega

theorem first_inj (d : Trail T p s y budget) :
    Set.InjOn Prod.fst (↑d.tries : Set Span) := by
  intro u hu v hv e
  have lu := (d.valid _ hu).lt
  have lv := (d.valid _ hv).lt
  by_contra ne
  rcases d.separated _ hu _ hv ne with f | f <;> omega

private theorem success {r : ℕ} (h : Pairing T a) (ord : Before {a.2} s)
    (win : grant T a = some r) (run : T.Plays (remove p (pools T a) r) s y) :
    Nonempty (Trail T p (insert a.1 (insert a.2 s)) y (budget + 1)) := by
  refine ⟨⟨{a}, s, by simp [points], ?_, by simpa, by simp,
    .inr ⟨a, mem_singleton_self _, r, win, ?_, run⟩⟩⟩
  · intro t ht u hu
    have lt := Before.singleton_left.mp ord u hu
    simp [points] at ht
    rcases ht with rfl | rfl
    · exact h.lt.trans lt
    · exact lt
  · simp

private theorem prepend (h : Pairing T a) (ord : Before {a.2} s) (miss : grant T a = none)
    (d : Trail T p s y budget) :
    Nonempty (Trail T p (insert a.1 (insert a.2 s)) y (budget + 1)) := by
  have smaller : ∀ b ∈ d.tries, a.2 < b.1 :=
    fun b hb => Before.singleton_left.mp ord _ (d.subset (left hb))
  have fresh : a ∉ d.tries := fun ha => h.lt.not_gt (smaller _ ha)
  refine ⟨⟨insert a d.tries, d.tail, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [points_insert, insert_union]
    exact congrArg (fun u => insert a.1 (insert a.2 u)) d.cover
  · intro t ht u hu
    have lt := Before.singleton_left.mp ord u (d.tail_sub hu)
    rw [points_insert, mem_insert, mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · exact h.lt.trans lt
    · exact lt
    · exact d.earlier _ ht _ hu
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact h
    · exact d.valid _ hb
  · intro b hb c hc ne
    rcases mem_insert.mp hb with rfl | hb'
    · exact .inl (smaller _ ((mem_insert.mp hc).resolve_left ne.symm))
    rcases mem_insert.mp hc with rfl | hc
    · exact .inr (smaller _ hb')
    · exact d.separated _ hb' _ hc ne
  · rcases d.outcome with ⟨eq, e, c, f⟩ | ⟨b, hb, r, g, f, u⟩
    · refine .inl ⟨eq, e, by rw [card_insert_of_notMem fresh]; exact congrArg Nat.succ c, fun z hz => ?_⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact miss
      · exact f _ hz
    · refine .inr ⟨_, mem_insert_of_mem hb, r, g, fun z hz ne => ?_, u⟩
      rcases mem_insert.mp hz with rfl | hz
      · exact miss
      · exact f _ hz ne

private theorem extend (h : Pairing T a) (ord : Before {a.2} s)
    (run : T.Plays (resolve p (T.reply a.1) (T.reply a.2) (retries p budget)) s y)
    (next : T.Plays (retries p budget) s y → Nonempty (Trail T p s y budget)) :
    Nonempty (Trail T p (insert a.1 (insert a.2 s)) y (budget + 1)) := by
  unfold resolve at run
  cases eq : issue (T.reply a.1) (T.reply a.2) with
  | none =>
    rw [eq] at run
    exact prepend h ord eq (Classical.choice (next run))
  | some r =>
    rw [eq] at run
    exact success h ord eq run

theorem of_retries (h : T.Plays (retries p budget) s y) : Nonempty (Trail T p s y budget) := by
  induction budget generalizing s with
  | zero =>
    rw [retries, Tape.plays_done] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨nil T p⟩
  | succ k ih =>
    rw [retries, Tape.plays_ask] at h
    obtain ⟨l, u, rfl, lt, e, h⟩ := h
    obtain ⟨r, v, rfl, ord, b, run⟩ := Tape.plays_ask.mp h
    exact extend (a := (l, r)) ⟨Before.singleton_left.mp lt _ (mem_insert_self _ _), e, b⟩
      ord run ih

theorem of_dequeue (h : T.Plays (dequeue p) s y) :
    ∃ l ∈ s, (∀ t ∈ s, l ≤ t) ∧ Nonempty (Trail T p s y ((T.reply l).ledger.waiting + 1)) := by
  obtain ⟨l, u, rfl, lt, e, h⟩ := Tape.plays_ask.mp h
  have least : ∀ t ∈ insert l u, l ≤ t := fun t ht =>
    (mem_insert.mp ht).elim (fun h => h.ge) (fun h => (Before.singleton_left.mp lt _ h).le)
  refine ⟨l, mem_insert_self _ _, least, ?_⟩
  obtain ⟨r, v, rfl, ord, b, run⟩ := Tape.plays_ask.mp h
  exact extend (a := (l, r)) ⟨Before.singleton_left.mp lt _ (mem_insert_self _ _), e, b⟩
    ord run of_retries

end Trail
end CommonTwoQueueImpl.Queue
