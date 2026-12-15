module

public import CommonTwoQueueImpl.LogTrace

/-!
# Physical steps inside the two descending loops
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {T : Strip n M} {s : Finset ℕ}
  {e : Entry n M} {r : Report n M} {k l : ℕ}

structure Game (T : Strip n M) (e : Entry n M) (k : ℕ) (s : Finset ℕ)
    (out : Option (View n M)) where
  read : ℕ
  play : Finset ℕ
  result : Sheet n M
  shape : s = insert read play
  query : T.query read = .read (.level k)
  loop : Tape.Descent T (stage k (e, (T.reply read).1.now)) n play result ∅
  decide : out = decideLevel e k (T.reply read).1.now result

theorem game_of_plays {out : Option (View n M)} (h : T.Plays (visit e k) s out) :
    Nonempty (Game T e k s out) := by
  obtain ⟨a, b, rfl, _, query, h⟩ := Tape.plays_ask.mp h
  obtain ⟨u, v, w, rfl, _, left, right⟩ := h.split
  obtain ⟨rfl, ho⟩ := Tape.plays_done.mp right
  rw [union_empty]
  obtain ⟨d⟩ := left.down
  exact ⟨⟨a, u, w, rfl, query, d, ho⟩⟩

structure Round (T : Strip n M) (r : Report n M) (k l : ℕ) (s : Finset ℕ)
    (out : Option (Sheet n M)) where
  write : ℕ
  read : Fin n → ℕ
  replies : Fin n → Reply n M
  tail : Finset ℕ
  covered : ∀ t ∈ s, t = write ∨ (∃ i, read i = t) ∨ t ∈ tail
  write_mem : write ∈ s
  reads_mem : ∀ i, read i ∈ s
  tail_sub : tail ⊆ s
  put : T.query write = .write (.mark k l r.1.1.1) (mark r)
  query : ∀ i, T.query (read i) = .read (.mark k l i)
  reply : ∀ i, T.reply (read i) = replies i
  after : ∀ i, write < read i
  final : T.Plays (finish k l (postings replies)) tail out

theorem round_of_plays {out : Option (Sheet n M)} (h : T.Plays (stage k r l) s out) :
    Nonempty (Round T r k l s out) := by
  obtain ⟨a, b, rfl, early, query, h⟩ := Tape.plays_ask.mp h
  obtain ⟨u, v, w, rfl, _, left, right⟩ := h.split
  obtain ⟨f, hf, hc⟩ := left.collect
  refine ⟨⟨a, f, w, v, ?_, mem_insert_self _ _, fun i =>
    mem_insert_of_mem (mem_union_left _ (hf i).1), ?_, query,
    fun i => (hf i).2.1, fun i => (hf i).2.2, fun i =>
    Before.singleton_left.mp early _ (mem_union_left _ (hf i).1), right⟩⟩
  · intro t ht
    rcases mem_insert.mp ht with eq | ht
    · exact .inl eq
    · exact .inr ((mem_union.mp ht).imp_left (hc t))
  · exact subset_union_right.trans (subset_insert _ _)

namespace Round

variable {o : Option (Sheet n M)} (d : Round T r k l s o)

theorem finish_cases :
    ((postings d.replies).card ≠ l + 1 ∧ d.tail = ∅ ∧ o = none) ∨
    ((postings d.replies).card = l + 1 ∧ ∃ t, d.tail = {t} ∧ T.query t = .test (k, l) ∧
      o = if (T.reply t).2 then none else some (postings d.replies)) := by
  have h := d.final
  unfold finish at h
  split at h
  · next eq =>
    obtain ⟨t, u, ht, _, q, done⟩ := Tape.plays_ask.mp h
    obtain ⟨rfl, e⟩ := Tape.plays_done.mp done
    exact .inr ⟨eq, t, ht, q, e⟩
  · next ne => exact .inl ⟨ne, Tape.plays_done.mp h⟩

theorem test {t : ℕ} (ht : t ∈ d.tail) :
    T.query t = .test (k, l) ∧ o = if (T.reply t).2 then none else some (postings d.replies) := by
  rcases d.finish_cases with ⟨_, e, _⟩ | ⟨_, u, e, q, f⟩
  · rw [e] at ht
    exact False.elim (notMem_empty _ ht)
  · rw [e, mem_singleton] at ht
    exact ht.symm ▸ And.intro q f

end Round

namespace Run

variable {z : Run n M}

/-- A visitor to the outer loop's level k. -/
abbrev Player (z : Run n M) (k : ℕ) :=
  { i : Visitor z // (path i).tail.lo ≤ k ∧ k < (raw i).card }

noncomputable def game (a : Player z k) :
    Game z.tape (entry a.val) k ((path a.val).tail.part k) ((path a.val).tail.out k) :=
  Classical.choice (game_of_plays ((path a.val).tail.plays k a.property.1 a.property.2))

noncomputable abbrev seen (a : Player z k) : View n M := (z.tape.reply (game a).read).1.now

noncomputable abbrev report (a : Player z k) : Report n M := (entry a.val, seen a)

/-- A visitor also reaching stage l at that level. -/
abbrev Runner (z : Run n M) (k l : ℕ) :=
  { a : Player z k // (game a).loop.lo ≤ l ∧ l < n }

noncomputable def turn (b : Runner z k l) :
    Round z.tape (report b.val) k l ((game b.val).loop.part l) ((game b.val).loop.out l) :=
  Classical.choice (round_of_plays ((game b.val).loop.plays l b.property.1 b.property.2))

theorem game_sub (a : Player z k) : (path a.val).tail.part k ⊆ (path a.val).rest :=
  (path a.val).tail.sub k a.property.1 a.property.2

theorem level_read (a : Player z k) : (game a).read ∈ (path a.val).rest :=
  game_sub a (by simp [(game a).shape])

theorem play_sub (a : Player z k) : (game a).play ⊆ steps a.val := by
  apply Subset.trans _ ((game_sub a).trans (rest_sub _))
  intro t ht
  simp [(game a).shape, ht]

theorem turn_sub (b : Runner z k l) : (game b.val).loop.part l ⊆ steps b.val.val :=
  ((game b.val).loop.sub l b.property.1 b.property.2).trans (play_sub _)

theorem write_mem (b : Runner z k l) : (turn b).write ∈ z.pos.steps :=
  active _ (turn_sub b (turn b).write_mem)

theorem reads_mem (b : Runner z k l) (i : Fin n) : (turn b).read i ∈ z.pos.steps :=
  active _ (turn_sub b ((turn b).reads_mem i))

theorem test_sub (b : Runner z k l) : (turn b).tail ⊆ z.pos.steps :=
  (turn b).tail_sub.trans ((turn_sub b).trans (active _))

end Run
end CommonTwoQueueImpl.Log
