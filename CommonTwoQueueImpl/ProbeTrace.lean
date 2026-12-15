module

public import CommonTwoQueueImpl.Visibility

/-!
# Simulation of one probe against the shared log

A suffix of a winning call is either still probing with a decreasing
bound or has already claimed an occurrence. All other calls can
preserve their own assertions through this step.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset

variable {n : ℕ} {z : Run n} {t : ℕ} {w : Winner z} {b c : Board n} {s : Finset ℕ}

def Chosen (w : Winner z) (b : Board n) (x : ℕ) : Prop :=
  b.won x (mine w) ∧ x ∈ z.batch (mine w) ∧ z.work.output w.val.val = .item (payload x)

def Progress (w : Winner z) (b : Board n) (s : Finset ℕ) : Prop :=
  (s = ∅ ∧ ∃ x, Chosen w b x) ∨ ∃ k q,
    Probe.Valid z.batch b w.val.val.1 (mine w) q ∧
    Probe.cost n (z.batch (mine w)).card q < k ∧
    z.tape.Plays (probe w.val.val.1 k q) s (z.work.output w.val.val)

theorem initial (w : Winner z) : Progress w Board.init (probes w.val) := by
  obtain ⟨t, ht, lt, h⟩ := probe_start w
  exact .inr ⟨_, Probe.start (z.views t) (number w),
    ⟨start_search w ht lt _, by simp [Board.pending, Board.won, Board.init], trivial⟩,
    start_cost w ht lt, h⟩

theorem Progress.extend (h : Progress w b s) (ex : c.Extends b)
    (keep : b.pending (mine w) → c.pending (mine w)) : Progress w c s := by
  rcases h with ⟨nil, x, won, val⟩ | ⟨k, q, v, cost, plays⟩
  · exact .inl ⟨nil, x, ex.won won, val⟩
  · exact .inr ⟨k, q, v.extend ex (keep v.awaiting), cost, plays⟩

theorem Progress.finish (h : Progress w b ∅) : ∃ x, Chosen w b x := by
  rcases h with ⟨_, ok⟩ | ⟨_ | k, q, _, cost, plays⟩
  · exact ok
  · omega
  · rw [probe, Tape.plays_ask] at plays
    obtain ⟨_, _, eq, _⟩ := plays
    exact False.elim (notMem_empty _ (eq.symm.subset (mem_insert_self _ _)))

private theorem next_ask {q : Message n} {f : Feed n → Client n Answer} {a : Answer}
    (lt : Before {t} s) (p : z.tape.Plays (.ask q f) (insert t s) a) :
    z.tape.query t = q ∧ z.tape.Plays (f (z.feed t)) s a := by
  obtain ⟨u, v, eq, ord, e, y⟩ := Tape.plays_ask.mp p
  have same : t = u := by
    by_contra ne
    have hu := mem_insert.mp (eq.symm.subset (mem_insert_self _ _))
    have ht := mem_insert.mp (eq.subset (mem_insert_self _ _))
    exact (Before.singleton_left.mp ord _ (ht.resolve_left ne)).not_gt
      (Before.singleton_left.mp lt _ (hu.resolve_left (Ne.symm ne)))
  subst u
  have he := congrArg (fun r : Finset ℕ => r.erase t) eq
  have a : t ∉ s := fun ht => lt_irrefl _ (Before.singleton_left.mp lt _ ht)
  have d : t ∉ v := fun ht => lt_irrefl _ (Before.singleton_left.mp ord _ ht)
  simp only [erase_insert a, erase_insert d] at he
  subst v
  exact ⟨e, y⟩

theorem Progress.step (h : Progress w b (insert t s)) (lt : Before {t} s) (ht : t < z.length)
    (v : b.Valid z.batch) (pr : Projects b (z.feed t)) :
    ∃ c : Board n, c.Valid z.batch ∧ c.Extends b ∧
      (∀ y, y ≠ mine w → b.pending y → c.pending y) ∧
      Projects c (z.feed (t + 1)) ∧ Progress w c s := by
  rcases h with ⟨nil, _⟩ | ⟨_ | k, q, ready, cost, plays⟩
  · simp at nil
  · omega
  rw [probe] at plays
  obtain ⟨query, rest⟩ := next_ask lt plays
  rw [pr.advance_eq _ (mine w)] at rest
  have post := Probe.step_post z.consistent v ready
  have vis : Projects (Probe.step w.val.val.1 (mine w) b q).1 (z.feed (t + 1)) := by
    obtain ⟨j, _, step⟩ := z.atomic.step _ ht
    unfold feed
    rw [step, query]
    exact pr.step j _ _ _
  generalize Probe.step w.val.val.1 (mine w) b q = o at post rest vis
  obtain ⟨ok, ex, keep, tail⟩ := post
  refine ⟨_, ok, ex, keep, vis, ?_⟩
  rcases o with ⟨c, x | q'⟩
  · obtain ⟨mem, won⟩ := tail
    obtain ⟨nil, ans⟩ := Tape.plays_done.mp rest
    exact .inl ⟨nil, x, won, mem, ans⟩
  · obtain ⟨next, less⟩ := tail
    exact .inr ⟨k, q', next, less.trans_le (Nat.le_of_lt_succ cost), rest⟩

end CommonTwoQueueImpl.Queue.Run
