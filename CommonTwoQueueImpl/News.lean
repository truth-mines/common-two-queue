module

public import CommonTwoQueueImpl.Origin

/-!
# Cumulative announcements and helping fields

Between two calls by the same process, the first must have saved its
snapshot before the second can issue a new announcement. In a news
register the first store of a call changes only the occurrence set, the
second only the helping field. Both facts follow from single-writer
access and sequential invocation.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {p : Fin n} {t : ℕ}

abbrev news (z : Run n M) (p : Fin n) (t : ℕ) := (z.mem.state t).reg (.news p)

private theorem local_write (i : Visitor z) (v : Cell n M) (ht : t ∈ z.pos.steps)
    (a : (path i).get ≤ t) (b : t ≤ (path i).save)
    (q : z.tape.query t = .write (.news (pid i)) v) :
    t = (path i).pub ∨ t = (path i).save := by
  obtain ⟨j, e, h⟩ := news_source ht q
  by_cases same : i = j
  · exact same.symm ▸ h
  · have tj : t ∈ steps j := h.elim (fun f => f.symm ▸ pub_mem j) (fun f => f.symm ▸ save_mem j)
    rcases serial same e with l | r
    · exact False.elim (b.not_gt (l _ (save_mem i) t tj))
    · exact False.elim (a.not_gt (r t tj _ (get_mem i)))

theorem news_at_pub (i : Visitor z) :
    news z (pid i) (path i).pub = (z.tape.reply (path i).get).1 := by
  have a := (path i).order.1
  have b := (path i).order.2.1
  rw [RAM.read_eq z.mem (active i (get_mem i)) (path i).start]
  exact RAM.constant z.mem a.le fun _ ht l r v q =>
    (local_write i v ht l (r.trans b).le q).elim r.ne (r.trans b).ne

theorem news_pub (i : Visitor z) :
    news z (pid i) ((path i).pub + 1) =
      bulletin (insert (entry i) (news z (pid i) (path i).pub).now)
        (news z (pid i) (path i).pub).help := by
  rw [news_at_pub i]
  exact RAM.write_eq z.mem (active i (pub_mem i)) (path i).issue

theorem news_at_save (i : Visitor z) :
    news z (pid i) (path i).save = news z (pid i) ((path i).pub + 1) := by
  have a := (path i).order.1
  have b := (path i).order.2.1
  refine RAM.constant z.mem b fun t ht l r v q => ?_
  have lt : (path i).pub < t := l
  exact (local_write i v ht (a.trans lt).le r.le q).elim lt.ne' r.ne

theorem news_save (i : Visitor z) :
    news z (pid i) ((path i).save + 1) =
      bulletin (news z (pid i) (path i).save).now (raw i) := by
  rw [news_at_save, news_pub, news_at_pub]
  exact RAM.write_eq z.mem (active i (save_mem i)) (path i).store

theorem now_step (h : ∀ i : Visitor z, p = pid i → t ≠ (path i).pub) :
    (news z p (t + 1)).now = (news z p t).now := by
  by_cases w : ∃ v, t ∈ z.pos.steps ∧ z.tape.query t = .write (.news p) v
  · obtain ⟨v, ht, q⟩ := w
    obtain ⟨i, rfl, e⟩ := news_source ht q
    obtain rfl := e.resolve_left (h i rfl)
    rw [news_save]
    rfl
  · exact congrArg Cell.now (RAM.unchanged z.mem (fun ht v hv => w ⟨v, ht, hv⟩))

theorem help_step (h : ∀ i : Visitor z, p = pid i → t ≠ (path i).save) :
    (news z p (t + 1)).help = (news z p t).help := by
  by_cases w : ∃ v, t ∈ z.pos.steps ∧ z.tape.query t = .write (.news p) v
  · obtain ⟨v, ht, q⟩ := w
    obtain ⟨i, rfl, e⟩ := news_source ht q
    obtain rfl := e.resolve_right (h i rfl)
    rw [news_pub]
    rfl
  · exact congrArg Cell.help (RAM.unchanged z.mem (fun ht v hv => w ⟨v, ht, hv⟩))

theorem mem_news {e : Entry n M} :
    e ∈ (news z p t).now ↔ ∃ i : Visitor z, p = pid i ∧ (path i).pub < t ∧ entry i = e := by
  induction t with
  | zero =>
    simp [news, z.mem.initial, hardware]
    exact notMem_empty _
  | succ t ih =>
    by_cases w : ∃ i : Visitor z, p = pid i ∧ t = (path i).pub
    · obtain ⟨i, rfl, rfl⟩ := w
      rw [news_pub]
      change e ∈ insert (entry i) _ ↔ _
      rw [mem_insert, ih]
      constructor
      · rintro (rfl | ⟨j, h, lt, rfl⟩)
        · exact ⟨_, rfl, Nat.lt_succ_self _, rfl⟩
        · exact ⟨_, h, Nat.lt_succ_of_lt lt, rfl⟩
      · rintro ⟨j, q, lt, rfl⟩
        rcases (Nat.le_of_lt_succ lt).eq_or_lt with same | lt
        · have ji : j = i := one (pub_mem j) (same.symm ▸ pub_mem i)
          exact .inl (congrArg entry ji)
        · exact .inr ⟨_, q, lt, rfl⟩
    · rw [now_step (fun i e f => w ⟨i, e, f⟩), ih]
      constructor
      · rintro ⟨i, e, lt, rfl⟩
        exact ⟨i, e, Nat.lt_succ_of_lt lt, rfl⟩
      · rintro ⟨i, e, lt, rfl⟩
        exact ⟨i, e, lt_of_le_of_ne (Nat.le_of_lt_succ lt) (fun g => w ⟨_, e, g.symm⟩), rfl⟩

theorem news_mono {l u : ℕ} (a : l ≤ u) : (news z p l).now ⊆ (news z p u).now := by
  intro e he
  obtain ⟨i, q, lt, rfl⟩ := mem_news.mp he
  exact mem_news.mpr ⟨i, q, lt.trans_le a, rfl⟩

/-- Some completed scan of this process, at least as recent as i. -/
theorem helped {i : Visitor z} (ht : (path i).save < t) :
    ∃ j : Visitor z, pid i = pid j ∧ (path i).save ≤ (path j).save ∧ (path j).save < t ∧
      (news z (pid i) t).help = raw j := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨i, rfl, le_rfl, Nat.lt_succ_self _, by rw [news_save]; rfl⟩
  | succ t lt ih =>
    by_cases w : ∃ j : Visitor z, pid i = pid j ∧ t = (path j).save
    · obtain ⟨j, p, rfl⟩ := w
      refine ⟨j, p, Nat.le_of_lt lt, Nat.lt_succ_self _, ?_⟩
      rw [p, news_save]
      rfl
    · rw [help_step (fun j e f => w ⟨j, e, f⟩)]
      obtain ⟨j, p, lo, hi, e⟩ := ih
      exact ⟨j, p, lo, Nat.lt_succ_of_lt hi, e⟩

end CommonTwoQueueImpl.Log.Run
