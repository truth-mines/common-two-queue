module

public import CommonTwoQueueImpl.Rounds

/-!
# Origins of all physical writes and tests

The alternatives are exhaustive for any interleaving. This excludes,
in particular, stray interference with a level by a process that did
not participate in its contest.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log.Run

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {z : Run n M} {k l t : ℕ}

def Origin (i : Visitor z) (t : ℕ) : Command n M → Prop
  | .read _ => True
  | .write (.news p) _ => p = pid i ∧ (t = (path i).pub ∨ t = (path i).save)
  | .write (.level k) _ => k = (raw i).card ∧ t = (path i).put
  | .write (.mark k l p) v => ∃ b : Runner z k l, b.val.val = i ∧
      p = pid i ∧ t = (turn b).write ∧ v = mark (report b.val)
  | .test (k, l) => ∃ b : Runner z k l, b.val.val = i ∧ t ∈ (turn b).tail

private theorem turn_origin (b : Runner z k l) (ht : t ∈ (game b.val).loop.part l) :
    Origin b.val.val t (z.tape.query t) := by
  rcases (turn b).covered t ht with rfl | ⟨p, rfl⟩ | ht
  · rw [(turn b).put]
    exact ⟨b, rfl, rfl, rfl, rfl⟩
  · simp only [(turn b).query p, Origin]
  · rw [((turn b).test ht).1]
    exact ⟨b, rfl, ht⟩

private theorem game_origin (a : Player z k) (ht : t ∈ (path a.val).tail.part k) :
    Origin a.val t (z.tape.query t) := by
  rw [(game a).shape, mem_insert] at ht
  rcases ht with rfl | ht
  · rw [(game a).query]
    trivial
  · obtain ⟨l, lo, hi, h⟩ := (game a).loop.cover t ht
    exact turn_origin (l := l) ⟨a, lo, hi⟩ h

theorem origin (i : Visitor z) (ht : t ∈ steps i) : Origin i t (z.tape.query t) := by
  rw [(path i).shape] at ht
  simp only [mem_insert, mem_union] at ht
  rcases ht with rfl | rfl | hs | rfl | rfl | ht
  · rw [(path i).start]
    trivial
  · rw [(path i).issue]
    exact ⟨rfl, .inl rfl⟩
  · obtain ⟨a, p, rfl⟩ := (path i).collect.cover _ hs
    rw [(path i).collect.query]
    trivial
  · rw [(path i).store]
    exact ⟨rfl, .inr rfl⟩
  · rw [(path i).publish]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, lo, hi, h⟩ := (path i).tail.cover t ht
    exact game_origin (k := k) ⟨i, lo, hi⟩ h

theorem news_source {p : Fin n} {v : Cell n M} (ht : t ∈ z.pos.steps)
    (q : z.tape.query t = .write (.news p) v) :
    ∃ i : Visitor z, p = pid i ∧ (t = (path i).pub ∨ t = (path i).save) := by
  obtain ⟨i, hi⟩ := owner ht
  have h := origin _ hi
  rw [q] at h
  exact ⟨i, h⟩

theorem level_source {v : Cell n M} (ht : t ∈ z.pos.steps)
    (q : z.tape.query t = .write (.level k) v) :
    ∃ i : Visitor z, k = (raw i).card ∧ t = (path i).put ∧ v = installed (raw i) := by
  obtain ⟨i, hi⟩ := owner ht
  have h := origin _ hi
  rw [q] at h
  obtain ⟨e, rfl⟩ := h
  rw [(path i).publish] at q
  exact ⟨i, e, rfl, (Op.write.inj q).2.symm⟩

theorem mark_source {p : Fin n} {v : Cell n M} (ht : t ∈ z.pos.steps)
    (q : z.tape.query t = .write (.mark k l p) v) :
    ∃ b : Runner z k l, p = pid b.val.val ∧ t = (turn b).write ∧
      v = mark (report b.val) := by
  obtain ⟨i, hi⟩ := owner ht
  have h := origin _ hi
  rw [q] at h
  obtain ⟨b, rfl, d⟩ := h
  exact ⟨b, d⟩

theorem test_source (ht : t ∈ z.pos.steps) (q : z.tape.query t = .test (k, l)) :
    ∃ b : Runner z k l, t ∈ (turn b).tail := by
  obtain ⟨i, hi⟩ := owner ht
  have h := origin _ hi
  rw [q] at h
  obtain ⟨b, _, d⟩ := h
  exact ⟨b, d⟩

end CommonTwoQueueImpl.Log.Run
