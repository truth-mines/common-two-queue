module

public import CommonTwoQueueImpl.Log
public import CommonTwoQueueImpl.Substitution

/-!
# Decomposing actual log runs

Each walk is obtained from the program's physical transcript. In
particular its collect times, published values, visit levels and
returned value are constrained by that transcript.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Log

open Finset RAM

variable {n : ℕ} {M : Type} [DecidableEq M] {T : Strip n M} {s : Finset ℕ}
  {j : Job n} {x : M} {u : View n M}

/-- The reads in the n+2 collects need not be consecutive. -/
structure Observations (T : Strip n M) (s : Finset ℕ) (v : Samples n M) where
  read : Fin (n + 2) → Fin n → ℕ
  mem : ∀ a i, read a i ∈ s
  query : ∀ a i, T.query (read a i) = .read (.news i)
  reply : ∀ a i, T.reply (read a i) = v a i
  ord : ∀ a b, a < b → ∀ i j, read a i < read b j
  cover : ∀ t ∈ s, ∃ a i, read a i = t

omit [DecidableEq M] in
theorem observations {v : Samples n M} (h : T.Plays gather s v) :
    Nonempty (Observations T s v) := by
  obtain ⟨parts, hparts⟩ := h.scan
  choose t ht hc using fun a => (hparts a).collect
  refine ⟨⟨t, fun a i => parts.sub _ (ht a i).1, fun a i => (ht a i).2.1,
    fun a i => (ht a i).2.2, fun a b lt i j =>
      parts.ord _ _ lt _ (ht a i).1 _ (ht b j).1, ?_⟩⟩
  intro r hr
  obtain ⟨a, ha⟩ := parts.cover _ hr
  exact ⟨a, hc a _ ha⟩

structure Walk (T : Strip n M) (j : Job n) (x : M) (s : Finset ℕ) (u : View n M) where
  get : ℕ
  pub : ℕ
  save : ℕ
  put : ℕ
  samples : Samples n M
  scan : Finset ℕ
  rest : Finset ℕ
  shape : s = insert get (insert pub (scan ∪ insert save (insert put rest)))
  order : get < pub ∧ pub < save ∧ save < put
  middle : ∀ t ∈ scan, pub < t ∧ t < save
  start : T.query get = .read (.news j.1)
  issue : T.query pub = .write (.news j.1) (bulletin
    (insert (j, x) (T.reply get).1.now) (T.reply get).1.help)
  collect : Observations T scan samples
  store : T.query save = .write (.news j.1) (bulletin
    (insert (j, x) (T.reply get).1.now) (choose samples))
  publish : T.query put = .write (.level (choose samples).card) (installed (choose samples))
  tail : Tape.Descent T (visit (j, x)) (choose samples).card rest u ∅

theorem walk (h : T.Plays (append j x) s u) : Nonempty (Walk T j x s u) := by
  rw [append, Tape.plays_ask] at h
  obtain ⟨get, a, rfl, ga, qg, h⟩ := h
  obtain ⟨pub, b, rfl, pb, qp, h⟩ := Tape.plays_ask.mp h
  obtain ⟨scan, c, v, rfl, sc, obs, h⟩ := h.split
  obtain ⟨save, d, rfl, sd, qs, h⟩ := Tape.plays_ask.mp h
  obtain ⟨put, rest, rfl, _, qt, h⟩ := Tape.plays_ask.mp h
  obtain ⟨a⟩ := observations obs
  obtain ⟨b⟩ := h.down
  refine ⟨⟨get, pub, save, put, v, scan, rest, rfl, ?_, ?_, qg, qp, a, qs, qt, b⟩⟩
  · exact ⟨Before.singleton_left.mp ga _ (mem_insert_self _ _),
      Before.singleton_left.mp pb _ (mem_union_right _ (mem_insert_self _ _)),
      Before.singleton_left.mp sd _ (mem_insert_self _ _)⟩
  · intro t ht
    exact ⟨Before.singleton_left.mp pb _ (mem_union_left _ ht),
      sc _ ht _ (mem_insert_self _ _)⟩

structure Run (n : ℕ) (M : Type) [DecidableEq M] where
  work : Calls n M (View n M)
  pos : Placement work.jobs
  tape : Strip n M
  mem : RAM.Run pos.steps tape
  plays : work.Runs pos tape append

abbrev Visitor (z : Run n M) := { j : Job n // j ∈ z.work.jobs }

namespace Run

variable {z : Run n M} (i : Visitor z)

abbrev steps (i : Visitor z) := z.pos.times i.val
abbrev entry (i : Visitor z) : Entry n M := (i.val, z.work.input i.val)
abbrev pid (i : Visitor z) : Fin n := i.val.1
abbrev output (i : Visitor z) : View n M := z.work.output i.val

noncomputable def path (i : Visitor z) : Walk z.tape i.val (z.work.input i.val) (steps i) (output i) :=
  Classical.choice (walk (z.plays _ i.property))

noncomputable abbrev raw (i : Visitor z) : View n M := choose (path i).samples

theorem entry_injective : Function.Injective (entry (z := z)) :=
  fun _ _ e => Subtype.ext (Prod.mk.inj e).1

theorem active : steps i ⊆ z.pos.steps := z.pos.subset i.property

theorem owner {t : ℕ} (ht : t ∈ z.pos.steps) : ∃ j : Visitor z, t ∈ steps j := by
  obtain ⟨v, hv, h⟩ := z.pos.mem_steps.mp ht
  exact ⟨⟨v, hv⟩, h⟩

theorem one {i j : Visitor z} {t : ℕ} (hi : t ∈ steps i) (hj : t ∈ steps j) : i = j :=
  Subtype.ext (z.pos.unique i.property j.property hi hj)

theorem serial {i j : Visitor z} (ne : i ≠ j) (eq : pid i = pid j) :
    Before (steps i) (steps j) ∨ Before (steps j) (steps i) :=
  z.pos.serial _ i.property _ j.property (fun e => ne (Subtype.ext e)) eq

theorem get_mem : (path i).get ∈ steps i := by simp [(path i).shape]
theorem pub_mem : (path i).pub ∈ steps i := by simp [(path i).shape]
theorem save_mem : (path i).save ∈ steps i := by simp [(path i).shape]
theorem put_mem : (path i).put ∈ steps i := by simp [(path i).shape]
theorem scan_sub : (path i).scan ⊆ steps i := by
  intro t ht
  simp [(path i).shape, ht]

theorem rest_sub : (path i).rest ⊆ steps i := by
  intro t ht
  simp [(path i).shape, ht]

end Run
end CommonTwoQueueImpl.Log
