module

public import CommonTwoQueueImpl.Counter.Streams
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Sets

/-!
# Finite control

An instruction sees at most the zero test on one counter or the next
input symbol. The labels used in compilation are lists of residual
commands. A loop returns to its own label. The finite set of labels is
computed from the syntax alone, independently of any store.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

inductive Op (L : Type) where
  | halt
  | go (next : L)
  | add (i : ℕ) (next : L)
  | test (i : ℕ) (consume : Bool) (zero pos : L)
  | get (eof no yes : L)
  | put (b : Bool) (next : L)

variable {L K : Type}

def Op.map (f : L → K) : Op L → Op K
  | .halt => .halt
  | .go l => .go (f l)
  | .add i l => .add i (f l)
  | .test i b l k => .test i b (f l) (f k)
  | .get l k r => .get (f l) (f k) (f r)
  | .put b l => .put b (f l)

def Op.act (s : Store) : Op L → Option (L × Store)
  | .halt => none
  | .go l => some (l,s)
  | .add i l => some (l, s.inc i)
  | .test i dec l r =>
    if s.cell i = 0 then some (l, s) else some (r, if dec then s.dec i else s)
  | .get l k r =>
    match s.input with
    | [] => some (l, s)
    | b :: _ => some (if b then r else k, s.drop)
  | .put b l => some (l, s.send b)

inductive Outputs (c : L → Op L) (y : Word) : L → Store → Prop where
  | done {l} {s : Store} : c l = .halt → s.outRev.reverse = y → Outputs c y l s
  | more {l s k t} : (c l).act s = some (k,t) → Outputs c y k t → Outputs c y l s

/-- A deterministic finite instruction table computes the word function. -/
def Computed (f : Word → Word) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (l : L) (c : L → Op L),
    ∀ x, Outputs c (f x) l (start x)

abbrev Label := List Cmd

def instruction : Label → Op Label
  | [] => .halt
  | .skip :: k => .go k
  | .add i :: k => .add i k
  | .seq p q :: k => .go (p :: q :: k)
  | .loop i p :: k => .test i true k (p :: .loop i p :: k)
  | .branch i p q :: k => .test i false (p :: k) (q :: k)
  | .scan p :: k =>
    .get k (p false :: .scan p :: k) (p true :: .scan p :: k)
  | .emit b :: k => .put b k

open scoped Classical in
noncomputable def points : Cmd → Label → Finset Label
  | .skip, k => {.skip :: k}
  | .add i, k => {.add i :: k}
  | .seq p q, k => insert (.seq p q :: k) (points p (q :: k) ∪ points q k)
  | .loop i p, k => insert (.loop i p :: k) (points p (.loop i p :: k))
  | .branch i p q, k => insert (.branch i p q :: k) (points p k ∪ points q k)
  | .scan p, k => insert (.scan p :: k)
      (points (p false) (.scan p :: k) ∪ points (p true) (.scan p :: k))
  | .emit b, k => {.emit b :: k}

def Implements (c : L → Op L) (pc : Label → L) (p : Cmd) (k : Label) : Prop :=
  ∀ i ∈ points p k, c (pc i) = (instruction i).map pc

theorem Implements.entry {c : L → Op L} {pc : Label → L} {p : Cmd} {k : Label}
    (h : Implements c pc p k) :
    c (pc (p :: k)) = (instruction (p :: k)).map pc :=
  h _ (by cases p <;> simp [points])

theorem control {c : L → Op L} {pc : Label → L} {p : Cmd} {s t : Store}
    {y : Word} (r : Run p s t) (k : Label)
    (h : Implements c pc p k) (tail : Outputs c y (pc k) t) :
    Outputs c y (pc (p :: k)) s := by
  induction r generalizing k with
  | skip => exact .more (by rw [h.entry]; rfl) tail
  | add => exact .more (by rw [h.entry]; rfl) tail
  | seq _ _ ih ig =>
    refine .more (by rw [h.entry]; rfl) (ih _ ?_ (ig k ?_ tail))
    · exact fun i hi => h i (by simp [points, hi])
    · exact fun i hi => h i (by simp [points, hi])
  | stop e => exact .more (by rw [h.entry]; simp [instruction, Op.map, Op.act, e]) tail
  | more e _ _ ih ig =>
    refine .more ?_ (ih _ ?_ (ig k h tail))
    · rw [h.entry]; simp [instruction, Op.map, Op.act, e]
    · exact fun i hi => h i (by simp [points, hi])
  | zero e _ ih =>
    refine .more ?_ (ih k ?_ tail)
    · rw [h.entry]; simp [instruction, Op.map, Op.act, e]
    · exact fun i hi => h i (by simp [points, hi])
  | pos e _ ih =>
    refine .more ?_ (ih k ?_ tail)
    · rw [h.entry]; simp [instruction, Op.map, Op.act, e]
    · exact fun i hi => h i (by simp [points, hi])
  | eof e => exact .more (by rw [h.entry]; simp [instruction, Op.map, Op.act, e]) tail
  | @bit s t u p b bs e _ _ ih ig =>
    refine .more ?_ (ih _ ?_ (ig k h tail))
    · rw [h.entry]; cases b <;> simp [instruction, Op.map, Op.act, e]
    · intro i hi
      apply h i
      cases b <;> simp [points, hi]
  | emit => exact .more (by rw [h.entry]; rfl) tail

theorem computed {f : Word → Word} (h : Primrec f) : Computed f := by
  classical
  obtain ⟨p, hp⟩ := realize h
  let labels : Finset Label := insert [] (points p [])
  let pc : Label → labels := fun i =>
    if a : i ∈ labels then ⟨i, a⟩ else ⟨[], Finset.mem_insert_self ..⟩
  let c : labels → Op labels := fun i => (instruction i.val).map pc
  have at_label (i : Label) (hi : i ∈ labels) : c (pc i) = (instruction i).map pc := by
    simp [c, pc, hi]
  have ok : Implements c pc p [] :=
    fun i hi => at_label i (Finset.mem_insert_of_mem hi)
  refine ⟨labels, inferInstance, pc [p], c, fun x => ?_⟩
  obtain ⟨t, h, out⟩ := hp x
  exact control h [] ok (.done (at_label [] (Finset.mem_insert_self ..)) out)

end CommonTwoQueueImpl.Counter
