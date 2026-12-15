module

public import CommonTwoQueueImpl.Counter.Recursion

/-!
# Realizing functions of binary strings

The input loop accumulates the code of the reversed prefix in counter
zero. The output loop works through the code of the answer list. It
tests for zero at the head of the loop, restores the code after that
test, emits the first bit and replaces the list by its tail.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Counter

open Encodable

abbrev Word := List Bool

def decodeWord (n : ℕ) : Word := (decode n : Option Word).getD []

@[simp] theorem decodeWord_encode (w : Word) : decodeWord (encode w) = w := by
  simp [decodeWord]

theorem decodeWord_pr : Primrec decodeWord :=
  Primrec.option_getD.comp Primrec.decode (.const [])

def Unary (p : Cmd) (f : ℕ → ℕ) : Prop :=
  ∀ s, ∃ t, Run p s t ∧ Keeps s t 1 ∧ t.cell 1 = f (s.cell 0)

def Modify (p : Cmd) (f : ℕ → ℕ) : Prop :=
  ∀ s, ∃ t, Run p s t ∧ Keeps s t 0 ∧ t.cell 0 = f (s.cell 0)

theorem unary {f : ℕ → ℕ} (h : Primrec f) : ∃ p, Unary p f := by
  obtain ⟨p, hp⟩ := computes (h.comp (Primrec.vector_head (n := 0))) 1 (fun _ => 0)
    (fun _ => Nat.zero_lt_one)
  exact ⟨p, by simpa [Unary, read, List.Vector.head_ofFn] using hp⟩

theorem modify_of_prim {f : ℕ → ℕ} (h : Primrec f) : ∃ p, Modify p f := by
  obtain ⟨p, hp⟩ := unary h
  refine ⟨.seq p (move 1 0), fun s => ?_⟩
  obtain ⟨t, r, k, e⟩ := hp s
  refine ⟨_, .seq r (run_move t (by decide)), ?_, by rw [Store.get_set, e]⟩
  exact (k.mono (by decide)).trans ((Keeps.set _ _ (by decide)).trans (Keeps.set _ _ le_rfl))

def push (b : Bool) (x : ℕ) := encode (b :: decodeWord x)
def front (x : ℕ) := encode (decodeWord x).headI
def pop (x : ℕ) := encode (decodeWord x).tail

theorem input_code : ∃ p, ∀ s : Store, ∀ ys : Word, s.cell 0 = encode ys →
    ∃ t, Run p s t ∧ t.input = [] ∧ t.outRev = s.outRev ∧
      t.cell 0 = encode (s.input.reverse ++ ys) := by
  have h (b : Bool) : Primrec (push b) :=
    Primrec.encode.comp (Primrec.list_cons.comp (.const b) decodeWord_pr)
  choose op hop using fun b => modify_of_prim (h b)
  refine ⟨.scan op, fun s ys e => ?_⟩
  induction eq : s.input generalizing s ys with
  | nil => exact ⟨_, .eof eq, eq, rfl, e⟩
  | cons b bs ih =>
    obtain ⟨t, r, k, val⟩ := hop b s.drop
    change t.cell 0 = push b (s.cell 0) at val
    rw [e, push, decodeWord_encode] at val
    obtain ⟨u, r', fin, out, code⟩ := ih t (b :: ys) val (by simp [k.input, Store.drop, eq])
    exact ⟨_, .bit eq r r', fin, out.trans k.output, by simpa using code⟩

def outputStep (p q : Cmd) : Cmd :=
  .seq (.add 0) (.seq p (.seq (.branch 1 (.emit false) (.emit true)) q))

theorem output_code : ∃ p, ∀ s : Store, ∀ xs : Word, s.cell 0 = encode xs →
    ∃ t, Run p s t ∧ t.outRev = xs.reverse ++ s.outRev := by
  obtain ⟨p, hp⟩ := unary (show Primrec front from
    Primrec.encode.comp (Primrec.list_headI.comp decodeWord_pr))
  obtain ⟨q, hq⟩ := modify_of_prim (show Primrec pop from
    Primrec.encode.comp (Primrec.list_tail.comp decodeWord_pr))
  refine ⟨.loop 0 (outputStep p q), fun s xs e => ?_⟩
  induction xs generalizing s with
  | nil => exact ⟨_, .stop e, rfl⟩
  | cons b bs ih =>
    have nz : s.cell 0 ≠ 0 := by
      rw [e]
      exact fun he => List.cons_ne_nil b bs (encode_injective (a₁ := b :: bs) (a₂ := ([] : Word)) he)
    obtain ⟨u, a, k, v⟩ := hp ((s.dec 0).inc 0)
    have back : ((s.dec 0).inc 0).cell 0 = encode (b :: bs) := by
      simp only [Store.inc, Store.dec, Store.get_set]; omega
    rw [back, front, decodeWord_encode] at v
    have emit : Run (.branch 1 (.emit false) (.emit true)) u (u.send b) := by
      cases b
      · exact .zero v (.emit ..)
      · exact .pos (by rw [v]; exact Nat.one_ne_zero) (.emit ..)
    obtain ⟨t, r, k', val⟩ := hq (u.send b)
    have popval : t.cell 0 = encode bs := by
      change t.cell 0 = pop (u.cell 0) at val
      rwa [k.below 0 (by decide), back, pop, decodeWord_encode] at val
    obtain ⟨z, r', fin⟩ := ih t popval
    refine ⟨z, .more nz (.seq (.add ..) (.seq a (.seq emit r))) r', ?_⟩
    rw [fin, k'.output, Store.send]
    simp [k.output, Store.inc, Store.dec, Store.set]

def start (x : Word) : Store := ⟨fun _ => 0, x, []⟩

theorem realize {f : Word → Word} (h : Primrec f) :
    ∃ p, ∀ x, ∃ t, Run p (start x) t ∧ t.outRev.reverse = f x := by
  obtain ⟨p, hp⟩ := input_code
  obtain ⟨q, hq⟩ := modify_of_prim (Primrec.encode.comp
    (h.comp (Primrec.list_reverse.comp decodeWord_pr)))
  obtain ⟨r, hr⟩ := output_code
  refine ⟨.seq p (.seq q r), fun x => ?_⟩
  obtain ⟨s, a, _, out, code⟩ := hp (start x) [] rfl
  obtain ⟨t, b, k, eq⟩ := hq s
  have val : t.cell 0 = encode (f x) := by simpa [code, start] using eq
  obtain ⟨u, c, fin⟩ := hr t (f x) val
  exact ⟨u, .seq a (.seq b c), by simp [fin, k.output, out, start]⟩

end CommonTwoQueueImpl.Counter
