module

public import CommonTwoQueueImpl.Effective.Bits

/-!
# Framing a private word

Use big-endian numerals with one digit for zero. To delimit a field,
write its length in unary, a separator, then the field itself. The
private interface uses triples of such fields.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Frame

open Primrec

def digits (n : ℕ) : Bits := if n = 0 then [false] else n.bits.reverse

def value (x : Bits) : ℕ := x.reverse.foldr Nat.bit 0

theorem value_digits (n : ℕ) : value (digits n) = n := by
  have inv : ∀ k : ℕ, k.bits.foldr Nat.bit 0 = k := by
    intro k
    induction k using Nat.binaryRec' with
    | zero => rfl
    | bit b k nz ih => rw [Nat.bits_append_bit k b nz, List.foldr_cons, ih]
  by_cases e : n = 0
  · subst n; rfl
  · simp [value, digits, e, inv]

def field (x : Bits) : Bits := List.replicate x.length true ++ false :: x

def code (n : ℕ) := field (digits n)

def triple (a b c : Bits) := field a ++ (field b ++ (field c ++ []))

def extract (s : Bits) : Bits × Bits :=
  let n := (s.takeWhile id).length
  let body := s.drop (n + 1)
  (body.take n, body.drop n)

def fields (s : Bits) : Bits × Bits × Bits :=
  let a := extract s
  let b := extract a.2
  (a.1, b.1, (extract b.2).1)

theorem extract_field (x y : Bits) : extract (field x ++ y) = (x, y) := by
  have drop (n : ℕ) (u : Bits) :
      (List.replicate n true ++ false :: u).drop (n+1) = u := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  simp [extract, field, drop]

theorem fields_triple (a b c : Bits) : fields (triple a b c) = (a,b,c) := by
  simp only [fields, triple, extract_field]

attribute [local irreducible] Primrec

theorem digits_pr : Primrec digits :=
  ite (Primrec.eq.comp Primrec.id (const 0)) (const [false])
    (list_reverse.comp Effective.bits)

theorem value_pr : Primrec value := (Effective.number 0).comp list_reverse

theorem field_pr : Primrec field := by
  have h : Primrec (fun x : Bits => List.replicate x.length true) := by
    apply (list_map (@Primrec.id Bits _) (Primrec₂.const true)).of_eq
    intro x
    simp
  exact list_append.comp h (list_cons.comp (const false) Primrec.id)

theorem code_pr : Primrec code := field_pr.comp digits_pr

theorem triple_pr {X : Type} [Primcodable X] {a b c : X → Bits}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => triple (a x) (b x) (c x) :=
  list_append.comp (field_pr.comp ha) (list_append.comp (field_pr.comp hb)
    (list_append.comp (field_pr.comp hc) (const [])))

theorem extract_pr : Primrec extract := by
  have h : Primrec fun x : Bits => (x.takeWhile id).length :=
    list_length.comp (list_takeWhile Primrec.id)
  have g := list_drop.comp (succ.comp h) Primrec.id
  exact (list_take.comp h g).pair (list_drop.comp h g)

theorem fields_pr : Primrec fields := by
  have h := extract_pr.comp (snd.comp extract_pr)
  exact (fst.comp extract_pr).pair
    ((fst.comp h).pair (fst.comp (extract_pr.comp (snd.comp h))))

end CommonTwoQueueImpl.Frame
