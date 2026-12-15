module

public import CommonTwoQueueImpl.Effective.Private
public import CommonTwoQueueImpl.Effective.Interface

/-!
# Compiling the driver to a single-word controller

All decoding and instruction formatting are effective on arbitrary
words. On reachable words the four clauses below relate the actual
private inputs to the abstract transcript one action at a time.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Frame

open Effective Primrec

variable {n : ℕ}

abbrev Output := Unit ⊕ Option Bits
abbrev Operation := ℕ ⊕ (ℕ × Bits) ⊕ ℕ

def parse (x : Bits) : Option Bits := bif x.tail.headI then none else some x.tail.tail

theorem parse_argument (x : Request) : request.symm (parse (argument x)) = x := by
  cases x <;> rfl

def encodeOutput (y : Output) : Bits :=
  y.elim (fun _ => [false,false])
    (fun z => z.casesOn [false,true] (fun v => true :: v))

def access (u : Context n) (o : Operation) : Action :=
  o.elim (fun r => .read r (resume false u)) fun a =>
    a.elim (fun v => .write v.1 v.2 (reply (resume false u) []))
      (fun r => .test r (resume true u))

def lower (u : Context n) (y : Output ⊕ Operation) : Action :=
  y.elim (fun v => .ret (encodeOutput v) (ready (u.1.1,u.1.2 + 1))) (access u)

def run (d : Driver n Raw RawReply) (u : Context n) : Action :=
  lower u ((d u.1 (request.symm (parse u.2.1)) u.2.2).map answer op)

def next (hn : 0 < n) (d : Driver n Raw RawReply) (s : Bits) : Action :=
  run d (receive hn s)

attribute [local irreducible] Primrec

theorem parse_pr : Primrec parse :=
  cond (list_headI.comp list_tail) (const none) (option_some.comp (list_tail.comp list_tail))

theorem encodeOutput_pr : Primrec encodeOutput :=
  casesSum Primrec.id (Primrec₂.const [false,false])
    ((option_casesOn Primrec.id (const [false,true])
      ((list_cons.comp (const true) Primrec.id).comp₂ Primrec₂.right)).comp₂ Primrec₂.right)

theorem ready_pr : Primrec (ready (n := n)) :=
  triple_pr (const (digits n)) (digits_pr.comp snd)
    (digits_pr.comp (succ.comp (fin_val.comp fst)))

theorem access_pr :
    Primrec₂ (fun (u : Context n) (o : Operation) => (access u o).code) := by
  have hr : Primrec₂ fun (u : Context n) r => (Action.read r (resume false u)).code :=
    Primrec₂.mk <| list_append.comp (list_append.comp (const (code 1)) (code_pr.comp snd))
      ((resume_pr false).comp fst)
  have ht : Primrec₂ fun (u : Context n) r => (Action.test r (resume true u)).code :=
    Primrec₂.mk <| list_append.comp (list_append.comp (const (code 3)) (code_pr.comp snd))
      ((resume_pr true).comp fst)
  have hw : Primrec₂ fun (u : Context n) (v : ℕ × Bits) =>
      (Action.write v.1 v.2 (reply (resume false u) [])).code :=
    Primrec₂.mk <| list_append.comp
      (list_append.comp (const (code 2)) (code_pr.comp (fst.comp snd)))
      (list_append.comp (field_pr.comp (snd.comp snd))
        (triple_pr (const [true]) ((resume_pr false).comp fst) (const [])))
  have hb : Primrec₂ fun (u : Context n) (v : (ℕ × Bits) ⊕ ℕ) =>
      (access u (.inr v)).code := by
    refine Primrec₂.mk <| (casesSum snd (hw.comp₂ (fst.comp₂ .left) .right)
      (ht.comp₂ (fst.comp₂ .left) .right)).of_eq ?_
    rintro ⟨u, _ | _⟩ <;> rfl
  refine Primrec₂.mk <| (casesSum snd (hr.comp₂ (fst.comp₂ .left) .right)
    (hb.comp₂ (fst.comp₂ .left) .right)).of_eq ?_
  rintro ⟨u, _ | _⟩ <;> rfl

theorem lower_pr :
    Primrec₂ (fun (u : Context n) (y : Output ⊕ Operation) => (lower u y).code) := by
  have hr : Primrec₂ fun (u : Context n) (v : Output) =>
      (Action.ret (encodeOutput v) (ready (u.1.1, u.1.2 + 1))).code :=
    Primrec₂.mk <| list_append.comp (const (code 4))
      (list_append.comp (field_pr.comp (encodeOutput_pr.comp snd))
        (ready_pr.comp ((fst.comp (fst.comp fst)).pair (succ.comp (snd.comp (fst.comp fst))))))
  refine Primrec₂.mk <| (casesSum snd (hr.comp₂ (fst.comp₂ .left) .right)
    (access_pr.comp₂ (fst.comp₂ .left) .right)).of_eq ?_
  rintro ⟨u, _ | _⟩ <;> rfl

theorem effective {d : Driver n Raw RawReply} (hn : 0 < n) (hd : Effective.ActionRule d) :
    Counter.Computed (fun s => (next hn d s).code) := by
  unfold Effective.ActionRule at hd
  have h : Primrec fun u : Context n => (run d u).code :=
    lower_pr.comp Primrec.id (hd.comp (fst.pair ((parse_pr.comp (fst.comp snd)).pair (snd.comp snd))))
  exact Counter.computed (h.comp (receive_pr hn))

def controller {d : Driver n Raw RawReply} (hn : 0 < n) (hd : Effective.ActionRule d) :
    Controller d where
  next := next hn d
  computed := effective hn hd
  busy j x rs s := receive hn s = (j,argument x,rs)
  start := invoke_eq hn
  finish := by
    intro j x rs s y e a
    simp only [next, e, run, parse_argument, a]
    cases y <;> rfl
  read := by
    intro j x rs s r e a
    let u : Context n := (j,argument x,rs)
    refine ⟨resume false u, ?_, fun v => read_eq hn u v⟩
    simp only [next, e, run, parse_argument, a]
    rfl
  write := by
    intro j x rs s r v e a
    let u : Context n := (j,argument x,rs)
    refine ⟨reply (resume false u) [], ?_, read_eq hn u []⟩
    simp only [next, e, run, parse_argument, a]
    rfl
  test := by
    intro j x rs s r e a
    let u : Context n := (j,argument x,rs)
    refine ⟨resume true u, ?_, fun b => test_eq hn u b⟩
    simp only [next, e, run, parse_argument, a]
    rfl

end CommonTwoQueueImpl.Frame
