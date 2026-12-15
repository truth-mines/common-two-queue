module

public import CommonTwoQueueImpl.Controller
public import CommonTwoQueueImpl.Effective.Formats

/-!
# Decoding the process-local state

Encode the invocation name, original argument and list of replies using
the same compositional codecs as for register contents. A tag on the
continuation word distinguishes a test reply from a read reply.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Frame

open Effective Primrec

variable {n : ℕ}

abbrev Context (n : ℕ) := Job n × Bits × List RawReply

def pid (hn : 0 < n) (k : ℕ) : Fin n :=
  (if h : k < n then some (⟨k, h⟩ : Fin n) else none).getD ⟨0, hn⟩

def job (hn : 0 < n) (w : Bits) : Job n :=
  let u := fields w
  (pid hn (value u.2.2 - 1), value u.2.1)

theorem job_ready (hn : 0 < n) (j : Job n) : job hn (ready j) = j := by
  simp [job, ready, fields_triple, value_digits, pid]

def resume (test : Bool) (u : Context n) := test :: Codec.emit u

def load (hn : 0 < n) (w : Bits) : Context n :=
  ((Codec.read w).map Prod.fst).getD ((⟨0,hn⟩,0),[],[])

theorem load_emit (hn : 0 < n) (u : Context n) : load hn (Codec.emit u) = u := by
  have inv := Codec.recover u []
  rw [List.append_nil] at inv
  simp [load, inv]

def append (u : Context n) (r : RawReply) : Context n :=
  (u.1, u.2.1, u.2.2 ++ [r])

def receive (hn : 0 < n) (w : Bits) : Context n :=
  let t := fields w
  bif t.1.headI then
    append (load hn t.2.1.tail) (bif t.2.1.headI then ([], t.2.2.headI) else (t.2.2, false))
  else (job hn t.2.1, t.2.2, [])

theorem invoke_eq (hn : 0 < n) (j : Job n) (x : Request) :
    receive hn (invoke (ready j) x) = (j,argument x,[]) := by
  unfold receive invoke
  rw [fields_triple]
  change (job hn (ready j),argument x,[]) = _
  rw [job_ready]

theorem read_eq (hn : 0 < n) (u : Context n) (v : Bits) :
    receive hn (reply (resume false u) v) = append u (v,false) := by
  unfold receive reply
  rw [fields_triple]
  change append (load hn (Codec.emit u)) (v,false) = _
  rw [load_emit]

theorem test_eq (hn : 0 < n) (u : Context n) (b : Bool) :
    receive hn (reply (resume true u) [b]) = append u ([],b) := by
  unfold receive reply
  rw [fields_triple]
  change append (load hn (Codec.emit u)) ([],b) = _
  rw [load_emit]

attribute [local irreducible] Primrec

theorem job_pr (hn : 0 < n) : Primrec (job hn) := by
  have h : Primrec (pid hn) := option_getD.comp (Format.finRead (n := n)) (const (⟨0,hn⟩ : Fin n))
  exact (h.comp (nat_sub.comp (value_pr.comp (snd.comp (snd.comp fields_pr))) (const 1))).pair
    (value_pr.comp (fst.comp (snd.comp fields_pr)))

theorem resume_pr (b : Bool) : Primrec (resume (n := n) b) :=
  list_cons.comp (const b) Format.emit

theorem load_pr (hn : 0 < n) : Primrec (load hn) :=
  option_getD.comp (option_map Format.read (fst.comp₂ Primrec₂.right)) (const _)

theorem append_pr : Primrec₂ (append (n := n)) :=
  Primrec₂.mk <| (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (list_append.comp (snd.comp (snd.comp fst)) (list_cons.comp snd (const []))))

theorem receive_pr (hn : 0 < n) : Primrec (receive hn) := by
  have a := fst.comp (snd.comp fields_pr)
  have b := snd.comp (snd.comp fields_pr)
  exact cond (list_headI.comp (fst.comp fields_pr))
    (append_pr.comp ((load_pr hn).comp (list_tail.comp a))
      (cond (list_headI.comp a) ((const []).pair (list_headI.comp b)) (b.pair (const false))))
    (((job_pr hn).comp a).pair (b.pair (const [])))

end CommonTwoQueueImpl.Frame
