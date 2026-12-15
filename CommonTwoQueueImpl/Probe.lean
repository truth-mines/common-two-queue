module

public import CommonTwoQueueImpl.Claims

/-!
# Interleaving the allocation steps

Each call to 'step' is one write to a single-writer advertisement register,
one test-and-set, one register read, or private computation. The scan after
an unsuccessful test need not be an atomic snapshot. In particular a winner
can stop forever at its successful test.
-/

@[expose] public section

namespace CommonTwoQueueImpl

open Finset

inductive Phase where
  | offer
  | test
  | read (remaining : ℕ) (seen : Pool)
  deriving DecidableEq

structure Probe where
  search : Search
  phase : Phase
  deriving DecidableEq

namespace Probe

variable {n : ℕ}

def start (v : Views) (r : ℕ) : Probe := ⟨Search.start v r, .offer⟩

/-- 'y' is written only to ghost state, when changing a clear bit to set.
The left summand returns the occurrence and the right summand continues. -/
def step (i : Fin n) (y : ℕ) (b : Board n) (q : Probe) : Board n × (ℕ ⊕ Probe) :=
  let s := q.search
  let x := s.next
  match q.phase with
  | .offer => (b.announce x i s.pool, .inr ⟨s, .test⟩)
  | .test =>
    if (b.owner x).isSome then (b, .inr ⟨s, .read n ∅⟩)
    else (b.claim x i y, .inl x)
  | .read 0 a => (b, .inr ⟨s.lose a, .offer⟩)
  | .read (k + 1) a =>
    let p := if h : k < n then b.ad x ⟨k, h⟩ else ∅
    (b, .inr ⟨s, .read k (a ∪ p)⟩)

/-- An outsider's observation of the board consists of the register
values and the test-and-set bits. -/
def visible (b : Board n) : (ℕ → Fin n → Pool) × (ℕ → Bool) :=
  (b.ad, fun x => (b.owner x).isSome)

theorem independent {b c : Board n} (e : visible b = visible c)
    (i : Fin n) (y z : ℕ) (q : Probe) :
    (step i y b q).2 = (step i z c q).2 ∧
    visible (step i y b q).1 = visible (step i z c q).1 := by
  obtain ⟨a, t⟩ := Prod.mk.inj e
  have bt : ∀ x, (b.owner x).isSome = (c.owner x).isSome := fun x => congrFun t x
  rcases q with ⟨s, _ | _ | ⟨_ | k, p⟩⟩
  · simp [step, visible, Board.announce, a, t]
  · simp only [step, bt]
    split
    · exact ⟨rfl, e⟩
    · refine ⟨rfl, Prod.ext a (funext fun x => ?_)⟩
      by_cases h : x = s.next <;> simp [visible, Board.claim, h, bt]
  · exact ⟨rfl, e⟩
  · exact ⟨by simp [step, a], e⟩

def Allowed (b : Board n) (i : Fin n) (y : ℕ) (batch : ℕ → Pool) (x : ℕ) :
    Phase → Prop
  | .offer => True
  | .test => y ∈ b.ad x i
  | .read k p => k ≤ n ∧ p ⊆ batch y ∧
      ∃ j w, b.owner x = some (j, w) ∧ (k ≤ j.val → w ∈ p)

structure Valid (batch : ℕ → Pool) (b : Board n) (i : Fin n) (y : ℕ) (q : Probe) : Prop where
  search : q.search.Valid b.won (batch y) y
  awaiting : b.pending y
  allowed : Allowed b i y batch q.search.next q.phase

/-- Bound on further local steps. A new search with a larger pool is
strictly cheaper because it has one more failed probe. -/
def cost (n bound : ℕ) (q : Probe) : ℕ :=
  (bound - q.search.tried.card) * (n + 3) +
    match q.phase with
    | .offer => n + 2
    | .test => n + 1
    | .read k _ => k

variable {batch : ℕ → Pool} {b c : Board n} {i : Fin n} {y : ℕ} {q : Probe}

theorem Valid.extend (h : Valid batch b i y q) (e : c.Extends b) (p : c.pending y) :
    Valid batch c i y q := by
  refine ⟨h.search.extend (fun _ _ => e.won), p, ?_⟩
  have a := h.allowed
  cases m : q.phase with
  | offer => trivial
  | test =>
    rw [m] at a
    exact e.grows _ _ a
  | read k s =>
    rw [m] at a
    obtain ⟨r, l, j, w, hw, f⟩ := a
    exact ⟨r, l, j, w, e.keeps _ _ _ hw, f⟩

theorem Valid.target (h : Valid batch b i y q) (v : b.Valid batch) :
    q.search.next ∈ batch y :=
  h.search.within (h.search.next_mem v.once h.awaiting).1

/-- This predicate includes preservation of the invariants of all other
unfinished removals, including ones paused partway through a scan. -/
def Post (batch : ℕ → Pool) (b : Board n) (i : Fin n) (y : ℕ) (q : Probe)
    (out : Board n × (ℕ ⊕ Probe)) : Prop :=
  out.1.Valid batch ∧ out.1.Extends b ∧
  (∀ z, z ≠ y → b.pending z → out.1.pending z) ∧
  match out.2 with
  | .inl x => x ∈ batch y ∧ out.1.won x y
  | .inr q' => Valid batch out.1 i y q' ∧
      cost n (batch y).card q' < cost n (batch y).card q

private theorem restart {s : Search} {a : Pool} (v : b.Valid batch)
    (h : Valid batch b i y ⟨s, .read 0 a⟩) :
    Post batch b i y ⟨s, .read 0 a⟩ (b, .inr ⟨s.lose a, .offer⟩) := by
  obtain ⟨_, sub, j, w, hw, mem⟩ := h.allowed
  refine ⟨v, .refl _, fun _ _ p => p,
    ⟨h.search.lose sub ⟨w, mem (Nat.zero_le _), j, hw⟩, h.awaiting, trivial⟩, ?_⟩
  have d := h.search.decrease v.once h.awaiting (le_refl _) a
  have le := Nat.mul_le_mul_right (n + 3) d
  change ( (batch y).card - (s.lose a).tried.card + 1) * (n + 3) ≤
    ((batch y).card - s.tried.card) * (n + 3) at le
  rw [Nat.succ_mul] at le
  simp only [cost]
  omega

theorem step_post (hc : Consistent batch) (v : b.Valid batch) (h : Valid batch b i y q) :
    Post batch b i y q (step i y b q) := by
  have tg := h.target v
  have eq := hc y _ tg
  rcases q with ⟨s, m⟩
  change batch s.next = batch y at eq
  cases m with
  | offer =>
    have sub : s.pool ⊆ batch s.next := eq.symm ▸ h.search.within
    refine ⟨v.announce sub, Board.announce_extends, fun _ _ p => p,
      ⟨h.search, h.awaiting, Board.mem_announce h.search.contains⟩, ?_⟩
    simp [cost]
  | test =>
    simp only [step]
    cases a : b.owner s.next with
    | none =>
      refine ⟨v.claim a h.allowed h.awaiting, Board.claim_extends a,
        fun z hz p => Board.claim_pending a p hz, tg, i, ?_⟩
      simp [Board.claim]
    | some pair =>
      obtain ⟨j, w⟩ := pair
      refine ⟨v, .refl _, fun _ _ p => p,
        ⟨h.search, h.awaiting, le_refl _, empty_subset _, j, w, a, ?_⟩, ?_⟩
      · exact fun f => False.elim (j.isLt.not_ge f)
      · simp [cost]
  | read k p =>
    cases k with
    | zero => exact restart v h
    | succ k =>
      obtain ⟨lk, sp, j, w, hw, old⟩ := h.allowed
      have kn : k < n := lk
      let l : Fin n := ⟨k, kn⟩
      have sub : b.ad s.next l ⊆ batch y := eq ▸ v.confined s.next l
      simp only [step, dite_eq_left kn]
      refine ⟨v, .refl _, fun _ _ hn => hn,
        ⟨h.search, h.awaiting, kn.le, union_subset sp sub, j, w, hw, ?_⟩, ?_⟩
      · intro le
        rcases le.eq_or_lt with e | e
        · have je : j = l := Fin.ext e.symm
          subst j
          exact mem_union_right _ (v.posted _ _ _ hw)
        · exact mem_union_left _ (old e)
      · simp [cost]

end Probe
end CommonTwoQueueImpl
