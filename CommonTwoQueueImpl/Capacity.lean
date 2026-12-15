module

public import CommonTwoQueueImpl.Supply

/-!
# Certifying the actual ledger history

'cap t i' is the size of the enqueue prefix when attempt i enrolled,
or the current size if i has yet to enroll. This function is proof
state only. It freezes at enrollment. Each subsequently posted bid
gives its exact value there, while every certificate gives a safe
lower bound at all later indices.
-/

@[expose] public section

namespace CommonTwoQueueImpl.Queue.Run

open Finset Parking

variable {n : ℕ} {z : Run n} {l t u : ℕ}

def cap (z : Run n) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | t + 1 => Ledger.raise (cap z t) (z.state (t + 1)).count (z.items (t + 1)).card

theorem cap_mono (z : Run n) (le : l ≤ u) (j : ℕ) : z.cap l j ≤ z.cap u j := by
  induction u, le using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    rw [cap, Ledger.raise]
    split <;> omega

theorem future (ht : t ≤ z.length) {j : ℕ} (hj : (z.state t).count ≤ j) :
    z.cap t j = (z.items t).card := by
  induction t with
  | zero => rw [cap, items_zero, card_empty]
  | succ t ih =>
    have old := ih (by omega) ((count_mono (Nat.le_succ t) ht).trans hj)
    rw [cap, Ledger.raise, ite_eq_left hj, old,
      max_eq_right (card_le_card (items_mono (Nat.le_succ t) ht))]

theorem frozen (ht : z.tape.query l = .enroll) (le : l ≤ u) (hu : u ≤ z.length) :
    z.cap u (z.state l).count = (z.items l).card := by
  induction u, le using Nat.le_induction with
  | base => exact future hu le_rfl
  | succ u le ih =>
    rw [cap, Ledger.raise, ite_eq_right (count_strict ht (Nat.lt_succ_of_le le) hu).not_ge]
    exact ih (by omega)

theorem cert_safe (e : Sender z) :
    (insert (name e) (z.items (send e).put)).card ≤
      z.cap (send e).cert (z.state (send e).put).count := by
  have eq : (z.state ((send e).put + 1)).count = (z.state (send e).put).count := by
    simp [count_step (put_lt e), (send e).start]
  rw [← after_put, ← future (show (send e).put + 1 ≤ z.length from put_lt e) eq.le]
  exact cap_mono z (send e).lt _

theorem enabled (ht : t < z.length) :
    (z.state t).Enabled (z.cap t) (z.tape.query t).update := by
  have org := origin ht
  cases h : z.tape.query t with
  | certify i u =>
    rw [h] at org
    obtain ⟨e, rfl, rfl, rfl⟩ := org
    exact cert_safe e
  | post i g u =>
    have clear := fresh ht _ _ _ h
    rw [h] at org
    obtain ⟨d, a, ha, rfl, rfl, rfl, rfl⟩ := org
    have pair := pairing ha
    exact ⟨count_strict pair.first pair.lt ht.le, clear, (frozen pair.first pair.lt.le ht.le).symm,
      score_mono (credit_mono pair.lt.le ht.le) _⟩
  | _ => trivial

theorem sound (ht : t ≤ z.length) : (z.state t).Sound (z.cap t) := by
  induction t with
  | zero =>
    rw [init, cap]
    exact Ledger.init_sound
  | succ t ih =>
    rw [cap]
    apply Ledger.Sound.promise
    rw [record ht]
    exact (ih (by omega)).record (enabled ht)

def window (z : Run n) : Window where
  length := z.length
  state := z.state
  event t := (z.tape.query t).update
  legal _ ht := ⟨_, sound ht.le, enabled ht⟩
  step _ ht := record ht

theorem limit_le (ht : t ≤ z.length) :
    (z.state t).limit ≤ (z.items t).card :=
  ((sound ht).safe _).trans_eq (future ht le_rfl)

theorem guard_le (ht : t ≤ z.length) :
    (z.state t).guard ≤ (z.state t).limit := (sound ht).guard_le

theorem limit_mono (le : l ≤ u) (hu : u ≤ z.length) :
    (z.state l).limit ≤ (z.state u).limit :=
  (credit_mono le hu _).trans ((sound hu).credit_mono (count_mono le hu))

end CommonTwoQueueImpl.Queue.Run
