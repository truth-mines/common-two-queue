module

public import CommonTwoQueueImpl.Effective.Collect
public import CommonTwoQueueImpl.Effective.Loop

/-!
# Effective log procedures

In particular both loops with variable bounds can be interpreted
on arbitrary replies without consulting a schedule.
-/

public section

namespace CommonTwoQueueImpl.Effective

open Primrec Log Collect

-- Keep elaboration of composition lemmas at the level of typed functions.
attribute [local irreducible] Primrec

variable {n : ℕ} {M : Type}

theorem singleton {A : Type} [Primcodable A] [DecidableEq A] :
    Primrec (fun a : A => ({a} : Finset A)) :=
  (ins.comp Primrec.id (const ∅)).of_eq fun _ => by simp

namespace Library

theorem news : Primrec (Address.news (n := n)) := register.comp sumInl
theorem level : Primrec (Address.level (n := n)) := register.comp (sumInr.comp sumInl)
theorem place : Primrec (fun v : ℕ × ℕ × Fin n => Address.mark v.1 v.2.1 v.2.2) :=
  register.comp (sumInr.comp sumInr)

variable [Primcodable M] [DecidableEq M]

theorem bulletin : Primrec₂ (Log.bulletin (n := n) (M := M)) :=
  Primrec₂.mk <| packCell.comp (fst.pair (snd.pair (const ∅)))

theorem installed : Primrec (Log.installed (n := n) (M := M)) :=
  packCell.comp (Primrec.id.pair (const (∅, ∅)))

theorem mark : Primrec (Log.mark (n := n) (M := M)) :=
  packCell.comp ((const ∅).pair ((const ∅).pair singleton))

theorem gather {X : Type} [Primcodable X] :
    Routine fun _ : X => (Log.gather : Code n M _) := by
  apply Routine.scan
  intro i
  apply Routine.scan
  intro j
  exact Routine.once (const _)

theorem finish :
    Routine fun u : (ℕ × ℕ) × Sheet n M => Log.finish u.1.1 u.1.2 u.2 := by
  unfold Log.finish
  apply Routine.branch (Primrec.eq.comp (card.comp snd)
    (nat_add.comp (snd.comp fst) (const 1)))
  · apply Routine.ask (test.comp fst)
    exact Routine.done (ite (Primrec.eq.comp (snd.comp snd) (const true)) (const none)
      (option_some.comp (snd.comp fst)))
  · exact Routine.done (const none)

theorem stage :
    Routine fun u : (ℕ × Report n M) × ℕ => Log.stage u.1.1 u.1.2 u.2 := by
  unfold Log.stage
  apply Routine.ask (write.comp (place.comp ((fst.comp fst).pair
    (snd.pair (fst.comp (fst.comp (fst.comp (snd.comp fst))))))) (mark.comp (snd.comp fst)))
  apply Routine.bind
  · apply Routine.scan
    intro i
    exact Routine.once (read.comp (place.comp ((fst.comp (fst.comp fst)).pair
      ((snd.comp fst).pair (const i)))))
  · exact finish.comp (((fst.comp (fst.comp (fst.comp fst))).pair
      (snd.comp (fst.comp fst))).pair (Collect.postings.comp snd))

theorem contest :
    Routine fun u : ℕ × Report n M => Log.contest u.1 u.2 :=
  Routine.down (X := ℕ × Report n M) (f := fun u l => Log.stage u.1 u.2 l)
    stage (const (∅ : Sheet n M)) (const n)

theorem lower : Primrec (Log.lower (n := n) (M := M)) :=
  combine Primrec.id (snd.comp₂ Primrec₂.right)

theorem names : Primrec (Log.names (n := n) (M := M)) :=
  image Primrec.id (fst.comp₂ Primrec₂.right)

theorem decideLevel : Primrec (fun u : (Report n M × ℕ) × Sheet n M =>
    Log.decideLevel u.1.1.1 u.1.2 u.1.1.2 u.2) := by
  have ha : Primrec (fun u : (Report n M × ℕ) × Sheet n M => insert u.1.1 u.2) :=
    ins.comp (fst.comp fst) snd
  have hb := lower.comp ha
  have he : Primrec (fun u : (Report n M × ℕ) × Sheet n M => u.1.1.1) :=
    fst.comp (fst.comp fst)
  exact ite (((Primrec.eq.comp (snd.comp fst) (const 0)).or (nonempty.comp hb)).and
    (mem.comp he hb).not) (option_some.comp (erase.comp (union.comp hb (names.comp ha)) he))
    (const none)

theorem visit : Routine fun u : Entry n M × ℕ => Log.visit u.1 u.2 := by
  unfold Log.visit
  apply Routine.ask (read.comp (level.comp snd))
  apply Routine.bind (contest.comp ((snd.comp fst).pair ((fst.comp fst).pair (now.comp snd))))
  exact Routine.done (decideLevel.comp ((((fst.comp (fst.comp fst)).pair
    (now.comp (snd.comp fst))).pair (snd.comp (fst.comp fst))).pair snd))

theorem descend : Routine fun u : Entry n M × ℕ => Plan.down (Log.visit u.1) ∅ u.2 :=
  Routine.down (X := Entry n M × ℕ) (f := fun u j => Log.visit u.1 j)
    (visit.comp ((fst.comp fst).pair snd)) (const ∅) snd

theorem append : Routine fun u : Entry n M => Log.append u.1 u.2 := by
  unfold Log.append
  apply Routine.ask (read.comp (news.comp (fst.comp fst)))
  have fresh : Primrec fun u : Entry n M × Reply n M => insert u.1 u.2.1.now :=
    ins.comp fst (now.comp snd)
  apply Routine.ask (write.comp (news.comp (fst.comp (fst.comp fst)))
    (bulletin.comp fresh (help.comp snd)))
  apply Routine.bind gather
  have raw := Collect.choose (n := n) (M := M)
  apply Routine.ask (write.comp (news.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
    (bulletin.comp (fresh.comp (fst.comp fst)) (raw.comp snd)))
  apply Routine.ask (write.comp (level.comp (card.comp (raw.comp (snd.comp fst))))
    (installed.comp (raw.comp (snd.comp fst))))
  exact descend.comp ((fst.comp (fst.comp (fst.comp (fst.comp fst)))).pair
    (card.comp (raw.comp (snd.comp (fst.comp fst)))))

end Library
end CommonTwoQueueImpl.Effective
