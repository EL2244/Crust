import KeysThatCompose.Walk.Strategies

/-!
# A perfect relay is a step down or a stop

The strategies Stop `j`, Stop `j + 1` and Relay after `j` differ only in the request of round `j + 1`. So their
transcripts have the same distribution whenever that request does, given the coins of round `j`.
-/

noncomputable section
namespace KeysThatCompose.Staircase
open Complexity Function

variable {P K A Q R : Type} (St : Staircase P K A Q R) {m : ℕ}

/-- The transcript of Stop `j`, except that the request of round `j + 1` is drawn from `next`, which may depend on Bob's
plan and on the coins of round `j`. -/
def diverted (j : Fin m) (a : F2) (next : P → K × A → Law Q) : Law (Fin (m + 1) → Q × R) :=
  St.plan.bind fun p => (Law.pi (St.roundCoins p j a)).bind fun ω => (next p (ω j.castSucc)).bind fun q =>
    (St.exchange (j + 1) a q).map (update (St.asPlanned ω) j.succ)

theorem asPlanned_update (ω : Fin (m + 1) → K × A) (i : Fin (m + 1)) (kc : K × A) :
    St.asPlanned (update ω i kc) = update (St.asPlanned ω) i (St.ask i kc.1, St.reply i kc.2 (St.ask i kc.1)) := by
  funext i'
  rcases eq_or_ne i' i with rfl | ne <;> simp [asPlanned, *]

theorem relayed_eq_diverted (j : Fin m) (a : F2) : St.relayed j a =
    St.diverted j a fun _ kc => (St.dummy (j + 1)).map (St.relay j kc.1 (St.reply j kc.2 (St.ask j kc.1))) := by
  rw [relayed, coins, Law.bind_map]
  refine St.plan.bind_congr fun p => ?_
  conv_lhs => rw [← Law.pi_resample_one _ j.succ, Law.bind_map]
  refine Law.bind_congr _ fun ω => ?_
  have ne : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
  simp only [Law.map_map, withRelay, asPlanned_update, update_of_ne ne, update_self, update_idem]
  rw [roundCoins, ite_eq_right (by simp)]
  rfl

theorem stop_eq_diverted (j : Fin m) (a b : F2) : St.stop m (j + b.val) a =
    St.diverted j a fun p _ => (if b = 1 then St.real p (j + 1) else St.dummy (j + 1)).map (St.ask (j + 1)) := by
  rw [stop_eq, coins, Law.bind_map]
  refine St.plan.bind_congr fun p => ?_
  have rounds : St.roundCoins p (j + b.val) a = update (St.roundCoins p j a) j.succ
      ((if b = 1 then St.real p (j + 1) else St.dummy (j + 1)).prod (St.choices (j + 1) a)) := by
    funext i
    have small := b.val_lt
    rcases eq_or_ne i j.succ with rfl | ne
    · rw [update_self]
      rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [roundCoins, show (1 : F2).val = 1 from rfl]
    · have : i.val ≠ j + 1 := Fin.val_ne_of_ne ne
      rw [update_of_ne ne, roundCoins, if_congr (show i.val ≤ j + b.val ↔ i.val ≤ j by omega) rfl rfl, roundCoins]
  rw [rounds, Law.pi_update, Law.bind_map]
  refine Law.bind_congr _ fun ω => ?_
  simp only [Law.map_map, asPlanned_update]
  rfl

/-- **A perfect relay** is a step down if Alice's bit is 1, and a stop if it is 0. -/
theorem relayed_eq_stop (j : Fin m) (a : F2)
    (perfect : ∀ p ∈ St.plan.support, ∀ k ∈ (St.real p j).support, ∀ c ∈ (St.choices j a).support,
      (St.dummy (j + 1)).map (St.relay j k (St.reply j c (St.ask j k))) =
        (if a = 1 then St.real p (j + 1) else St.dummy (j + 1)).map (St.ask (j + 1))) :
    St.relayed j a = St.stop m (j + a.val) a := by
  rw [relayed_eq_diverted, stop_eq_diverted]
  refine St.plan.bind_congr_support fun p hp => Law.bind_congr_support _ fun ω hω => ?_
  have round := Law.mem_support_pi.1 hω j.castSucc
  rw [roundCoins, ite_eq_left (by simp), Law.mem_support_prod] at round
  exact congrArg (Law.bind · _) (perfect p hp _ round.1 _ round.2)

variable {St}

theorem IsExact.relayed_eq (h : St.IsExact m) (j : Fin m) (a : F2) : St.relayed j a = St.stop m (j + a.val) a :=
  St.relayed_eq_stop j a fun p hp => h.relay p hp j j.2 a

theorem IsExact.misread_eq (h : St.IsExact m) : St.misread m = 0 := by
  refine Finset.sum_eq_zero fun a _ => Law.pr_eq_zero_iff.2 fun ω hω => not_not.2 ?_
  obtain ⟨p, hp, hω⟩ := Law.mem_support_bind.1 hω
  have round := Law.mem_support_pi.1 hω (Fin.last m)
  rw [roundCoins, ite_eq_left (by simp), Law.mem_support_prod] at round
  exact h.read p hp a _ round.1 _ round.2

end KeysThatCompose.Staircase
