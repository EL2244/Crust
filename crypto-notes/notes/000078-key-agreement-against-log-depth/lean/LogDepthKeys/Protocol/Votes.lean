import LogDepthKeys.Protocol.Coins
import LogDepthKeys.Chain.Links
import Shared.Probability.Concentration.Hoeffding

/-!
# Sending a string by votes (Sections 3.2 and 8.1)

The party `𝒬` draws a string `κ` and makes up for the noise in its copies by repetition. For each bit `κ j` the parties
run `τ` basic exchanges, on different bits `a (j, l)` of `𝒫`. Knowing these, `𝒫` could add them to the votes and take
the majority.
-/

noncomputable section

namespace LogDepthKeys.Votes

open Complexity Finset Exchange

variable {J : Type} [Fintype J] {N τ : ℕ}

/-- The string `κ`, and the coins of all exchanges. -/
abbrev Coin (J : Type) (N τ : ℕ) : Type := J ⊕ (J × Fin τ) × Exchange.Coin N τ

/-- The messages of all exchanges, as a function of the coins. -/
def play (H : J × Fin τ → Key N) (a : J × Fin τ → F2) (r : Coin J N τ → F2) (p : J × Fin τ) : Messages N :=
  withCoins (H p) (r (.inl p.1)) (a p) fun c => r (.inr (p, c))

/-- Their distribution for a given `κ`, with moves that are exactly uniform. -/
def exchanges (H : J × Fin τ → Key N) (κ : J → F2) (a : J × Fin τ → F2) : Law (J × Fin τ → Messages N) :=
  Law.pi fun p => basic (H p) (κ p.1) (a p)

/-- The string that `𝒫` would get by counting the votes. -/
def tally (a : J × Fin τ → F2) (m : J × Fin τ → Messages N) (j : J) : F2 :=
  majority fun l => (m (j, l)).vote + a (j, l)

/-- The error for one bit of `κ`: the moves are not quite uniform, and the majority may be wrong. -/
def failure (τ : ℕ) : ℝ := τ / 2 ^ τ + Real.exp (-(τ / 18))

theorem failure_nonneg (τ : ℕ) : 0 ≤ failure τ := by
  unfold failure
  positivity

/-- Each vote is right two times out of three, so by Hoeffding's inequality the majority is almost always right. -/
theorem pr_tally_ne (H : J × Fin τ → Key N) (κ : J → F2) (a : J × Fin τ → F2) :
    ((exchanges H κ a).pr fun m => tally a m ≠ κ) ≤ Fintype.card J * Real.exp (-(τ / 18)) := by
  refine (Law.pr_mono _ fun m => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun j => ?_)
  have votes := Law.hoeffding_majority (ε := 1 / 6) (fun l : Fin τ => basic (H (j, l)) (κ j) (a (j, l)))
    (fun l m => m.vote + a (j, l) = κ j) (fun l => by rw [pr_vote_right]; norm_num) (by norm_num)
  rw [← Law.pi_map_comp (fun p : J × Fin τ => basic (H p) (κ p.1) (a p)) (Prod.mk_right_injective j),
    Law.pr_map] at votes
  refine (Law.pr_mono _ fun m h => not_lt.1 (mt majority_eq_of_card_lt h)).trans (votes.trans_eq (congrArg Real.exp ?_))
  rw [Fintype.card_fin]
  ring

/-- Up to a small distance, the moves are uniform and the tally is `κ`. -/
theorem close_play (H : J × Fin τ → Key N) (a : J × Fin τ → F2) :
    Close (Fintype.card J * failure τ) (law fun r => (play H a r, fun j => r (.inl j), tally a (play H a r)))
      ((unif (J → F2)).bind fun κ => (exchanges H κ a).map (·, κ, κ)) := by
  rw [law_sumElim]
  refine .bind _ fun κ => ?_
  have moves := (Close.pi fun p : J × Fin τ => close_withCoins (τ := τ) (H p) (κ p.1) (a p)).map
    fun m => (m, κ, tally a m)
  rw [← law_pi_eq_pi, ← law_equiv (Equiv.curry _ _ _)] at moves
  have majorities := (close_map_map (exchanges H κ a) (fun m => (m, κ, tally a m)) (·, κ, κ)).mono
    (δ := Fintype.card J * Real.exp (-(τ / 18))) (by simpa using pr_tally_ne H κ a)
  refine (moves.trans majorities).mono (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, failure]
  ring

variable (J N τ) in
/-- All exchanges in reverse order: their messages, and for each bit of `𝒫` the pair of a label of a bit of `κ`. -/
def backwards : Law ((J × Fin τ → Messages N) × (J × Fin τ → F2 × F2)) :=
  ((Exchange.backwards N).iid (J × Fin τ)).map fun s => (fun p => (s p).1, fun p => (s p).2)

/-- Lemma 8.2 for all exchanges at once. -/
theorem ideal_eq_backwards (κ : J → F2) :
    ((unif (J × Fin τ → F2)).bind fun a => (exchanges (fun p => constant N (a p)) κ a).map (·, a)) =
      (backwards J N τ).map fun (m, pairs) => (m, labels (fun p κ => κ p.1) pairs κ) := by
  have each := congrArg (fun μ => (Law.pi μ).map fun x => (fun p => (x p).1, fun p => (x p).2))
    (funext fun p : J × Fin τ => Exchange.ideal_eq_backwards (N := N) (κ p.1))
  simp only [Law.pi_bind, Law.pi_map] at each
  rw [unif_fun]
  exact each

end LogDepthKeys.Votes
