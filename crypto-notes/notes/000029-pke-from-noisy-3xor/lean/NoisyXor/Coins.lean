import NoisyXor.Statements
import NoisyXor.Generator.OneStep
import Shared.Cryptography.Spaces

/-! # The coins and dice of Section 2

Both are instances of the bets in `Generator/Tilting`, for 3-XOR at the rate 1/4. For the coin, the underdog plays double or
nothing, and the square root of its probability shrinks on average by the factor `(√(3/2) + √(1/2)) / 2 < 0.97`. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography

variable {W : Type} {h : ℕ}

/-- The true values of an equation are uniform, even if its positions repeat. -/
theorem law_three_words {n : ℕ} (a : Fin 3 → Fin n) : (law fun σ : Fin n → Str h => ∑ j, σ (a j)) = unif (Str h) :=
  law_of_surjective (AddMonoidHom.mk' (fun σ : Fin n → Str h => ∑ j, σ (a j)) fun _ _ => Finset.sum_add_distrib) fun ξ =>
    ⟨fun _ => ξ, (Fin.sum_univ_three fun _ => ξ).trans (LinearBits.add_add_cancel_right ξ ξ)⟩

theorem rarelyErrs_of_uniform {die : Str h → Law W} {dec : Str h → W} {δ : ℝ}
    (rare : ((unif (Str h)).ex fun ξ => (die ξ).pr (· ≠ dec ξ)) ≤ δ) : RarelyErrs die dec δ := fun n m _ i => by
  refine (unif (Tuples n m 3)).ex_le_const fun left => le_of_eq_of_le ?_ rare
  rw [← ex_unif_comp (law_three_words (left i))]
  exact Law.ex_congr _ fun σ : Fin n → Str h =>
    Law.pr_pi_apply (fun i => die (∑ j, σ (left i j))) i (· ≠ dec (∑ j, σ (left i j)))

theorem Bets.tossesLookUniform [Bits W] [Finite W] [Nonempty W] (B : Bets W) :
    TossesLookUniform fun ξ : Str h => B.die (1 / 4) ξ := fun n m S _ ε hard => by
  let value (a : Fin 3 → Fin n) (x : Str n) : F2 := ∑ j, x (a j)
  have size : tableSize ((Fin 3 → Fin n) × F2) W ≤ 6 * n ^ 3 * (n + len W) := by
    have pos := NeZero.pos n
    have digits : Nat.clog 2 n ≤ n - 1 := Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n - 1); omega)
    calc _ = n ^ 3 * 2 * (3 * Nat.clog 2 n + 1 + 2 * len W) := by simp [tableSize, len_prod, len_fun]
      _ ≤ n ^ 3 * 2 * (3 * (n + len W)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have right_sides : (equations (1 / 4) n m).map Prod.fst = joint (unif (Tuples n m 3)) (noisyValues (1 / 4) value) := by
    simp only [equations, plantedLocal, noisyXor, joint, noisyValues, Law.bind_map, Law.map_map, value]
  have tossed : (NoisyXor.tosses (fun ξ : Str h => B.die (1 / 4) ξ) n m).map Prod.fst =
      joint (unif (Tuples n m 3)) (B.tosses (1 / 4) value (0 : Str h)) := by
    have words (a : Fin 3 → Fin n) (x : Fin h → Str n) :
        (∑ j, fun t => x t (a j)) = fun t => (0 : Str h) t + value a (x t) := funext fun t => by simp [value]
    simp only [NoisyXor.tosses, Law.bind_eq, Law.pure_eq, unif_words (Fin n) h, joint, Bets.tosses, Law.bind_map,
      Law.map_bind, Law.map_pure, Law.bind_pure_comp, Law.map_map, words]
  rw [← indistWith_noGates, ← unif_prod_unif, right_sides] at hard
  rw [← indistWith_noGates, ← unif_prod_unif, tossed]
  exact B.tosses_look_uniform (hard.mono (Nat.add_le_add_left (Nat.mul_le_mul (Fintype.card_fin m).le size) S) le_rfl) 0

theorem dice_remove_noise : DiceRemoveNoise := fun h' q =>
  ⟨_, _, rarelyErrs_of_uniform (Die.teams_error_le (W := Str h') (μ := 1 / 4) (h' := h') (by norm_num) (by norm_num)
    (by simp) (by push_cast; linarith)), Bets.tossesLookUniform _⟩

/-! ## The coin -/

namespace Coin

theorem eq_bernoulliBit (p : Law F2) : p = bernoulliBit (p.mass 1) := p.map_eq_bernoulliBit fun b => b

/-- The probability of the less likely side. -/
def underdog (p : Law F2) : ℝ := min (p.mass 1) (1 - p.mass 1)

theorem underdog_nonneg (p : Law F2) : 0 ≤ underdog p := le_min (p.mass_nonneg 1) (sub_nonneg.2 (p.mass_le_one 1))

/-- The underdog stakes everything on its own side. -/
def bet (p : Law F2) (a : F2) : Law F2 := bernoulliBit (if a = 1 then p.mass 1 + underdog p else p.mass 1 - underdog p)

theorem mass_bet (p : Law F2) (a : F2) :
    (bet p a).mass 1 = if a = 1 then p.mass 1 + underdog p else p.mass 1 - underdog p := by
  have := underdog_nonneg p
  have : underdog p ≤ p.mass 1 := min_le_left ..
  have : underdog p ≤ 1 - p.mass 1 := min_le_right ..
  rw [bet, mass_bernoulliBit (by split_ifs <;> linarith) (by split_ifs <;> linarith), ite_eq_left rfl]

def doubleOrNothing : Bets F2 where
  bet := bet
  fair p := by
    refine (eq_bernoulliBit _).trans (Eq.trans (congrArg _ ?_) (eq_bernoulliBit p).symm)
    rw [Law.mass_bind, ex_unif_F2, mass_bet, mass_bet, ite_eq_left rfl, ite_eq_right zero_ne_one]
    ring

/-- Betting on a value with noise of rate 1/4 is the tilt of the paper's rule. -/
theorem mass_tilt (p : Law F2) (a : F2) : (doubleOrNothing.tilt (1 / 4) p a).mass 1 = tilt (p.mass 1) a := by
  rw [Bets.tilt, Law.mass_bind, Law.ex_map, ex_bernoulliBit (by norm_num) (by norm_num)]
  simp only [doubleOrNothing, mass_bet, tilt, underdog, F2.add_one_eq_one_iff, add_zero]
  split_ifs <;> ring

theorem mass_die (ξ : Str h) : (doubleOrNothing.die (1 / 4) ξ).mass 1 = chance ξ := by
  induction h with
  | zero => simp [Bets.die_zero, chance, mass_unif]
  | succ h ih => rw [Bets.die_succ, mass_tilt, ih, chance, chance, Fin.foldl_succ_last]

/-- The underdog is a gambler who stakes half of their money on a fair bet. If it takes the lead, so much the better. -/
theorem sqrt_underdog_shrinks (p : Law F2) :
    (√(underdog (doubleOrNothing.tilt (1 / 4) p 0)) + √(underdog (doubleOrNothing.tilt (1 / 4) p 1))) / 2 ≤
      97 / 100 * √(underdog p) := by
  have nonneg := underdog_nonneg p
  have root {x c : ℝ} (hc : 0 ≤ c) (le : x ≤ c ^ 2 * underdog p) : √x ≤ c * √(underdog p) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rwa [mul_pow, Real.sq_sqrt nonneg]⟩
  have up {x : ℝ} (le : x ≤ 3 / 2 * underdog p) := root (x := x) (c := 123 / 100) (by norm_num) (by linarith)
  have down {x : ℝ} (le : x ≤ 1 / 2 * underdog p) := root (x := x) (c := 71 / 100) (by norm_num) (by linarith)
  have zero : tilt (p.mass 1) 0 = p.mass 1 - underdog p / 2 := ite_eq_right zero_ne_one
  have one : tilt (p.mass 1) 1 = p.mass 1 + underdog p / 2 := ite_eq_left rfl
  have sides (a : F2) : underdog (doubleOrNothing.tilt (1 / 4) p a) ≤ tilt (p.mass 1) a ∧
      underdog (doubleOrNothing.tilt (1 / 4) p a) ≤ 1 - tilt (p.mass 1) a :=
    mass_tilt p a ▸ ⟨min_le_left .., min_le_right ..⟩
  have which : underdog p = p.mass 1 ∨ underdog p = 1 - p.mass 1 := min_choice ..
  rcases which with side | side
  · linarith [down ((sides 0).1.trans (by linarith)), up ((sides 1).1.trans (by linarith))]
  · linarith [up ((sides 0).2.trans (by linarith)), down ((sides 1).2.trans (by linarith))]

theorem pr_ne_favorite (p : Law F2) : p.pr (· ≠ if 1 / 2 < p.mass 1 then 1 else 0) = underdog p := by
  split_ifs with likely
  · rw [underdog, min_eq_right (by linarith)]
    exact p.pr_not _
  · rw [underdog, min_eq_left (by linarith)]
    exact p.pr_congr (by decide)

end Coin

open Coin in
theorem coins_remove_noise : CoinsRemoveNoise := fun h => by
  have coin (ξ : Str h) : bernoulliBit (chance ξ) = doubleOrNothing.die (1 / 4) ξ := by rw [← mass_die, ← eq_bernoulliBit]
  simp only [coin]
  refine ⟨rarelyErrs_of_uniform ?_, doubleOrNothing.tossesLookUniform⟩
  have le_one (p : Law F2) : underdog p ≤ 1 := (min_le_left ..).trans (p.mass_le_one 1)
  simp only [favorite, ← mass_die, pr_ne_favorite]
  exact (Law.ex_mono _ fun ξ => Real.le_sqrt_self_iff.2 (le_one _)).trans
    ((doubleOrNothing.ex_potential_le (Ψ := fun p => √(underdog p)) (by norm_num) sqrt_underdog_shrinks h).trans
      (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 (le_one _))))

end NoisyXor
