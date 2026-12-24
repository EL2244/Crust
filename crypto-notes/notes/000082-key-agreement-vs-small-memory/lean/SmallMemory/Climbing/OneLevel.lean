import SmallMemory.Climbing.Exponents
import SmallMemory.Levels.DirectProduct
import SmallMemory.Levels.Grouping
import SmallMemory.Ideal.Tower
import Shared.LinearAlgebra.Binomial

/-!
# From one level to the next (Proposition 8.1)

There are about `2 ^ (Λ j)` sets of `j` rows, and Eve finds each name that a set needs with a chance of about `2 ^ (-θ)`. (So `Λ` and `θ`
are the paper's `log Λ` and `log (1 / θ)`.) If the names outweigh the sets by a margin that covers her memory, then the next level is
sparse.
-/

noncomputable section
namespace SmallMemory
open Finset Shared.Quantum
variable {Work : Type} [Fintype Work] [DecidableEq Work] {n h t a q R s j : ℕ} {b γ Λ θ S : ℝ}
  {P : Program (Input n) (Output n) Work} {level : Law (Layout (Input n) (Output n) (Rows n h t))}

/-- The bound of Proposition 7.1, without the scaling of `X`. -/
def rowsBound (n k R s j j' r : ℕ) (b : ℝ) : ℝ :=
  (2 ^ (j + 1)) ^ 2 * (3 ^ (k * j) * ((4 * Real.exp 1 ^ 2 * R ^ 2 * s ^ 2 * j / (2 ^ n * r ^ 2)) ^ r +
    Real.exp (2 * (k * j)) * (((2 : ℝ) ^ (-0.99 * n ^ 2 : ℝ)) ^ j' + 2 ^ (j + 2) * (R * 2 ^ (-b)))))

/-- Proposition 7.1 for the tables and tokens of the protocol. -/
theorem ex_weight_touching_le {Row : Type} [DecidableEq Row] {k j' : ℕ} (W : WiringAt n h t Row k) (hn : 689 ≤ n)
    (short : LogLE q (n ^ 2 / 650)) (pieces : Pieces (P.Sparse level s (2 ^ (-b))) a R q) (hR : LogLE R (b - 1))
    (hk : 1 ≤ k) (one_le : 1 ≤ j') (le_j : j' ≤ j) (le_spare : j ≤ spare n h) (J f) {A : Finset Row} (hA : #A = j) (w) :
    ((W.next level).ex fun L => weight (touching (P.paths L J f a q) A) (ket w)) ≤ rowsBound n k R s j j' (k * (j - j' + 1)) b := by
  have large : (689 : ℝ) ≤ n := by exact_mod_cast hn
  have few : 20 * j ≤ 2 ^ n := le_trans (Nat.mul_le_mul (le_trans (by omega) (Nat.le_mul_of_pos_right n (by positivity)))
    (by omega)) (mul_spare_le (h := h) (t := 1) (by omega))
  have tokens : (2 : ℝ) ^ (n ^ 2 : ℝ) ≤ Fintype.card (Word n) := by rw [← Nat.cast_pow, Real.rpow_natCast]; simp
  have guess : LogLE (Real.exp 1 ^ 4 * (2 * q : ℕ) ^ 2 / Fintype.card (Word n)) (-0.99 * n ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (((LogLE.e.pow 4).mul ((LogLE.two.mul short).pow 2)).div tokens).mono (by push_cast; nlinarith)
  have small : R * (2 : ℝ) ^ (-b) ≤ 1 / 2 := ((hR.mul (.rpow _)).mono (y := -1) (by linarith)).le.trans (by simp [Real.rpow_neg])
  have : Nontrivial (Word n) := ⟨0, 1, fun e => zero_ne_one (α := ZMod 2) (congrFun e ⟨0, Nat.pow_pos (by omega)⟩)⟩
  have main := W.ex_weight_amplitude_le pieces (two_rpow_pos _).le small hk one_le le_j rfl few
    (by simpa using two_pow_le_size t) (by simpa [size_succ] using le_spare) guess.le J f hA (isState_ket w)
  simp only [Program.amplitude, weight_smul, Law.ex_const_mul, inv_pow, Nat.cast_pow, Nat.cast_ofNat, hA] at main
  exact (inv_mul_le_iff₀ (by positivity)).1 main

/-- **The estimate.** With four tokens to a row and `j' = ⌈j / 8⌉`, each of the three terms beats the number of sets. -/
theorem rowsBound_le {j' r : ℕ} (hn : (689 : ℝ) ≤ n) (j1 : (1 : ℝ) ≤ j) (guesses : (j : ℝ) ≤ 8 * j') (finds : 3.5 * (j : ℝ) ≤ r)
    (hR : LogLE R n) (γ0 : 0 ≤ γ) (γn : γ ≤ n) (Λ0 : 0 ≤ Λ) (Λn : Λ ≤ 2 * n) (chance : LogLE (R ^ 2 * s ^ 2 / 2 ^ n / j) (-θ))
    (degree : 4 * γ + 20 + 2 * Λ ≤ 3.5 * θ) (error : j * (4 * γ + 28 + 2 * Λ) ≤ b) :
    LogLE (rowsBound n 4 R s j j' r b) (n + 6 - j * (4 * γ + 6 + 2 * Λ)) := by
  have j0 : (0 : ℝ) < j := by linarith
  have r0 : (0 : ℝ) < r := by linarith
  have constant : LogLE (4 * Real.exp 1 ^ 2 * (j / r) ^ 2) 1.4 :=
    ⟨by positivity, le_trans (b := 4 * Real.exp 1 ^ 2 * (2 / 7) ^ 2)
      (by gcongr _ * ?_ ^ 2; rw [div_le_iff₀ r0]; linarith) (by numerical)⟩
  have found : LogLE ((4 * Real.exp 1 ^ 2 * R ^ 2 * s ^ 2 * j / (2 ^ n * r ^ 2)) ^ r) ((1.4 + -θ) * r) :=
    ((constant.mul chance).of_le (by positivity) (le_of_eq (by field_simp))).pow r
  have guessed : LogLE (((2 : ℝ) ^ (-0.99 * n ^ 2 : ℝ)) ^ j') (n + 2 - j * (4 * γ + 26.4 + 2 * Λ)) := ((LogLE.rpow _).pow j').mono (by
    have : 4 * γ + 26.4 + 2 * Λ ≤ 0.12 * n ^ 2 := by linarith [mul_le_mul_of_nonneg_left hn n.cast_nonneg]
    linarith [mul_le_mul_of_nonneg_left this j0.le, mul_le_mul_of_nonneg_left guesses (sq_nonneg (n : ℝ)),
      mul_nonneg j0.le (sq_nonneg (n : ℝ))])
  have inherited : LogLE (2 ^ (j + 2) * (R * 2 ^ (-b))) (n + 2 - j * (4 * γ + 26.4 + 2 * Λ)) :=
    ((LogLE.two_pow _).mul (hR.mul (.rpow _))).mono (by push_cast; linarith)
  refine (((LogLE.two_pow _).pow 2).mul ((LogLE.three.pow _).mul
    ((found.mono ?_).add ((LogLE.exp (by positivity)).mul (guessed.add inherited))))).mono (by push_cast; linarith)
  push_cast
  linarith [mul_le_mul_of_nonneg_left degree j0.le, mul_le_mul_of_nonneg_left finds (show 0 ≤ θ - 1.4 by linarith)]

/-- **Proposition 8.1.** Suppose that each prefix of an interval consists of `R` intervals that touch at most `s` rows of level `t`. Then
it touches fewer than `j` rows of level `t + 1`. Part (a) is the case in which `S` is Eve's memory. Part (b) is the case of her whole
run, where `a = 0`, `S = 0` and `R = 1`. -/
theorem sparse_next (W : WiringAt n h t (Rows n h (t + 1)) 4) (hn : 689 ≤ n) (ht : t < h) (short : LogLE q (n ^ 2 / 650))
    (pieces : ∀ q' ≤ q, Pieces (P.Sparse level s (2 ^ (-b))) a R q') (remembers : P.Remembers a S) (S0 : 0 ≤ S)
    (hR : LogLE R n) (one_le : 1 ≤ j) (le_spare : j ≤ spare n h) (γ0 : 0 ≤ γ) (γn : γ ≤ n) (Λ0 : 0 ≤ Λ) (Λn : Λ ≤ 2 * n)
    (sets : LogLE (2 ^ n * (n * 4 ^ h) / j) Λ) (chance : LogLE (R ^ 2 * s ^ 2 / 2 ^ n / j) (-θ))
    (degree : 4 * γ + 20 + 2 * Λ ≤ 3.5 * θ) (error : j * (4 * γ + 28 + 2 * Λ) ≤ b) (memory : S + n ^ 2 / 100 ≤ γ * j) :
    P.Sparse (W.next level) (j - 1) (2 ^ (-(γ * j))) a q := by
  have large : (689 : ℝ) ≤ n := by exact_mod_cast hn
  have square := mul_le_mul_of_nonneg_left large n.cast_nonneg
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast one_le
  have one := rowsBound_le (j' := (j + 7) / 8) (r := 4 * (j - (j + 7) / 8 + 1)) large j1 (by exact_mod_cast (by omega))
    (by linarith [show (7 * j : ℝ) ≤ 2 * (4 * (j - (j + 7) / 8 + 1) : ℕ) by exact_mod_cast (by omega)])
    hR γ0 γn Λ0 Λn chance degree error
  have rows : (Fintype.card (Rows n h (t + 1)) : ℝ) ≤ 2 ^ n * (n * 4 ^ h) * 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    exact_mod_cast (Nat.mul_le_mul (width_le _) (size_le (by omega))).trans_eq (by ring)
  have all : LogLE ((Fintype.card (Rows n h (t + 1))).choose j) ((1.5 + (Λ + 1)) * j) := by
    refine ((LogLE.e.mul (sets.mul .two)).pow j).of_le (Nat.cast_nonneg _) ((Nat.choose_le_exp_mul_div_pow _ j).trans ?_)
    generalize Fintype.card (Rows n h (t + 1)) = m at rows
    rw [mul_div_assoc, div_mul_eq_mul_div]
    gcongr
  refine Program.sparse_of_ex_weight_le remembers (two_rpow_pos _) one.nonneg (fun q' hq J f A w hA => ?_) ?_
  · exact ex_weight_touching_le W hn (short.of_le q'.cast_nonneg (by exact_mod_cast hq)) (pieces q' hq)
      (hR.mono (by linarith [mul_nonneg j.cast_nonneg Λ0])) (by norm_num) (by omega) (by omega) le_spare J f (by omega) w
  · rw [Nat.sub_add_cancel one_le, ← Real.rpow_natCast _ 3, ← Real.rpow_mul two_pos.le]
    exact (((((LogLE.four.mul (((short.add_one (by positivity)).mul all).pow 2)).mul (.two_pow j)).mul (.rpow S)).mul one).mono
      (by push_cast; linarith)).le

end SmallMemory
