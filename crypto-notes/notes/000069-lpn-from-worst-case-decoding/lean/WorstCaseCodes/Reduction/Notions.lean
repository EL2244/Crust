import WorstCaseCodes.Decoder

/-!
# Detectors and valid states

The notions in which the decoder is analyzed: the inequalities (3.2) between its parameters, and Definitions 3.2, 3.3, 3.5
and 3.7.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Finset Matrix

variable {h : ℕ}

/-- Each set of the list is admissible for the older ones. -/
def Spread {n : ℕ} (b : ℕ) : List (Finset (Fin n)) → Prop
  | [] => True
  | Ψ :: older => Admissible b older Ψ ∧ Spread b older

namespace Params
variable (P : Params h)

/-- The mean number of errors. -/
def w : ℝ := P.η * P.n

/-- The probability of a mistake drops by the factor `ω` with each level. -/
def ω : ℝ := 1 / P.N

/-- A failure shows in one position with the strength `α`. -/
def α : ℝ := 1 / P.A

/-- The parameters are in the range (3.2), and `θ = 1 / b` is below a constant. -/
structure InRange : Prop where
  h_pos : 0 < h
  m_pos : 0 < P.m
  T_pos : 0 < P.T
  b_large : 196 * 2 ^ K h ≤ P.b
  one_le_w : 1 ≤ P.w
  sparse : 2 * P.w * P.η ≤ P.ω
  few_errors : P.w ^ 2 * P.ω ^ h ≤ 1

/-- Adding column `i` of `G` to the input flips the output. -/
def OddAt (D : Str P.k → Law F2) (i : Fin P.n) : Prop := ∀ u, D (u + fun a => P.G a i) = (D u).map (· + 1)

/-- Definition 3.2. A `ξ`-detector for `i` is odd at `i`, and reports an error with probability at most `ξ`. -/
structure IsDetector (D : Str P.k → Law F2) (i : Fin P.n) (ξ : ℝ) : Prop where
  odd : P.OddAt D i
  quiet : (P.noise.ex fun y => (D (P.G *ᵥ y)).pr (· = 1)) ≤ ξ

/-- Definition 3.2. A partial detector of order `l` seldom reports an error, unless an unlikely event `E` occurs in its weak
spot `Ψ`. -/
structure IsPartialDetector (D : Str P.k → Law F2) (Ψ : Finset (Fin P.n)) (i : Fin P.n) (l : ℕ) : Prop where
  odd : P.OddAt D i
  quiet : ∃ E : Str P.n → Prop, DependsOn E Ψ ∧ P.noise.pr E ≤ 13 * P.ω ∧
    (P.noise.ex fun y => (D (P.G *ᵥ y)).pr fun b => b = 1 ∧ ¬E y) ≤ 51 * P.ω ^ l

/-- The probability `ν` that a sum is wrong. -/
def sumNoise (e : Str P.n) (trust : P.Trust) : ℝ := (P.sums trust).pr (· ⬝ᵥ e = 1)

theorem grid_pos : 0 < grid P.n P.m P.T := Nat.two_pow_pos _

theorem η_nonneg : 0 ≤ P.η := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

namespace InRange
variable {P} (hP : P.InRange)
include hP

theorem w_pos : 0 < P.w := one_pos.trans_le hP.one_le_w

theorem n_pos : 0 < P.n := Nat.pos_of_ne_zero fun zero => by simpa [w, zero] using hP.w_pos

theorem A_pos : 0 < P.A := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hP.m_pos) hP.n_pos) hP.T_pos

theorem α_pos : 0 < P.α := one_div_pos.2 (Nat.cast_pos.2 hP.A_pos)

theorem N_large : 196 * 2 ^ K h ≤ P.N := hP.b_large.trans (Nat.le_self_pow (by have := hP.h_pos; omega) _)

theorem N_pos : 0 < P.N := lt_of_lt_of_le (by positivity) hP.N_large

theorem ω_pos : 0 < P.ω := one_div_pos.2 (Nat.cast_pos.2 hP.N_pos)

theorem ω_small : P.ω ≤ 1 / 196 := one_div_le_one_div_of_le (by norm_num) <| by
  exact_mod_cast (Nat.le_mul_of_pos_right 196 (Nat.two_pow_pos _)).trans hP.N_large

theorem η_le_ω : P.η ≤ P.ω := by linarith [hP.sparse, mul_le_mul_of_nonneg_right hP.one_le_w P.η_nonneg, P.η_nonneg]

theorem η_le_one : P.η ≤ 1 := by linarith [hP.η_le_ω, hP.ω_small]

theorem pr_noise_apply (i : Fin P.n) : P.noise.pr (· i = 1) = P.η :=
  (Law.pr_pi_apply _ i (· = 1)).trans (pr_bernoulliBit P.η_nonneg hP.η_le_one)

end InRange
end Params

variable {P : Params h}

/-- Definition 3.5. The dossier of position `i` holds what its level promises. -/
structure Dossier.Valid (D : Dossier P) (solver : Solver P.k P.m) (i : Fin P.n) : Prop where
  no_voters : D.level = 0 → D.voters = []
  detector : D.level ≠ 0 → P.IsDetector (D.detect solver) i (B h * P.ω ^ D.level.val)
  few : D.pending.length < K h
  pending : ∀ R ∈ D.pending, P.IsPartialDetector (R.detect solver) R.weak i (D.level.val + 1)
  spread : Spread P.b D.spots

def State.Valid (σ : State P) (solver : Solver P.k P.m) : Prop := ∀ i, (σ i).Valid solver i

/-- Definition 3.7. A pair is good, for the solver's noise rate `τ` and the minimum distance `d`, if the error is light, the
sums are not too noisy, and no nonzero codeword fits in the skipped positions. -/
structure State.Good (σ : State P) (τ d : ℝ) (e Φ : Str P.n) : Prop where
  light : hammingNorm e ≤ 2 * P.w
  quiet : P.sumNoise e (σ.trust Φ) ≤ τ
  few_skipped : #(σ.weakSpot e Φ h) < d

end WorstCaseCodes
