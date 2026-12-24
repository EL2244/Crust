import OneHardCode.MoreChecks.LowDegree
import OneHardCode.MoreChecks.Masks
import OneHardCode.MoreChecks.Problems
import OneHardCode.Blocks.Reductions
import OneHardCode.Degree.Truncation
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Entropy.Binary

/-!
# The parameters for polynomials of low degree

This file supplies the reduction of `LowDegree` with its two tools: the truncation of `Degree/Truncation`, and the noise of
support learning. Less than half of the full degree suffices, so the number of coefficients is a power below one of the number
of blocks.
-/

namespace OneHardCode
open Complexity Matrix Fintype Function Filter HiddenPoint
open scoped Kronecker

variable {ι R B V M r : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [Fintype B] [Fintype V] [DecidableEq V] [Fintype M]
  [Fintype r] {k d : ℕ} {ε : ℝ}

namespace Lowering

/-- For every table `f` of `R × B` matrices, the polynomial with the coefficients `∑ π, f π ⊗ T J π` is `f ⊗ 1` up to rank `d`. -/
def Approximates (T : Small ι k → (ι → F2) → Matrix V V F2) (R B : Type) [Fintype B] (d : ℕ) : Prop :=
  ∀ (f : (ι → F2) → Matrix R B F2) (v : ι → F2),
    (f v ⊗ₖ (1 : Matrix V V F2) + codeword (fun J => ∑ π, f π ⊗ₖ T J π) (monomialsOf ι k v)).rank ≤ d

/-- A list of matrices, transposed and set side by side. -/
def sideBySide {R V M : Type} (A : R → Matrix V M F2) : Matrix M (R × V) F2 := .of fun m x => A x.1 x.2 m

/-- The noise of support learning, with one instance for each column of a block. -/
def supportNoise {J : Type} (c : B → Matrix V r F2 × (J → Matrix r M F2)) (j : J) : Matrix M (B × V) F2 :=
  sideBySide fun β => (c β).1 * (c β).2 j

theorem rank_supportNoise {J : Type} [Fintype J] (c : B → Matrix V r F2 × (J → Matrix r M F2)) (ψ : J → F2) :
    (codeword (supportNoise c) ψ).rank ≤ card B * card r := by
  classical
  let left (j : J) : Matrix M (B × r) F2 := .of fun m x => (c x.1).2 j x.2 m
  let right : Matrix (B × r) (B × V) F2 := .of fun x y => if x.1 = y.1 then (c y.1).1 y.2 x.2 else 0
  have factors (j) : supportNoise c j = left j * right := Matrix.ext fun m y => by
    simp [supportNoise, sideBySide, left, right, Matrix.mul_apply, Fintype.sum_prod_type_right, mul_comm]
  have : codeword (supportNoise c) ψ = codeword left ψ * right := by simp only [codeword_def, factors, Matrix.sum_mul, Matrix.smul_mul]
  rw [this, ← card_prod]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem supportNoise_hides {J : Type} [Fintype J] (minRank : SupportLearning V M R r J ε) :
    Pseudorandom (card B * ε)
      ((unif (Matrix M (R × V) F2)).prod ((law (supportNoise (B := B) (V := V) (r := r) (M := M))).prod (unif (J → Matrix R B F2))))
      (fun p => p.1) fun p j => p.1 * p.2.2 j ⊗ₖ (1 : Matrix V V F2) + p.2.1 j := by
  let regroup (Z : B → Matrix (V × M) J F2) (j : J) : Matrix M (B × V) F2 := .of fun m x => Z x.1 (x.2, m) j
  let secrets (H : B → Matrix R J F2) (j : J) : Matrix R B F2 := .of fun x β => H β x j
  have same (A : R → Matrix V M F2) (H : B → Matrix R J F2) (c : B → Matrix V r F2 × (J → Matrix r M F2)) :
      regroup (fun β => asColumns A * H β + asColumns fun j => (c β).1 * (c β).2 j) =
        fun j => sideBySide A * secrets H j ⊗ₖ (1 : Matrix V V F2) + supportNoise c j := by
    ext j m x
    refine congrArg (· + supportNoise c j m x) (?_ : (asColumns A * H x.1) (x.2, m) j = _)
    simp [asColumns, sideBySide, secrets, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have matrices : law (sideBySide (R := R) (V := V) (M := M)) = unif _ :=
    law_onto (fun A => ⟨fun x => .of fun v m => A m (x, v), rfl⟩) (by affine)
  have secret : law secrets = unif _ := law_onto (fun S => ⟨fun β => .of fun x j => S j x β, rfl⟩) (by affine)
  have words : law regroup = unif _ := law_onto (fun Z => ⟨fun β => .of fun x j => Z j x.2 (β, x.1), rfl⟩) (by affine)
  refine (Near.map (minRank.noisyCode B) fun x => (sideBySide x.1, regroup x.2)).congr ?_ ?_
  · rw [← matrices, ← secret, ← unif_fun]
    reorder using exact congrArg (Prod.mk _) (same _ _ _)
  · unfold law
    rw [← matrices, ← words]
    reorder

/-- The tools of the reduction, from a truncation and from support learning. -/
noncomputable def of {T : Small ι k → (ι → F2) → Matrix V V F2} (close : Approximates T R B d)
    (minRank : SupportLearning V M R r (Small ι k) ε) (thin : card B * card r ≤ d) :
    Lowering (monomialsOf ι k) (Option (ι × F2)) R B V M d (card B * ε) where
  one := ⟨∅, k.zero_le⟩
  constant _ := Finset.prod_empty
  multiples := HiddenPoint.multiples ι k
  spans_zero := HiddenPoint.spans_zero _
  spans_point := HiddenPoint.spans_point
  truncate U J := ∑ π, U π ⊗ₖ T J π
  linear := by affine
  remainder := close
  noise := law (supportNoise (r := r))
  thin _ h ψ := let ⟨c, e⟩ := mem_support_law.1 h; e ▸ (rank_supportNoise c ψ).trans thin
  hard := supportNoise_hides minRank

/-- Lemma 17.3 with all sizes powers of `2 ^ s`. The remainder is thinner than the matrix by any constant power. -/
theorem exists_approximation {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
    ∀ gain : ℕ, ∀ᶠ n : ℕ in atTop, ∀ᶠ s : ℕ in atTop,
      ∃ (k v : ℕ) (T : Small (Fin (n * s)) k → (Fin (n * s) → F2) → Matrix (Fin v) (Fin v) F2),
        v = (2 ^ s) ^ (3 * n) ∧ card (Small (Fin (n * s)) k) ≤ (2 ^ s) ^ ⌈η * n⌉₊ ∧ ∀ m b d : ℕ,
          m ≤ x * n + b → b + 3 * n ≤ d + gain → Approximates T (Fin ((2 ^ s) ^ m)) (Fin ((2 ^ s) ^ b)) ((2 ^ s) ^ d) := by
  obtain ⟨θ, γ, θ0, half, γ0, truncation⟩ := truncates_tall x0 x1
  obtain ⟨p₀, truncation⟩ := eventually_atTop.1 truncation
  refine ⟨max 0 (binaryEntropy θ), le_max_left _ _, max_lt one_pos (binaryEntropy_lt_one θ0.le (by linarith) half.ne),
    fun gain => ?_⟩
  filter_upwards [(by growth : ∀ᶠ n : ℕ in atTop, (gain : ℝ) ≤ γ * n), eventually_gt_atTop 0] with n large pos
  filter_upwards [eventually_ge_atTop p₀] with s hs
  obtain ⟨T, remainder⟩ := truncation (n * s) (hs.trans (Nat.le_mul_of_pos_left s pos))
  have real (k : ℕ) : (((2 ^ s) ^ k : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) * s) := by norm_cast; rw [← pow_mul, mul_comm]
  have two {y z : ℝ} (h : y ≤ z) : (2 : ℝ) ^ (y * s) ≤ 2 ^ (z * s) := Real.rpow_le_rpow_of_exponent_le one_le_two (by gcongr)
  refine ⟨_, _, T, by rw [← pow_mul]; congr 1; ring, (Nat.cast_le (α := ℝ)).1 ?count, fun m b d shape thin f v =>
    (Nat.cast_le (α := ℝ)).1 ((remainder _ _ f v ?shape).trans ?rank)⟩
  case count =>
    refine (card_small_le_entropy θ0.le half.le ((Nat.floor_le (by positivity)).trans_eq (by rw [card_fin, mul_comm]))).trans ?_
    rw [real, card_fin, Nat.cast_mul, mul_right_comm]
    exact two (le_trans (by rw [mul_comm]; gcongr; exact le_max_right _ _) (Nat.le_ceil _))
  case shape =>
    rw [card_fin, card_fin, real, real, ← Real.rpow_add two_pos]
    exact (two shape).trans_eq (by push_cast; congr 1; ring)
  case rank =>
    have : (b + 3 * n : ℝ) ≤ d + gain := by exact_mod_cast thin
    rw [card_fin, real, real, ← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    exact le_trans (le_of_eq (by push_cast; congr 1; ring)) (two (y := b + 3 * n - γ * n) (by linarith))

end Lowering

/-- The reduction at one size. The identity factor has the size `t ^ (3 * n)`, and the noise has the rank `t ^ ρ`. -/
theorem HardBlocks.lowDegree {t a a₁ n l l₀ c ρ : ℕ} (hard : HardBlocks t (a₁ + 1) n l₀ c ε) (scale : Scale t (a₁ + l) ε)
    (S : Lowering (monomialsOf ι k) (Option (ι × F2)) (Fin (t ^ (a₁ + l₀))) (Fin (t ^ (l₀ + c))) (Fin (t ^ (3 * n)))
      (Fin (t ^ (a + l + 1))) (t ^ (l₀ + c + ρ)) (card (Fin (t ^ (l₀ + c))) * ε))
    (points : t ^ n ≤ card (ι → F2)) (few : card ι * card F2 + 1 ≤ t) (coefficients : card (Small ι k) ≤ t ^ n)
    (size : l₀ + 3 * n = l + c + 1) (noise : ρ + (3 * c + 4) = 3 * n)
    (tall : c ≤ a) (spare : a + 6 * c + 9 ≤ a₁) (large : 3 * n ≤ l₀) :
    HardSums (Fin (t ^ (a + l))) (Fin (t ^ (2 * c + 1))) (Fin (t ^ (l + 2 * c + 1))) (Fin (t ^ (l + c))) (monomialsOf ι k)
      (let N : ℝ := (t ^ (a₁ + l) : ℕ); removalError N (2 * (N * (N * ε)) + (N + 2) * (4 * √ε + ε))) := by
  have hε := scale.nonneg
  have : Nonempty (Fin (t ^ (2 * c + 1))) := ⟨⟨0, pow_pos scale.pos _⟩⟩
  have grouped := (HardErrors.mono hard le_rfl ((card_fin _).trans_le points) le_rfl le_rfl le_rfl le_rfl).grouped
    (Γ := Fin (t ^ (2 * c + 1))) (R' := Fin (t ^ (a₁ + l₀))) (by powers scale) (by powers scale)
  refine (Lowering.hardSums (g := t) (q := t ^ (l + c)) (n := t ^ (a₁ + l)) (grouped.mono (le_add_of_nonneg_right hε)) ?_ ?_
    (scale.lower.trans (le_add_of_nonneg_left (by positivity))) ?_ ?_ ?_ ?_ ?loss
    (le_trans scale.small ?small) scale.tiny ?_ ?_ ?_ ?_ S).enlarge ?_
  case loss => gcongr <;> powers scale
  case small =>
    exact le_add_of_nonneg_of_le (by positivity) ((le_add_of_nonneg_left (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_of_le (Nat.cast_nonneg _) one_le_two)))
  all_goals powers scale

/-- **The first part of a round.** If the `t ^ n` blocks are polynomially more than the block rows, they become `t ^ (η n)`
coefficients, and few rows are lost. -/
theorem polynomialDecoding (minRank : MinRankIsHard) {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ c, ∀ᶠ n : ℕ in atTop,
      ∀ a a₁ : ℕ, c ≤ a → a + 6 * c + 10 ≤ a₁ → a₁ ≤ x * n → BlockDecoding a₁ n c → PolynomialDecoding a n ⌈η * n⌉₊ c := by
  obtain ⟨η, η0, η1, approximation⟩ := Lowering.exists_approximation x0 x1
  refine ⟨η, η0, η1, fun c => ?_⟩
  filter_upwards [approximation (3 * c + 4), eventually_ge_atTop (c + 2)] with n approximation large a a₁ tall spare shape hard
  obtain ⟨l₁, hard⟩ := eventually_atTop.1 hard
  refine (eventually_ge_atTop (l₁ + 8 * n + 3 * c + 8)).mono fun l hl => ?_
  obtain ⟨l₀, size⟩ : ∃ l₀, l₀ + 3 * n = l + c + 1 := ⟨l + c + 1 - 3 * n, by omega⟩
  obtain ⟨ρ, noise⟩ : ∃ ρ, ρ + (3 * c + 4) = 3 * n := ⟨3 * n - (3 * c + 4), by omega⟩
  obtain ⟨a₁, rfl⟩ : ∃ k, a₁ = k + 1 := ⟨a₁ - 1, by omega⟩
  refine (hard l₀ (by omega)).reduce₂ (minRank.powers (a₁ + l)) (a₁ + l)
    (fun N ε => removalError N (2 * (N * (N * ε)) + (N + 2) * (4 * √ε + ε))) (fun _ _ _ _ => by unfold removalError; negligible) ?_
  filter_upwards [approximation, (by growth : ∀ᶠ s : ℕ in atTop, n * s * 2 + 1 ≤ 2 ^ s)]
    with s ⟨k, v, T, side, count, close⟩ few ε scale ε₁ le₁ hard ε₂ le₂ minRank
  subst side
  refine ⟨k, count, ?_⟩
  clear count
  have coefficients : card (Small (Fin (n * s)) k) ≤ (2 ^ s) ^ n := (card_subtype_le _).trans (by simp [← pow_mul, mul_comm])
  refine HardBlocks.lowDegree (HardErrors.weaken hard le₁) scale (.of (r := Fin ((2 ^ s) ^ ρ))
    (close _ _ _ (by push_cast at shape ⊢; linarith [c.cast_nonneg (α := ℝ)]) (by omega))
    (Pseudorandom.mono (by apply minRank <;> powers scale) le₂) (by powers scale))
    (by simp [← pow_mul, mul_comm]) (by simpa using few) coefficients size noise tall (by omega) (by omega)

end OneHardCode
