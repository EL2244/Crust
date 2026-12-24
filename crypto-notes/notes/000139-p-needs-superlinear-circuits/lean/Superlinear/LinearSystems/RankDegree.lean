import Superlinear.LinearSystems.Characters

/-! # Functions of a matrix whose Fourier coefficients have low rank (Section 21.2)

The rank of a character plays the part of a degree: it is subadditive under products. On a sum of `j` random matrices of
rank one, the mean of a function of degree `ρ` is a polynomial of degree `ρ` in `2 ^ (-j)`. Its constant term is the
mean on a uniform matrix, which can therefore be interpolated from small `j`.

The paper's Lemma 21.4 interpolates too, but in the size of a planted affine space of solutions. -/

noncomputable section
namespace Superlinear.LinearSystems
open Complexity Finset Matrix

variable {m : ℕ} {J : Type} [Fintype J]

/-! ## The degree -/

/-- `f` is a linear combination of characters of rank at most `ρ`. -/
def RankDegreeLE (f : Square m → ℝ) (ρ : ℕ) : Prop := f ∈ Submodule.span ℝ (character '' {Ξ : Square m | Ξ.rank ≤ ρ})

theorem rankDegreeLE_character {Ξ : Square m} {ρ : ℕ} (h : Ξ.rank ≤ ρ) : RankDegreeLE (character Ξ) ρ :=
  Submodule.subset_span ⟨Ξ, h, rfl⟩

namespace RankDegreeLE
variable {f g : Square m → ℝ} {ρ ρ' : ℕ}

theorem congr (h : RankDegreeLE f ρ) (same : ∀ M, g M = f M) : RankDegreeLE g ρ := funext same ▸ h

/-- Degrees add under products. -/
theorem mul (hf : RankDegreeLE f ρ) (hg : RankDegreeLE g ρ') : RankDegreeLE (fun M => f M * g M) (ρ + ρ') := by
  have product := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at product
  refine Submodule.span_mono ?_ product
  rintro _ ⟨_, ⟨Ξ, rank, rfl⟩, _, ⟨Ξ', rank', rfl⟩, rfl⟩
  exact ⟨Ξ + Ξ', (rank_add_le _ _).trans (Nat.add_le_add rank rank'), funext (character_add Ξ Ξ')⟩

/-- Linear combinations do not raise the degree. -/
theorem sum {I : Type} {f : I → Square m → ℝ} (S : Finset I) (a : I → ℝ) (h : ∀ i ∈ S, RankDegreeLE (f i) ρ) :
    RankDegreeLE (fun M => ∑ i ∈ S, a i * f i M) ρ :=
  RankDegreeLE.congr (Submodule.sum_smul_mem _ a h) fun M => by simp

end RankDegreeLE

/-- The test `M x = y` has degree one. It is the average over all `η` of the sign of `η · (M x + y)`. -/
theorem rankDegreeLE_test (x y : Word m) : RankDegreeLE (fun M => if M *ᵥ x = y then 1 else 0) 1 := by
  refine (RankDegreeLE.sum univ (fun η => bitSign (y ⬝ᵥ η) / 2 ^ m) fun η _ =>
    rankDegreeLE_character (rank_vecMulVec_le η x)).congr fun M => ?_
  have term (η : Word m) :
      bitSign (y ⬝ᵥ η) / 2 ^ m * character (vecMulVec η x) M = bitSign ((M *ᵥ x + y) ⬝ᵥ η) / 2 ^ m := by
    have form : ∑ i, vecMulVec η x i ⬝ᵥ M i = M *ᵥ x ⬝ᵥ η := by
      simp only [dotProduct, mulVec, vecMulVec_apply, sum_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [character, form, add_dotProduct, bitSign_add]
    ring
  simp only [term, ← sum_div, Cube.sum_bitSign_dotProduct, LinearBits.add_eq_zero, Fintype.card_fin]
  split_ifs <;> simp

/-! ## Interpolation -/

/-- The line through the points `(1, a)` and `(1 / B, b)` has the value `(B b - a) / (B - 1)` at zero, which is small
if `a` and `b` are. -/
theorem abs_extrapolation_le {a b B δ : ℝ} (large : 2 ≤ B) (ha : |a| ≤ δ) (hb : |b| ≤ 2 * δ) :
    |(B * b - a) / (B - 1)| ≤ 5 * δ := by
  have pos : 0 < B - 1 := by linarith
  rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
  calc |B * b - a| ≤ |B * b| + |a| := abs_sub _ _
    _ ≤ B * (2 * δ) + δ := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by linarith)) ha
    _ ≤ 5 * δ * (B - 1) := by linarith [mul_nonneg (sub_nonneg.2 large) ((abs_nonneg a).trans ha)]

/-- Let `∑ i, c i * X ^ ρ i` be a polynomial of degree at most `s` whose absolute value is at most `2 ^ j * ε` at each
point `X = 2 ^ (-j)`. Then that of its constant term is at most `5 ^ s * ε`. -/
theorem abs_constant_term_le (ρ : J → ℕ) (s : ℕ) (c : J → ℝ) (ε : ℝ) (degree : ∀ i, s < ρ i → c i = 0)
    (small : ∀ j : ℕ, |∑ i, c i * (1 / 2 ^ ρ i) ^ j| ≤ 2 ^ j * ε) :
    |∑ i, if ρ i = 0 then c i else 0| ≤ 5 ^ s * ε := by
  induction s generalizing c ε with
  | zero =>
    rw [sum_congr rfl fun i _ => ite_eq_left_iff.2 fun h => (degree i (by omega)).symm]
    simpa using small 0
  | succ s ih =>
    -- As in Richardson extrapolation, pass from `P(X)` to `(B P(X / 2) - P(X)) / (B - 1)` with `B = 2 ^ (s + 1)`.
    obtain ⟨B, hB⟩ : ∃ B : ℝ, 2 ^ (s + 1) = B := ⟨_, rfl⟩
    have large : 2 ≤ B := hB ▸ le_self_pow₀ (by norm_num) (by omega)
    obtain ⟨c', hc'⟩ : ∃ c' : J → ℝ, ∀ i, c' i = c i * ((B * (1 / 2 ^ ρ i) - 1) / (B - 1)) := ⟨_, fun _ => rfl⟩
    -- This keeps the constant term,
    have constant (i : J) : (if ρ i = 0 then c i else 0) = if ρ i = 0 then c' i else 0 := by
      split_ifs with zero
      · simp [hc', zero, show B - 1 ≠ 0 from ne_of_gt (by linarith)]
      · rfl
    -- removes the top degree,
    have lower (i : J) (high : s < ρ i) : c' i = 0 := by
      rcases (by omega : ρ i = s + 1 ∨ s + 1 < ρ i) with top | higher
      · rw [hc', top, hB, mul_one_div_cancel (by linarith), sub_self, zero_div, mul_zero]
      · rw [hc', degree i higher, zero_mul]
    -- and multiplies the bound on the values by 5.
    have values (j : ℕ) : |∑ i, c' i * (1 / 2 ^ ρ i) ^ j| ≤ 2 ^ j * (5 * ε) := by
      have difference : ∑ i, c' i * (1 / 2 ^ ρ i) ^ j =
          (B * ∑ i, c i * (1 / 2 ^ ρ i) ^ (j + 1) - ∑ i, c i * (1 / 2 ^ ρ i) ^ j) / (B - 1) := by
        rw [mul_sum, ← sum_sub_distrib, sum_div]
        exact sum_congr rfl fun i _ => by rw [hc']; generalize (1 / 2 ^ ρ i : ℝ) = z; ring
      rw [difference, mul_left_comm]
      exact abs_extrapolation_le large (small j) ((small (j + 1)).trans_eq (by ring))
    simpa only [constant, pow_succ, mul_assoc] using ih c' (5 * ε) lower values

/-- **A function of low degree that is small on matrices of low rank has a small mean.** -/
theorem RankDegreeLE.abs_mean_le {f : Square m → ℝ} {ρ : ℕ} {ε : ℝ} (h : RankDegreeLE f ρ)
    (small : ∀ j : ℕ, |(randomOuterSum (Fin j) m).ex f| ≤ 2 ^ j * ε) : |(unif (Square m)).ex f| ≤ 5 ^ ρ * ε := by
  obtain ⟨S, rank, c, hf⟩ := (Submodule.mem_span_image_iff_exists_fun ℝ).1 h
  have linear (μ : Law (Square m)) : μ.ex f = ∑ Ξ : S, c Ξ * μ.ex (character Ξ.1) := by
    rw [← hf, sum_fn, Law.ex_sum]
    exact sum_congr rfl fun Ξ _ => Law.ex_const_mul _ _ _
  have constant : (unif (Square m)).ex f = ∑ Ξ : S, if Ξ.1.rank = 0 then c Ξ else 0 := by
    simp only [linear, ex_character, Matrix.rank_eq_zero_iff, mul_ite, mul_one, mul_zero]
  have polynomial (j : ℕ) : (randomOuterSum (Fin j) m).ex f = ∑ Ξ : S, c Ξ * (1 / 2 ^ Ξ.1.rank) ^ j := by
    simp only [linear, ex_character_randomOuterSum, Fintype.card_fin]
  rw [constant]
  exact abs_constant_term_le (fun Ξ : S => Ξ.1.rank) ρ c ε (fun Ξ high => absurd (rank Ξ.2) (not_le.2 high))
    fun j => polynomial j ▸ small j

end Superlinear.LinearSystems
