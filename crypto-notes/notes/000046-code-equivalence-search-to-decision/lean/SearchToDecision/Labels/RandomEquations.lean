import SearchToDecision.Codes.LowWeight
import Shared.Algebra.Counting.RandomMatrix
import Shared.LinearAlgebra.Rank
import Shared.LinearAlgebra.Blocks

/-!
# Linear equations in a random matrix

The proof that random codes are rigid is a union bound over linear equations. This file has the two halves of such a bound: how
unlikely one equation is, and how many matrices there are to choose from. All bounds are powers of `q`.
-/

noncomputable section
namespace SearchToDecision
open Matrix
open Fintype (card)

variable {F α ρ ι κ : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [Fintype κ]

theorem two_le_card_field : (2 : ℝ) ≤ card F := Nat.ofNat_le_cast.2 Fintype.one_lt_card

theorem card_zpow_mono {a b : ℤ} (le : a ≤ b) : (card F : ℝ) ^ a ≤ (card F : ℝ) ^ b :=
  zpow_le_zpow_right₀ (one_le_two.trans two_le_card_field) le

theorem card_zpow_add (a : ℕ) (b : ℤ) : (card F : ℝ) ^ (a + b) = (card F : ℝ) ^ a * (card F : ℝ) ^ b := by
  rw [zpow_add₀ (by positivity), zpow_natCast]

omit [Field F] in
theorem natCard_matrix : Nat.card (Matrix ρ ι F) = card F ^ (card ρ * card ι) := by simp [Matrix, Nat.card_fun, pow_mul']

/-! ## One equation -/

theorem pr_eq_of_surjective {Ω V : Type} [AddGroup Ω] [Finite Ω] [AddGroup V] [Finite V] (e : Ω → V)
    (add : ∀ x y, e (x + y) = e x + e y) (onto : e.Surjective) (v : V) : ℙ[ω : Ω, e ω = v] = 1 / Nat.card V :=
  (pr_unif_comp (law_of_surjective (AddMonoidHom.mk' e add) onto) (· = v)).trans (mass_unif' v)

theorem pr_matrix_eq (e : Matrix ρ ι F → Matrix κ ι F) (add : ∀ x y, e (x + y) = e x + e y) (onto : e.Surjective)
    (R : Matrix κ ι F) : ℙ[Y : Matrix ρ ι F, e Y = R] = (card F : ℝ) ^ (-(card κ * card ι : ℕ) : ℤ) := by
  rw [pr_eq_of_surjective e add onto, natCard_matrix, _root_.zpow_neg, zpow_natCast, one_div, Nat.cast_pow]

/-- Independent combinations of the rows of `Y` are uniform. -/
theorem pr_rows_eq_le (U : Matrix κ ρ F) (R : Matrix κ ι F) :
    ℙ[Y : Matrix ρ ι F, U.rank = card κ ∧ U * Y = R] ≤ (card F : ℝ) ^ (-(card κ * card ι : ℕ) : ℤ) := by
  classical
  by_cases full : U.rank = card κ
  · obtain ⟨V, hV⟩ := rank_eq_card_height_iff_exists_right_inverse.1 full
    exact (Law.pr_mono _ fun _ h => h.2).trans_eq (pr_matrix_eq (U * ·) (Matrix.mul_add U)
      (fun R => ⟨V * R, by simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]⟩) R)
  · rw [Law.pr_eq_zero _ fun _ h => full h.1]
    positivity

theorem pr_vecMul_eq_le {S : Matrix ρ ι F} {r : ℕ} (rank : r ≤ S.rank) (v : ι → F) :
    ℙ[u : ρ → F, u ᵥ* S = v] ≤ 1 / (card F : ℝ) ^ r := by
  obtain ⟨c, hc⟩ := exists_cols_rank_eq rank
  obtain ⟨N, hN⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (hc.trans (Fintype.card_fin r).symm)
  calc ℙ[u : ρ → F, u ᵥ* S = v]
      ≤ ℙ[u : ρ → F, u ᵥ* S.submatrix id c = v ∘ c] := Law.pr_mono _ fun u same => same ▸ rfl
    _ = 1 / Nat.card (Fin r → F) := pr_eq_of_surjective (· ᵥ* S.submatrix id c) (add_vecMul _)
        (fun w => ⟨w ᵥ* N, by simp only [vecMul_vecMul, hN, vecMul_one]⟩) _
    _ = 1 / (card F : ℝ) ^ r := by simp

/-! ## Union bounds -/

theorem pr_exists_le_zpow {τ : Type} [Finite τ] (μ : Law α) {E : τ → α → Prop} {a : ℕ} {e : ℤ} (few : Nat.card τ ≤ card F ^ a)
    (rare : ∀ i, μ.pr (E i) ≤ (card F : ℝ) ^ e) : (μ.pr fun x => ∃ i, E i x) ≤ (card F : ℝ) ^ (a + e) := by
  have := Fintype.ofFinite τ
  grw [μ.pr_exists_le_card_mul_const rare, Fintype.card_eq_nat_card, few, card_zpow_add, Nat.cast_pow]

theorem pr_exists_matrix_le {μ : Law α} {E : Matrix ρ ι F → α → Prop} {e : ℤ} (rare : ∀ A, μ.pr (E A) ≤ (card F : ℝ) ^ e) :
    (μ.pr fun x => ∃ A, E A x) ≤ (card F : ℝ) ^ ((card ρ * card ι : ℕ) + e) :=
  pr_exists_le_zpow μ natCard_matrix.le rare

variable [DecidableEq F]

/-- Every row has low weight. -/
def SparseRows (g : ℕ) (A : Matrix ρ ι F) : Prop := ∀ r, LowWeight g (A r)

theorem pr_exists_sparse_le {μ : Law α} {E : Matrix ρ ι F → α → Prop} {g m : ℕ} {e : ℤ} (few : lowWeightCount F ι g ≤ card F ^ m)
    (rare : ∀ A, μ.pr (E A) ≤ (card F : ℝ) ^ e) :
    (μ.pr fun x => ∃ A, SparseRows g A ∧ E A x) ≤ (card F : ℝ) ^ ((m * card ρ : ℕ) + e) := by
  have count : Nat.card (ρ → {v : ι → F // LowWeight g v}) ≤ card F ^ (m * card ρ) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ρ), pow_mul]
    exact Nat.pow_le_pow_left few _
  refine le_trans (μ.pr_mono ?_) (pr_exists_le_zpow μ count fun A => rare (of fun r => (A r).1))
  rintro x ⟨A, sparse, holds⟩
  exact ⟨fun r => ⟨A r, sparse r⟩, holds⟩

/-! ## The equations that a rigid code does not satisfy -/

variable [DecidableEq ι]

/-- Outside a few dropped columns, the row operation `S` has the same effect on `Y` as the sparse column operation `Z`. -/
structure SparseAction (g : ℕ) (Y : Matrix ρ ι F) (S : Matrix ρ ρ F) (Z : Matrix ι ι F) : Prop where
  rows : SparseRows g Z
  columns : SparseRows g Zᵀ
  same_effect : ∃ drop : ι → F, LowWeight g drop ∧ S * Y - S * Y * diagonal drop = Y * Z

omit [Fintype F] [Fintype κ] in
/-- So `S` and `Z` have the same effect on any words of the code, up to errors of low weight. -/
theorem SparseAction.on_words {g : ℕ} {Y : Matrix ρ ι F} {S : Matrix ρ ρ F} {Z : Matrix ι ι F} (action : SparseAction g Y S Z)
    (X : Matrix κ ρ F) : ∃ R, SparseRows g R ∧ X * S * Y = X * Y * Z + R := by
  obtain ⟨drop, low, same⟩ := action.same_effect
  refine ⟨X * S * Y * diagonal drop, fun r => le_trans (Nat.mul_le_mul_left g ?_) low, ?_⟩
  · rw [show (X * S * Y * diagonal drop) r = fun j => (X * S * Y) r j * drop j from funext fun j => mul_diagonal ..]
    exact hammingNorm_comp_le_hammingNorm (fun j x => (X * S * Y) r j * x) fun _ => mul_zero _
  · rw [Matrix.mul_assoc X Y, ← same]
    simp only [Matrix.mul_sub, Matrix.mul_assoc, sub_add_cancel]

end SearchToDecision
