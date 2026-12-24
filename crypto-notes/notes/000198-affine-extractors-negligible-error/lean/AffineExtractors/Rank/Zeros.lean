import AffineExtractors.Rank.Exterior
import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Probability.Basic

/-!
# The number of ones is at least a rank

This is Lemma 7.2. Wherever `Q` vanishes, all its multiples vanish with it. So if `Q` has many multiples that are
linearly independent as functions on the cube, it is nonzero in many places. And multiples are independent as functions
if their leading forms are independent under the rule `y² = 0`.

For the last step the paper reduces `y²` to `y`. We quote the Combinatorial Nullstellensatz instead.
-/

noncomputable section

namespace AffineExtractors

open Exterior Finset Module MvPolynomial

variable {σ 𝕃 : Type} [Field 𝕃] {Q G : MvPolynomial σ 𝕃} {D d : ℕ}

/-- The leading form of a product is the product of the leading forms. -/
theorem homogeneousComponent_mul_of_le (hQ : Q.totalDegree ≤ D) (hG : G.totalDegree ≤ d) :
    homogeneousComponent (D + d) (Q * G) = homogeneousComponent D Q * homogeneousComponent d G := by
  rw [homogeneousComponent_mul]
  refine sum_eq_single_of_mem (D, d) (mem_antidiagonal.2 rfl) fun (i, j) mem ne => ?_
  obtain h | h : D < i ∨ d < j := by
    simp only [HasAntidiagonal.mem_antidiagonal, ne_eq, Prod.mk.injEq] at mem ne
    omega
  · rw [homogeneousComponent_eq_zero _ Q (hQ.trans_lt h), zero_mul]
  · rw [homogeneousComponent_eq_zero _ G (hG.trans_lt h), mul_zero]

variable [Algebra 𝔽₂ 𝕃]

/-- The value at a string of bits of a polynomial whose coefficients lie in a larger field. -/
abbrev evalBits (x : σ → 𝔽₂) : MvPolynomial σ 𝕃 →+* 𝕃 := eval fun i => algebraMap 𝔽₂ 𝕃 (x i)

variable [Fintype σ]

/-- If a polynomial vanishes on the cube, then its leading form vanishes under the rule `y² = 0`. -/
theorem Exterior.leading_eq_zero (degree : Q.totalDegree ≤ D) (vanishes : ∀ x, evalBits x Q = 0) :
    reduce (homogeneousComponent D Q) = 0 := reduce_eq_zero_iff.2 fun S => by
  classical
  rw [coeff_homogeneousComponent, ite_eq_right_iff]
  refine fun top => by_contra fun ne => ?_
  obtain ⟨y, bits, nonzero⟩ := combinatorial_nullstellensatz_exists_eval_nonzero Q _ ne
    (le_antisymm (degree.trans top.ge) (le_totalDegree (MvPolynomial.mem_support_iff.2 ne))) (fun _ => {0, 1})
    fun i => (S i).toNat_lt.trans_eq (card_pair zero_ne_one).symm
  have bit (i) : ∃ b, algebraMap 𝔽₂ 𝕃 b = y i := by
    obtain h | h : y i = 0 ∨ y i = 1 := by simpa using bits i
    exacts [⟨0, by rw [h, map_zero]⟩, ⟨1, by rw [h, map_one]⟩]
  choose x hx using bit
  exact nonzero (funext hx ▸ vanishes x)

/-- Multiples of `Q` by forms `μ j` are linearly independent as functions if their leading forms are independent, since
a relation among the functions is, in its highest degree, a relation among the leading forms. -/
theorem multiples_independent {ι : Type} [Fintype ι] {μ : ι → MvPolynomial σ 𝕃} {d : ι → ℕ}
    (form : ∀ j, (μ j).IsHomogeneous (d j)) (degree : Q.totalDegree ≤ D)
    (leading : LinearIndependent 𝕃 fun j => reduce (homogeneousComponent D Q) * reduce (μ j)) :
    LinearIndependent 𝕃 fun j (x : {x // evalBits x Q ≠ 0}) => evalBits x.val (Q * μ j) := by
  classical
  refine Fintype.linearIndependent_iff.2 fun c relation j₀ => by_contra fun ne => ?_
  obtain ⟨top, used, highest⟩ := exists_max_image {j | c j ≠ 0} d ⟨j₀, by simpa using ne⟩
  have low : (∑ j, c j • μ j).totalDegree ≤ d top := totalDegree_finsetSum_le fun j _ => by
    by_cases zero : c j = 0
    · simp [zero]
    · exact ((form j).smul _).totalDegree_le.trans (highest j (by simpa using zero))
  have zero := leading_eq_zero (totalDegree_mul_le degree low) fun x => by
    by_cases hx : evalBits x Q = 0
    · rw [map_mul, hx, zero_mul]
    · simpa only [mul_sum, mul_smul_comm, map_sum, smul_eval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] using congrFun relation ⟨x, hx⟩
  refine (mem_filter.1 used).2 <| (ite_eq_left rfl).symm.trans <|
    Fintype.linearIndependent_iff.1 leading (fun j => if d top = d j then c j else 0) (Eq.trans ?_ zero) top
  rw [homogeneousComponent_mul_of_le degree low, map_sum, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, homogeneousComponent_of_mem (form j)]
  split_ifs <;> simp

/-- **Lemma 7.2.** A polynomial is nonzero with probability at least `ρ` of its leading form. -/
theorem ρ_le_pr_ne_zero (degree : Q.totalDegree ≤ D) :
    ρ (homogeneousComponent D Q) ≤ (unif (σ → 𝔽₂)).pr fun x => evalBits x Q ≠ 0 := by
  classical
  let multiply := LinearMap.mulLeft 𝕃 (reduce (homogeneousComponent D Q))
  obtain ⟨S, leading⟩ := exists_linearIndependent_comp_of_le_finrank (K := 𝕃) (multiply ∘ basis σ 𝕃)
    (d := finrank 𝕃 (LinearMap.range multiply))
    (by rw [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_top])
  simp only [Function.comp_def, basis_apply] at leading
  have many := (multiples_independent (fun j => isHomogeneous_monomial _ rfl) degree leading).fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_fintype_fun_eq_card, Fintype.card_subtype] at many
  rw [pr_unif, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 many) (by positivity)

end AffineExtractors
