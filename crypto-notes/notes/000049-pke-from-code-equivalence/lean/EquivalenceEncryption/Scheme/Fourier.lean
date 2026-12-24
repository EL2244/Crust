import EquivalenceEncryption.Scheme.Noise
import EquivalenceEncryption.Background.MonomialMatrices

/-! # The Fourier coefficients of a noisy table

The coefficient at `X` measures the bias of the weighted sum `⟨X, U⟩`. The clean table makes it zero unless `X` is a *relation*, a
matrix that maps `C` into `D`. The noise contributes one factor for each entry of `X`. -/

noncomputable section
namespace EquivalenceEncryption
open Finset Matrix
open ZMod (stdAddChar)
variable {G : Symmetry} {p : OddPrime} {n B : ℕ} {I : Instance p n} {M X : Table p n} {μ ν : Law (Table p n)}

/-! ## Weighted sums -/

theorem weightedSum_comm (X U : Table p n) : weightedSum X U = weightedSum U X := by simp only [weightedSum, mul_comm]

/-- A weighted sum, as a linear function of the table. -/
def weightedSumMap (X : Table p n) : Table p n →ₗ[𝔽 p] 𝔽 p where
  toFun := weightedSum X
  map_add' U V := by simp [weightedSum, mul_add, sum_add_distrib]
  map_smul' a U := by simp [weightedSum, mul_sum, mul_left_comm]

theorem weightedSum_add (X U V : Table p n) : weightedSum X (U + V) = weightedSum X U + weightedSum X V :=
  (weightedSumMap X).map_add U V

theorem weightedSum_sub (X U V : Table p n) : weightedSum X (U - V) = weightedSum X U - weightedSum X V :=
  (weightedSumMap X).map_sub U V

theorem smul_weightedSum (a : 𝔽 p) (X U : Table p n) : weightedSum (a • X) U = a * weightedSum X U := by
  simp [weightedSum, mul_sum, mul_assoc]

theorem forall_weightedSum_eq_zero : (∀ U, weightedSum X U = 0) ↔ X = 0 :=
  ⟨fun h => Matrix.ext fun i j => by simpa [weightedSum] using h (of fun k l => if k = i then if l = j then 1 else 0 else 0),
    fun h U => by subst h; simp [weightedSum]⟩

/-- Equation (7.1). The weights that sum every clean table to zero are the matrices that map `C` into `D`. -/
theorem relation_iff (hD : SelfDual I.2) : (∀ W ∈ cleanTables I, weightedSum X W = 0) ↔ I.1 ⬝ X ≤ I.2 := by
  have table (u v : Fin n → 𝔽 p) : weightedSum X (vecMulVec u v) = v ⬝ᵥ u ᵥ* X := by
    simp only [weightedSum, vecMulVec_apply, vecMul, dotProduct, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring)
  rw [imageCode_le_iff]
  refine ⟨fun h u hu => hD.mem_iff.2 fun v hv => table u v ▸ h _ (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩), fun h => ?_⟩
  refine (Submodule.span_le (p := LinearMap.ker (weightedSumMap X))).2 ?_
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact (table u v).trans (hD.dotProduct_eq_zero hv (h u hu))

/-! ## Fourier coefficients -/

/-- A linear function of a uniform vector has no bias, unless it is zero. -/
theorem cex_stdAddChar_linear {V : Type} [AddCommGroup V] [Module (𝔽 p) V] [Finite V] (f : V →ₗ[𝔽 p] 𝔽 p) {zero : Prop}
    [Decidable zero] (h : (∀ v, f v = 0) ↔ zero) : ((unif V).cex fun v => stdAddChar (f v)) = if zero then 1 else 0 := by
  classical
  have := Fintype.ofFinite V
  refine (charFun_unif (stdAddChar.compAddMonoidHom f.toAddMonoidHom)).trans (if_congr ?_ rfl rfl)
  simp [AddChar.eq_one_iff, ZMod.stdAddChar_eq_one_iff, ← h]

/-- The mean of `ω ^ ⟨X, U⟩`, for `U` drawn from `μ`. -/
def fourier (μ : Law (Table p n)) (X : Table p n) : ℂ := μ.cex fun U => stdAddChar (weightedSum X U)

theorem fourier_zero (μ : Law (Table p n)) : fourier μ 0 = 1 := by simp [fourier, weightedSum]

theorem fourier_unif (X : Table p n) : fourier (unif (Table p n)) X = if X = 0 then 1 else 0 :=
  cex_stdAddChar_linear (weightedSumMap X) forall_weightedSum_eq_zero

/-- Fourier inversion. -/
theorem mass_eq_fourier (μ : Law (Table p n)) (V : Table p n) :
    (μ.mass V : ℂ) = (unif (Table p n)).cex fun X => fourier μ X * stdAddChar (-weightedSum X V) := by
  have shift (X U : Table p n) :
      stdAddChar (weightedSum X U) * stdAddChar (-weightedSum X V) = stdAddChar (weightedSum (U - V) X) := by
    rw [← AddChar.map_add_eq_mul, weightedSum_comm (U - V), weightedSum_sub, sub_eq_add_neg]
  simp only [fourier, ← Law.cex_mul_const, shift]
  rw [Law.cex_comm, Law.mass_def, Law.pr_eq, ← Law.cex_ofReal]
  exact μ.cex_congr fun U => Eq.trans (by split_ifs <;> simp_all [sub_eq_zero]) (fourier_unif (U - V)).symm

theorem ext_fourier (h : ∀ X, fourier μ X = fourier ν X) : μ = ν :=
  Law.ext_mass fun V => Complex.ofReal_injective (by simp only [mass_eq_fourier, h])

open Classical in
/-- **The Fourier coefficients of a noisy table.** -/
theorem fourier_noisyTable (pos : 0 < B) (small : 2 * B < p.val) (hD : SelfDual I.2) (X : Table p n) :
    fourier (noisyTable B I) X = if I.1 ⬝ X ≤ I.2 then ∏ i, ∏ j, (noiseBias B (X i j) : ℂ) else 0 := by
  have clean : ((unif (cleanTables I)).cex fun W => stdAddChar (weightedSum X W.val)) = if I.1 ⬝ X ≤ I.2 then 1 else 0 :=
    cex_stdAddChar_linear (weightedSumMap X ∘ₗ (cleanTables I).subtype) (by rw [Subtype.forall]; exact relation_iff hD)
  have cells : ((((noise p B).iid (Fin n)).iid (Fin n)).cex fun E => stdAddChar (weightedSum X (of E))) =
      ∏ i, ∏ j, (noiseBias B (X i j) : ℂ) := by
    simp only [weightedSum, AddChar.map_sum_eq_prod, of_apply, ← cex_noise pos small, ← Law.cex_pi_prod]
  simp only [fourier, noisyTable, Law.cex_bind, Law.cex_map, weightedSum_add, AddChar.map_add_eq_mul, Law.cex_const_mul,
    Law.cex_mul_const, clean, cells, ite_mul, one_mul, zero_mul]

/-- At a multiple of a solution, the coefficient is that of a sum of `n` noise terms. -/
theorem fourier_noisyTable_smul (hG : G ≠ .monomial) (pos : 0 < B) (small : 2 * B < p.val) (hC : SelfDual I.1)
    (secret : Solves G I M) (a : 𝔽 p) : fourier (noisyTable B I) (a • M) = (noiseBias B a : ℂ) ^ n := by
  rw [fourier_noisyTable pos small (secret.selfDual hG hC), ite_eq_left ((imageCode_smul_le ..).trans secret.2.le)]
  obtain ⟨π, d, hd, rfl⟩ := secret.1
  have row (i : Fin n) : ∏ j, (noiseBias B ((a • monomialMatrix π d) i j) : ℂ) = noiseBias B a := by
    rw [Fintype.prod_eq_single (π i) fun j ne => by simp [monomialMatrix_apply, ne, noiseBias_zero pos small]]
    rcases (hd i).sign hG with sign | sign <;> simp [monomialMatrix_apply, sign, noiseBias_neg]
  rw [prod_congr rfl fun i _ => row i, prod_const, card_univ, Fintype.card_fin]

end EquivalenceEncryption
