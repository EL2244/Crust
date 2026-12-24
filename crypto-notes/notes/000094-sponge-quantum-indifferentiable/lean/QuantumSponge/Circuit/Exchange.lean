import QuantumSponge.Hashing.Amplitudes
import Shared.Quantum.Permutation.Compression

/-! # Exchanging a basis state with a uniform superposition

Both compression operators exchange an empty register with the uniform superposition of its possible contents. Such an operator
depends only on the number of the contents. To apply it, one needs to prepare their uniform superposition exactly. The paper does
this bit by bit. Here it is one round of amplitude amplification, with the phase chosen so that it does not overshoot. -/

noncomputable section
namespace QuantumSponge.Circuit
open Matrix Shared.Quantum Finset
open scoped Kronecker
variable {K K' : Type} [Fintype K] [Fintype K']

theorem through_kronecker (U : Op K) (V : Op K') (F : K × K' → K × K' → ℂ) (x : K × K') :
    through (U ⊗ₖ V) F x = through U (fun i k => through V (fun j l => F (i, j) (k, l)) x.2) x.1 := by
  simp only [through, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_)
  show _ * (U k i * V l j) * (U i x.1 * V j x.2) = _
  ring

variable [DecidableEq K] [DecidableEq K']

/-- On `o` and `s`, the operator `U` is the reflection that exchanges |o⟩ with the uniform superposition of `s`. -/
def Exchanges (U : Op K) (o : K) (s : Finset K) : Prop :=
  ∀ k ∈ insert o s, ∀ F : K → ℂ, ∑ j, F j * U j k =
    F k - (F o - (((√(#s : ℝ))⁻¹ : ℝ) : ℂ) * ∑ j ∈ s, F j) * if k = o then 1 else -(((√(#s : ℝ))⁻¹ : ℝ) : ℂ)

theorem exchanges_reflection {o : K} {s : Finset K} (out : o ∉ s) :
    Exchanges (1 - ketbra (ket o - uniformOver s) (ket o - uniformOver s)) o s := by
  intro k hk F
  have entry : star ((ket o - uniformOver s) k) = if k = o then 1 else -(((√(#s : ℝ))⁻¹ : ℝ) : ℂ) := by
    rcases mem_insert.1 hk with rfl | mem
    · simp [uniformOver, out]
    · simp [uniformOver, ket_def, mem, ne_of_mem_of_not_mem mem out]
  have inner : ∑ j, F j * (ket o - uniformOver s) j = F o - (((√(#s : ℝ))⁻¹ : ℝ) : ℂ) * ∑ j ∈ s, F j := by
    rw [mul_comm, sum_mul]
    simp [mul_sub, ket_def, uniformOver]
  simp only [Matrix.sub_apply, ketbra_apply, entry, mul_sub (F _) ((1 : Op K) _ _), sum_sub_distrib, ← mul_assoc, ← sum_mul, inner]
  simp [Matrix.one_apply]

theorem exchanges_compressAlong {f : K → K} (idem : ∀ k, f (f k) = f k) {o : K} (some : (extensions f o).Nonempty) :
    Exchanges (compressAlong f) o (extensions f o) := by
  intro k hk F
  have base : f k = o := (mem_insert.1 hk).elim (fun eq => (congrArg f eq).trans (eq_of_extensions_nonempty idem some))
    fun h => (mem_extensions.1 h).1
  have symm (j) : F j * compressAlong f j k = compressAlong f k j * F j := by
    rw [mul_comm, ← star_compressAlong_apply, ← conjTranspose_apply, conjTranspose_compressAlong]
  refine ((sum_congr rfl fun j _ => symm j).trans (compressAlong_mulVec idem F k)).trans ?_
  simp only [base, ite_eq_left some, extensionAmp, @eq_comm _ o]

/-- The names of the contents do not matter. -/
theorem Exchanges.through {U : Op K} {V : Op K'} {o k : K} {s : Finset K} (hU : Exchanges U o s) (name : K → K')
    (hV : Exchanges V (name o) (s.image name)) (inj : Set.InjOn name (insert o s : Finset K)) (hk : k ∈ insert o s)
    {F : K → K → ℂ} {G : K' → K' → ℂ} (same : ∀ j ∈ insert o s, ∀ k ∈ insert o s, F j k = G (name j) (name k)) :
    through U F k = through V G (name k) := by
  have injOn : Set.InjOn name s := inj.mono (coe_subset.2 (subset_insert o s))
  have once (k) (hk : k ∈ insert o s) (F : K → ℂ) (G : K' → ℂ) (same : ∀ j ∈ insert o s, F j = G (name j)) :
      ∑ j, F j * U j k = ∑ j, G j * V j (name k) := by
    have empty : name k = name o ↔ k = o := inj.eq_iff hk (mem_insert_self _ _)
    rw [hU k hk, hV _ (image_insert name o s ▸ mem_image_of_mem name hk), card_image_of_injOn injOn, sum_image injOn, same k hk,
      same o (mem_insert_self _ _), sum_congr rfl fun j hj => same j (mem_insert_of_mem hj)]
    simp only [empty]
  exact once k hk _ _ fun j hj => once j hj _ _ (same j hj)

/-- Multiplies the basis states in `s` by `ω`. -/
def phaseOn (s : Finset K) (ω : ℂ) : Op K := diagonal fun k => if k ∈ s then ω else 1

theorem isUnitary_phaseOn (s : Finset K) {ω : ℂ} (h : ‖ω‖ = 1) : IsUnitary (phaseOn s ω) :=
  isUnitary_diagonal fun _ => by split_ifs <;> simp [h]

omit [Fintype K] in
theorem conjTranspose_phaseOn (s : Finset K) (ω : ℂ) : (phaseOn s ω)ᴴ = phaseOn s (star ω) :=
  (diagonal_conjTranspose _).trans (congrArg diagonal (funext fun k => by by_cases h : k ∈ s <;> simp [h]))

/-- If `A` prepares a uniform superposition of which `s` is at least a quarter, one round turns it into that of `s`. -/
theorem exists_amplification {A : Op K} (hA : IsReflection A) {o : K} {s all : Finset K} (start : A *ᵥ ket o = uniformOver all)
    (sub : s ⊆ all) (some : 0 < #s) (quarter : #all ≤ 4 * #s) :
    ∃ ω γ : ℂ, ‖ω‖ = 1 ∧ ‖γ‖ = 1 ∧ (phaseOn univ γ * A * phaseOn {o} ω * A * phaseOn s ω * A) *ᵥ ket o = uniformOver s := by
  have pos : (0 : ℝ) < #s := by exact_mod_cast some
  have pos' : (0 : ℝ) < #all := by exact_mod_cast some.trans_le (card_le_card sub)
  obtain ⟨ρ, ρ0, hρ, scale⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ^ 2 = #s / #all ∧ (√(#all : ℝ))⁻¹ = ρ * (√(#s : ℝ))⁻¹ :=
    ⟨√(#s : ℝ) / √(#all : ℝ), by positivity, by rw [div_pow, Real.sq_sqrt pos.le, Real.sq_sqrt pos'.le], by field_simp⟩
  obtain ⟨ω, unit, root⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ((ω - 1) * ρ) ^ 2 = -ω := by
    have big : 1 ≤ 4 * ρ ^ 2 := by rw [hρ, ← mul_div_assoc, le_div_iff₀ pos', one_mul]; exact_mod_cast quarter
    obtain ⟨x, hx⟩ : ∃ x : ℝ, 2 * ρ ^ 2 * (1 - x) = 1 := ⟨1 - 1 / (2 * ρ ^ 2), by field_simp; ring⟩
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y ^ 2 = 1 - x ^ 2 := ⟨_, Real.sq_sqrt (by
      have : x ≤ 1 := by nlinarith
      have : -1 ≤ x := by nlinarith
      nlinarith)⟩
    refine ⟨x + y * Complex.I, by rw [Complex.norm_add_mul_I, hy]; simp, ?_⟩
    have hx' : 2 * (ρ : ℂ) ^ 2 * (1 - x) = 1 := by exact_mod_cast hx
    have hy' : (y : ℂ) ^ 2 = 1 - x ^ 2 := by exact_mod_cast hy
    linear_combination -(x + y * Complex.I) * hx' - (ρ : ℂ) ^ 2 * hy' + (ρ : ℂ) ^ 2 * y ^ 2 * Complex.I_sq
  have final : ‖(ω - 1) * ρ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, root, norm_neg, unit])
  have mark : phaseOn s ω *ᵥ uniformOver all = uniformOver all + ((ω - 1) * ρ) • uniformOver s := by
    funext k
    by_cases h : k ∈ s
    · simp only [phaseOn, mulVec_diagonal, uniformOver, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ite_eq_left h, ite_eq_left (sub h), scale,
        Complex.ofReal_mul]
      ring
    · simp [phaseOn, mulVec_diagonal, uniformOver, h]
  have reflect (χ : Ket K) : A *ᵥ phaseOn {o} ω *ᵥ A *ᵥ χ = χ + ((ω - 1) * braket (uniformOver all) χ) • uniformOver all := by
    have shift : phaseOn {o} ω *ᵥ A *ᵥ χ = A *ᵥ χ + ((ω - 1) * (A *ᵥ χ) o) • ket o := by
      funext k
      rw [phaseOn, mulVec_diagonal]
      by_cases h : k = o <;> simp [ket_def, h, sub_mul]
    rw [shift, mulVec_add, mulVec_mulVec, hA.mul_self, one_mulVec, mulVec_smul, ← start, braket_mulVec_left, hA.hermitian, braket_ket_left]
  have self : braket (uniformOver all) (uniformOver all) = 1 := start ▸ (hA.isUnitary.isState_mulVec (isState_ket o)).braket_self
  have overlap : braket (uniformOver all) (uniformOver s) = ρ := by
    have each (k) : star (uniformOver all k) * uniformOver s k = if k ∈ s then ((ρ * (#s : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
      by_cases h : k ∈ s
      · simp only [uniformOver, ite_eq_left h, ite_eq_left (sub h)]
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, scale, mul_assoc, ← mul_inv, Real.mul_self_sqrt pos.le]
      · simp [uniformOver, h]
    have : (#s : ℂ) ≠ 0 := by exact_mod_cast some.ne'
    simp only [braket_def, each, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨ω, ((ω - 1) * ρ)⁻¹, unit, by rw [norm_inv, final, inv_one], funext fun k => ?_⟩
  simp only [← mulVec_mulVec]
  rw [start, mark, reflect, braket_add_right, braket_smul_right, self, overlap, phaseOn, mulVec_diagonal, ite_eq_left (mem_univ k),
    inv_mul_eq_iff_eq_mul₀ (norm_ne_zero_iff.1 (by rw [final]; exact one_ne_zero))]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination uniformOver all k * root

end QuantumSponge.Circuit
