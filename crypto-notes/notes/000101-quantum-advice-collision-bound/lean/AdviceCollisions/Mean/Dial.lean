import AdviceCollisions.Mean.MixedMean
import CollisionMemory.Dial.Coefficients

/-!
# The dial of a mixture (Definition 6.6 and Lemmas 6.7 and 6.9)

The paper represents a state `G` at every setting by a vector `G[θ]` in one Fock space. We only need the inner products of these
vectors, and so we give the dial by its matrix elements between characters, as in `CollisionMemory/Dial/Basic`. The *size* of a
state is `‖G[θ]‖`, we write `χ''[θ] χ[α]` for the Poisson product at the setting `θ`, and `IsGram` says that some numbers are the
inner products of a family of vectors.

Clusters of `m` times the usual size at the setting `θ` are usual clusters at the setting `√m θ`. Clusters of different values and
kinds are independent, so their exponents add. Thus the identities for a mixture follow from those for a single size.
-/

noncomputable section
namespace AdviceCollisions.Mixture
open Finset ComplexConjugate Shared.Quantum CollisionMemory
variable {X Γ Kind E : Type} [Fintype Kind] (p : Mixture Γ Kind)

/-- The paper's `τ`, for the clusters with the value `z.1` and of the kind `z.2`. -/
def scale (z : Γ × Kind) : ℝ := √(p.size z.1 z.2)

theorem scale_pos (z : Γ × Kind) : 0 < p.scale z := Real.sqrt_pos.2 (p.size_pos _ _)

theorem scale_sq (z : Γ × Kind) : p.scale z ^ 2 = p.size z.1 z.2 := Real.sq_sqrt (p.size_pos _ _).le

variable [Fintype X] [DecidableEq X] [Fintype Γ] [LinearOrder Γ] [Nonempty Γ] [Fintype E] (c : Clusters Γ)

/-- The mean number of such clusters that a position joins. -/
def rate (z : Γ × Kind) : ℝ := c.rate z.1 * p.weight z.2

theorem rate_nonneg (z : Γ × Kind) : 0 ≤ p.rate c z := mul_nonneg (c.rate_nonneg _) (p.weight_nonneg _)

/-- A cluster of size `m` may cost `exp (m / 5)`, and the total is still a constant. -/
theorem sum_rate_mul_exp_le {c : Clusters Γ} (rates : ∀ y, c.rate y ≤ 2 / Fintype.card Γ) :
    ∑ z, p.rate c z * Real.exp (p.scale z ^ 2 / 5) ≤ 4 := by
  have card_pos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 Fintype.card_pos
  simp only [Fintype.sum_prod_type, rate, scale_sq, mul_assoc, ← mul_sum]
  calc _ ≤ ∑ _y : Γ, (2 / Fintype.card Γ * 2 : ℝ) := sum_le_sum fun y _ =>
        (mul_le_mul_of_nonneg_left (p.light y) (c.rate_nonneg y)).trans (mul_le_mul_of_nonneg_right (rates y) zero_le_two)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ card_pos.ne']; norm_num

/-! ## The dial -/

/-- The pairing `(χ'[β], χ[α])`, for the characters with the thresholds `a'` and `a`. -/
def pairKernel (β α : ℂ) (a' a : X → Γ) : ℂ :=
  c.prior (a' ⊓ a) * Complex.exp (∑ z, p.rate c z *
    pairExponent (p.scale z * β) (p.scale z * α) (exposed a' z.1) (exposed a z.1))

/-- The matrix element `(χ'[β], χ''[θ] χ[α])`, for the characters with the thresholds `a'`, `b` and `a`. -/
def tripleKernel (β θ α : ℂ) (a' b a : X → Γ) : ℂ :=
  c.prior (a' ⊓ b ⊓ a) * Complex.exp (∑ z, p.rate c z *
    tripleExponent (p.scale z * β) (p.scale z * θ) (p.scale z * α) (exposed a' z.1) (exposed b z.1) (exposed a z.1))

/-- **A real setting describes an experiment:** the matrix elements are the inner products of the vectors `χ''[θ] χ[α]`. This is
known for each kind of cluster at nonzero settings, and we pass to the limit. -/
theorem isGram_tripleKernel (θ : ℝ) :
    IsGram fun u v : ℂ × (X → Γ) × (X → Γ) => p.tripleKernel c (conj u.1) θ v.1 u.2.2 (u.2.1 ⊓ v.2.1) v.2.2 := by
  refine IsGram.mul ((c.isGram_prior.comp fun u : ℂ × (X → Γ) × (X → Γ) => u.2.1 ⊓ u.2.2).congr fun u v => ?_) ?_
  · simp only [inf_assoc, inf_left_comm u.2.2]
  refine IsGram.of_tendsto (fun n => ?_) fun u v => (Complex.continuous_exp.tendsto _).comp
    (tendsto_finsetSum _ fun z _ => (tendsto_tripleExponent _ _ _ _ _ _).const_mul _)
  have real (z : Γ × Kind) : ∃ θ' : ℝ, near (p.scale z * θ) n = θ' := by
    rw [← Complex.ofReal_mul, near]
    split_ifs <;> exact ⟨_, rfl⟩
  choose θ' eq using real
  refine (IsLogGram.sum (fun z => (isLogGram_tripleExponent (θ := θ' z) (eq z ▸ near_ne_zero _ n)).comp
    fun u : ℂ × (X → Γ) × (X → Γ) => (⟨near (p.scale z * u.1) n, near_ne_zero _ _⟩, exposed u.2.1 z.1, exposed u.2.2 z.1))
      (p.rate_nonneg c)).exp.congr fun u v => ?_
  simp only [eq, ← near_conj, map_mul, Complex.conj_ofReal, exposed_inf, Function.comp_apply]

variable (X) in
/-- The dial whose clusters have the rates `c` and the sizes `p`. -/
def dial : Dial (X → Γ) where
  pair β α := characters.constr ℂ fun a' => characters.constr ℂ fun a => p.pairKernel c β α a' a
  triple β θ α :=
    characters.constr ℂ fun a' => characters.constr ℂ fun b => characters.constr ℂ fun a => p.tripleKernel c β θ α a' b a
  entire v u g := by
    simp only [Clusters.constr_apply₃, tripleKernel]
    fun_prop
  pair_one β α := by
    simp only [Clusters.constr_apply₂, mul_assoc, ← mul_sum, sum_hat_one]
    simp [pairKernel, c.prior_highest, exposed_highest, pairExponent_empty]
  triple_one β θ α v g := by
    have inf_highest (a : X → Γ) : a ⊓ highest = a := inf_eq_left.2 fun j => le_highest _ j
    simp only [Clusters.constr_apply₂, Clusters.constr_apply₃, mul_assoc, ← mul_sum, sum_hat_one]
    simp only [tripleKernel, pairKernel, exposed_highest, tripleExponent_empty, inf_highest]
  triple_self β θ v u g := by
    simp only [Clusters.constr_apply₂, Clusters.constr_apply₃, mul_assoc, ← mul_sum, sum_hat_product]
    simp only [tripleKernel, pairKernel, exposed_inf, tripleExponent_self, inf_assoc]
  positive θ u := by
    refine ((p.isGram_tripleKernel c θ).combination
      (fun (v : ℂ × ((X → Γ) → ℂ)) (k : (X → Γ) × (X → Γ)) => hat u k.1 * hat v.2 k.2) fun v k => (v.1, k)).congr fun v w => ?_
    simp only [Clusters.constr_apply₃, sum_hat_product, hat_star, Fintype.sum_prod_type]
    simp only [mul_sum, map_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_eq (β α : ℂ) (v g : (X → Γ) → ℂ) :
    (p.dial X c).pair β α v g = ∑ a', ∑ a, hat v a' * hat g a * p.pairKernel c β α a' a := Clusters.constr_apply₂ _ v g

theorem triple_eq (β θ α : ℂ) (v u g : (X → Γ) → ℂ) :
    (p.dial X c).triple β θ α v u g = ∑ a', ∑ b, ∑ a, hat v a' * hat u b * hat g a * p.tripleKernel c β θ α a' b a :=
  (Clusters.constr_apply₃ _ v u g).trans (by simp only [mul_sum, mul_assoc])

/-! ## The mean -/

/-- The mean of `φ` is the component of `φ[θ]` along the constant function. -/
theorem mixedMean_eq_pair (θ : ℂ) (φ : (X → Γ) → ℂ) :
    mixedMean c p.size (fun m => p.weight m) (θ ^ 2) φ = (p.dial X c).pair 0 θ 1 φ := by
  have highest_inf (a : X → Γ) : highest ⊓ a = a := inf_eq_right.2 fun j => le_highest _ j
  have exponent (β α : ℂ) (A : Finset X) : pairExponent β α ∅ A = expSlope (α ^ 2) (-A.card) := by
    simp [pairExponent, meanExponent, link, mixedSlope]
  simp only [pair_eq, mul_assoc, ← mul_sum, sum_hat_one]
  simp only [mixedMean, pairKernel, highest_inf, exposed_highest, exponent, Fintype.sum_prod_type, rate, Complex.ofReal_mul,
    mul_pow, ← Complex.ofReal_pow, scale_sq]

/-- So the mean of an amplitude is at most the size of the state. -/
theorem norm_mixedMean_le_size {u : Ket E} (unit : IsState u) (G : (X → Γ) → Ket E) (θ : ℂ) :
    ‖mixedMean c p.size (fun m => p.weight m) (θ ^ 2) fun g => braket u (G g)‖ ≤ (p.dial X c).size G θ := by
  have components : (fun g => braket u (G g)) = ∑ e, star (u e) • fun g => G g e := by
    funext g
    simp [braket_def, Finset.sum_apply]
  have constant (e : E) : (star fun _ : X → Γ => u e) = star (u e) • (1 : (X → Γ) → ℂ) := by
    funext g
    simp
  calc _ = ‖(p.dial X c).overlap (fun _ => u) G (conj ((0 : ℝ) : ℂ)) θ‖ := by
        simp only [mixedMean_eq_pair, components, Dial.overlap, constant, map_sum, map_smul, LinearMap.smul_apply,
          Complex.ofReal_zero, map_zero]
    _ ≤ (p.dial X c).size (fun _ => u) (0 : ℝ) * (p.dial X c).size G θ :=
        (p.dial X c).isGram_overlap.cauchy_schwarz (((0 : ℝ) : ℂ), fun _ => u) (θ, G)
    _ = _ := by rw [Dial.size_real _ fun _ => unit, one_mul]

end AdviceCollisions.Mixture
