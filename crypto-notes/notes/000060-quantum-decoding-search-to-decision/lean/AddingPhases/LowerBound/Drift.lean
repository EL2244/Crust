import AddingPhases.LowerBound.Observable
import Shared.Probability.Basic

/-!
# The derivative with respect to the bias

The cell of `x` starts in `cos φ |0⟩ + sin φ |1⟩`, where `φ = π/4 + θ` on `Ω` and `φ = π/4` elsewhere. Measuring all cells gives
`f_θ`. No cell is disturbed at the start, and increasing `θ` rotates the cells of `Ω`, so the invariant bounds the derivative of
the mean of any result in terms of the mean of its square.
-/

noncomputable section
namespace AddingPhases.LowerBound
open Complexity Matrix Finset Function Shared.Quantum Real

variable {X Out : Type} [Fintype X] [DecidableEq X] {c q : ℕ} (Ω : Finset X) (θ : ℝ)

/-! ## The state of the table -/

/-- The angle `φ` of a cell. -/
def angle (x : X) : ℝ := π / 4 + if x ∈ Ω then θ else 0

/-- The rotation by `φ`. Its columns are the vectors `b₀` and `b₁` of the paper. -/
def rotation (φ : ℝ) (b d : F2) : ℝ := if b = d then cos φ else if b = 1 then sin φ else -sin φ

/-- The bases in which every cell starts undisturbed. -/
def bases : Bases X where
  cell x := of fun b d => (rotation (angle Ω θ x) b d : ℂ)
  isUnitary x := by
    have orthonormal (φ : ℝ) (d d' : F2) : ∑ b, rotation φ b d * rotation φ b d' = if d = d' then 1 else 0 := by
      rw [F2.sum_univ]
      rcases F2.eq_zero_or_one d with rfl | rfl <;> rcases F2.eq_zero_or_one d' with rfl | rfl <;> simp [rotation] <;>
        linarith [sin_sq_add_cos_sq φ]
    ext d d'
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite Complex.ofReal] using congrArg Complex.ofReal (orthonormal (angle Ω θ x) d d')

/-- The amplitude of the function `f` in the table whose disturbed cells are `d`. -/
def table (d f : X → F2) : ℝ := ∏ x, rotation (angle Ω θ x) (f x) (d x)

theorem bases_mulVec_ket (d f : X → F2) : (tensorPi (bases Ω θ).cell *ᵥ ket d) f = table Ω θ d f := by
  simp [mulVec_ket, tensorPi_apply, bases, table]

theorem ex_biasedFunction (F : (X → F2) → ℝ) : (biasedFunction Ω θ).ex F = ∑ f, table Ω θ 0 f ^ 2 * F f := by
  have bias (x : X) : (if x ∈ Ω then (1 + sin (2 * θ)) / 2 else 1 / 2) = sin (angle Ω θ x) ^ 2 := by
    have double (θ : ℝ) : sin (π / 4 + θ) ^ 2 = (1 + sin (2 * θ)) / 2 := by
      rw [sin_sq_eq_half_sub, show 2 * (π / 4 + θ) = 2 * θ + π / 2 by ring, cos_add_pi_div_two]; ring
    rw [angle, double]; split_ifs <;> simp
  rw [Law.ex_eq_sum_mass]
  refine sum_congr rfl fun f _ => congrArg (· * F f) ?_
  rw [biasedFunction, Law.mass_pi, table, ← prod_pow]
  refine prod_congr rfl fun x _ => ?_
  rw [bias, mass_bernoulliBit (sq_nonneg _) (sin_sq_le_one _)]
  rcases F2.eq_zero_or_one (f x) with h | h <;> simp [rotation, h, cos_sq']

/-- The derivative of the mean of `F f_θ`. -/
def drift (F : (X → F2) → ℝ) : ℝ := 2 * ∑ x ∈ Ω, ∑ f, table Ω θ (Pi.single x 1) f * table Ω θ 0 f * F f

theorem hasDerivAt_table (f : X → F2) : HasDerivAt (table Ω · 0 f) (∑ x ∈ Ω, table Ω θ (Pi.single x 1) f) θ := by
  have cell (x : X) :
      HasDerivAt (fun θ => rotation (angle Ω θ x) (f x) 0) (if x ∈ Ω then rotation (angle Ω θ x) (f x) 1 else 0) θ := by
    by_cases h : x ∈ Ω
    · have turn := (hasDerivAt_id' θ).const_add (π / 4)
      rcases F2.eq_zero_or_one (f x) with e | e
      · simpa [rotation, angle, h, e] using turn.cos
      · simpa [rotation, angle, h, e] using turn.sin
    · simpa only [angle, h, ite_false] using hasDerivAt_const θ _
  refine (HasDerivAt.fun_finsetProd (u := univ) fun x _ => cell x).congr_deriv ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, sum_ite_mem, univ_inter]
  refine sum_congr rfl fun x _ => ?_
  rw [table, ← prod_erase_mul _ _ (mem_univ x), Pi.single_eq_same]
  exact congrArg (· * _) (prod_congr rfl fun y hy => by rw [Pi.single_eq_of_ne (ne_of_mem_erase hy)])

theorem hasDerivAt_drift (F : (X → F2) → ℝ) : HasDerivAt (fun θ => (biasedFunction Ω θ).ex F) (drift Ω θ F) θ := by
  simp only [ex_biasedFunction]
  refine (HasDerivAt.fun_sum (u := univ) fun f _ => ((hasDerivAt_table Ω θ f).fun_pow 2).mul_const (F f)).congr_deriv ?_
  rw [drift, sum_comm, Finset.mul_sum]
  exact sum_congr rfl fun f _ => by simp only [← Finset.sum_mul]; norm_num; ring

theorem drift_affine (F : (X → F2) → ℝ) (a b : ℝ) : drift Ω θ (fun f => a * F f + b) = a * drift Ω θ F :=
  (hasDerivAt_drift Ω θ _).unique <| by
    simpa only [Law.ex_add, Law.ex_const_mul, Law.ex_const] using ((hasDerivAt_drift Ω θ F).const_mul a).add_const b

theorem drift_ex {Data : Type} (data : Law Data) (F : Data → (X → F2) → ℝ) :
    drift Ω θ (fun f => data.ex (F · f)) = data.ex fun ω => drift Ω θ (F ω) := by
  simp only [drift, Law.ex_const_mul, Law.ex_sum]

/-! ## The invariant at the start of the run -/

/-- Rotating the undisturbed table disturbs one cell. -/
theorem onCells_generator_start {S : Type} [Fintype S] [DecidableEq S] (ψ : Ket S) :
    onCells (fun _ => Ω) generator *ᵥ tensor (ket 0) ψ = ∑ x ∈ Ω, tensor (ket (Pi.single x 1)) ψ := by
  ext ⟨d, s⟩
  rw [onCells_mulVec, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec, dotProduct, F2.sum_univ]
  rcases F2.eq_zero_or_one (d x) with e | e <;>
    simp [generator, e, tensor, ket_def, update_eq_iff, Pi.single, eq_update_iff]

/-- The derivative of the probability of an event. The numbers `a` and `b` are the results on and off the event. -/
theorem drift_prob_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (A : OracleAlgorithm X Out c q) (E : Out → Prop) (a b : ℝ) :
    (a - b) * drift Ω θ (A.prob · E) ≤ (2 * q + β * c + α * q) +
      (2 * q + α⁻¹ * c + β⁻¹ * (q + 1)) * ((a ^ 2 - b ^ 2) * (biasedFunction Ω θ).ex (A.prob · E) + b ^ 2) := by
  classical
  have undisturbed : FewDisturbed 0 (fun _ => Ω) (tensor (ket 0) A.start) := fun z ne => by
    have : z.1 = 0 := not_not.1 fun h => ne (by rw [tensor_apply, ket_of_ne h, zero_mul])
    simp [disturbed, this]
  have none : weighted id (fun _ => Ω) (tensor (ket 0) A.start) = 0 := sum_eq_zero fun z _ => by
    by_cases h : tensor (ket 0) A.start z = 0
    · rw [h]; simp
    · simp [Nat.le_zero.1 (undisturbed z h)]
  have bound := (insensitive hα hβ (bases Ω θ) (fun y => if E y then a else b) A.program Ω 0).response_le _ undisturbed
  replace bound := (le_add_of_nonneg_right (mul_nonneg (inv_pos.2 hβ).le
    ((normSq_nonneg _).trans_eq (weighted_eq_normSq _).symm))).trans bound
  have mean (d : X → F2) (a b : ℝ) : (braket (tensor (ket d) A.start)
      ((bases Ω θ).lift (observable · (fun y => if E y then a else b) A.program) *ᵥ tensor (ket 0) A.start)).re =
      ∑ f, table Ω θ d f * table Ω θ 0 f * ((a - b) * A.prob f E + b) := by
    rw [Bases.braket_lift, Complex.re_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [bases_mulVec_ket, bases_mulVec_ket, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      braket_observable, A.start_isState.normSq_eq, mul_one, OracleAlgorithm.prob]
  simp only [response, onCells_generator_start, braket_sum_left, Complex.re_sum, apply_ite (· ^ 2), mean, none,
    ((isState_ket _).tensor A.start_isState).normSq_eq] at bound
  rw [← drift, drift_affine] at bound
  simpa only [← sq, ← ex_biasedFunction, Law.ex_add, Law.ex_const_mul, Law.ex_const, mul_one, mul_zero, add_zero, Nat.cast_zero,
    zero_add] using bound

/-! ## Choosing the parameters -/

theorem le_two_mul_sqrt {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ t > 0, x ≤ t * A + t⁻¹ * B) : x ≤ 2 * √(A * B) := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (by positivity)
  have := discrim_le_zero (a := A) (b := -x) (c := B) fun t => by
    rcases le_or_gt t 0 with ht | ht
    · linarith [mul_nonneg hA (mul_self_nonneg t), mul_nonpos_of_nonneg_of_nonpos hx ht]
    · have := mul_le_mul_of_nonneg_left (h t ht) ht.le
      rw [mul_add, mul_inv_cancel_left₀ ht.ne'] at this
      linarith
  rw [discrim] at this
  linarith [le_sqrt_of_sq_le (x := x / 2) (y := A * B) (by linarith)]

/-- **The speed limit.** If `p` is the probability of an event, then `|p'| ≤ 2 Γ √(p (1 - p))`, with a `Γ` that is no larger than
the paper's. -/
theorem abs_drift_le {Data : Type} (data : Law Data) (A : Data → OracleAlgorithm X Out c q) (E : Data → Out → Prop) {p : ℝ}
    (hp : (biasedFunction Ω θ).ex (fun f => data.ex fun ω => (A ω).prob f (E ω)) = p) (pos : 0 < p) (lt : p < 1) :
    |drift Ω θ fun f => data.ex fun ω => (A ω).prob f (E ω)| / (√p * √(1 - p)) ≤ 2 * (2 * q + √(q * c) + √(c * (q + 1))) := by
  have averaged {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (a b : ℝ) := data.ex_mono fun ω => drift_prob_le Ω θ hα hβ (A ω) (E ω) a b
  rw [Law.ex_comm] at hp
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const, hp, ← drift_ex] at averaged
  generalize (drift Ω θ fun f => data.ex fun ω => (A ω).prob f (E ω)) = p' at averaged
  -- The best result is the indicator of the event, shifted and scaled to mean 0 and variance 1.
  have best (s : ℝ) (unit : s ^ 2 * (p * (1 - p)) = 1) : s * p' ≤ 2 * (2 * q + √(q * c) + √(c * (q + 1))) := by
    have variance : ((s * (1 - p)) ^ 2 - (-s * p) ^ 2) * p + (-s * p) ^ 2 = 1 := by linear_combination unit
    have first (β : ℝ) (hβ : 0 < β) : s * p' - 4 * q - (β * c + β⁻¹ * (q + 1)) ≤ 2 * √(q * c) :=
      le_two_mul_sqrt q.cast_nonneg c.cast_nonneg fun α hα => by
        have := averaged hα hβ (s * (1 - p)) (-s * p)
        rw [variance] at this
        linarith
    have second : s * p' - 4 * q - 2 * √(q * c) ≤ 2 * √(c * (q + 1)) :=
      le_two_mul_sqrt c.cast_nonneg (by positivity) fun β hβ => by linarith [first β hβ]
    linarith
  have unit : (√p * √(1 - p))⁻¹ ^ 2 * (p * (1 - p)) = 1 := by
    rw [inv_pow, mul_pow, sq_sqrt pos.le, sq_sqrt (sub_pos.2 lt).le, inv_mul_cancel₀ (mul_pos pos (sub_pos.2 lt)).ne']
  rw [div_eq_inv_mul]
  rcases abs_choice p' with e | e <;> rw [e]
  · exact best _ unit
  · linarith [best (-(√p * √(1 - p))⁻¹) (by rwa [neg_sq])]

end AddingPhases.LowerBound
