import SearchToDecision.Analysis.Fourier
import SearchToDecision.Analysis.Noise

/-!
# The shear identity (Lemma 11.8)

Two steps `d v` and `d₁ v₁` have the same sum as `d (v - t v₁)` and `(d₁ + t d) v₁`. So after one step of smoothing, the Fourier
coefficient at the frequency `(m, w)` comes only from the steps with `m ⬝ d = 0`. These are the steps that keep the word `m Y`.
-/

noncomputable section
namespace SearchToDecision.Cancellation
open Matrix
open Fintype (card)

/-- A step `(d, v)` from a generator matrix to a neighbor. A frequency `(m, w)` has the same type. -/
abbrev Step (F ρ ι : Type) : Type := (ρ → F) × (ι → F)

variable {F ρ ι : Type} [Field F]

/-- The matrix `d v` that a step adds. -/
def rankOne (s : Step F ρ ι) : Matrix ρ ι F := vecMulVec s.1 s.2

theorem rankOne_apply (s : Step F ρ ι) (r : ρ) (c : ι) : rankOne s r c = s.1 r * s.2 c := rfl

theorem vecMul_rankOne [Fintype ρ] (m : ρ → F) (s : Step F ρ ι) (c : ι) : (m ᵥ* rankOne s) c = (m ⬝ᵥ s.1) * s.2 c :=
  congrFun (vecMul_vecMulVec m s.1 s.2) c

theorem rankOne_mulVec [Fintype ι] (w : ι → F) (s : Step F ρ ι) (r : ρ) : (rankOne s *ᵥ w) r = s.1 r * (w ⬝ᵥ s.2) :=
  dotProduct_comm w s.2 ▸ congrFun (vecMulVec_mulVec s.1 s.2 w) r

variable [Fintype F] [Fintype ρ] [Fintype ι]

theorem T_one_eq (u : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : T 1 u Y = 𝔼 s : Step F ρ ι, u (Y + rankOne s) := by
  rw [T_one, ex_unif_pair]
  rfl

theorem cex_step (φ : Step F ρ ι → ℂ) :
    (unif (Step F ρ ι)).cex φ = (unif (ρ → F)).cex fun d => (unif (ι → F)).cex fun v => φ (d, v) :=
  Complex.ext (ex_unif_pair fun s => (φ s).re) (ex_unif_pair fun s => (φ s).im)

theorem fourier_eq_zero_of_periodic {V : Type} [AddCommGroup V] [Module F V] [Paired F V] [Fintype V] {f : V → ℝ} {b : V}
    (a : V) (periodic : ∀ x, f (x + a) = f x) (one : pair b a = 1) : fourier f b = 0 := by
  have shift := fourier_translate f b a
  simp only [periodic, one] at shift
  by_contra ne
  exact χ_one_ne (F := F) (mul_right_cancel₀ ne (shift.symm.trans (one_mul _).symm))

variable [DecidableEq ρ]

omit [Fintype F] in
theorem exists_dotProduct_eq_one {m : ρ → F} (hm : m ≠ 0) : ∃ x, m ⬝ᵥ x = 1 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  exact ⟨Pi.single r (m r)⁻¹, by rw [dotProduct_single, mul_inv_cancel₀ hr]⟩

omit [DecidableEq ρ] in
/-- The mean over a hyperplane, of a function that vanishes off the hyperplane. -/
theorem cex_hyperplane {m x : ρ → F} (hx : m ⬝ᵥ x = 1) {h : (ρ → F) → ℂ} (zero : ∀ d, m ⬝ᵥ d ≠ 0 → h d = 0) :
    card F * (unif (ρ → F)).cex h = (unif (ρ → F)).cex fun d => h (d - (m ⬝ᵥ d) • x) := by
  have line (d : ρ → F) : h (d - (m ⬝ᵥ d) • x) = ∑ t : F, h (d - t • x) := by
    refine (Fintype.sum_eq_single (f := fun t : F => h (d - t • x)) (m ⬝ᵥ d) fun t ne => zero _ ?_).symm
    rw [dotProduct_sub, dotProduct_smul, hx, smul_eq_mul, mul_one]
    exact sub_ne_zero.2 ne.symm
  have shift (t : F) : ((unif (ρ → F)).cex fun d => h (d - t • x)) = (unif (ρ → F)).cex h :=
    Complex.ext (mean_sub_right _ fun d => (h d).re) (mean_sub_right _ fun d => (h d).im)
  rw [Law.cex_congr _ line, Law.cex_sum]
  simp [shift]

variable [DecidableEq ι] (u : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) (b : Step F ρ ι)

/-- The Fourier coefficient at `b` of the values of `u` on the neighbors of `Y`. -/
def derivative : ℂ := fourier (fun s => u (Y + rankOne s)) b

theorem derivative_ex {Ω : Type} (μ : Law Ω) (R : Ω → Matrix ρ ι F) :
    (μ.cex fun ω => derivative u (Y + R ω) b) = fourier (fun s => μ.ex fun ω => u (Y + R ω + rankOne s)) b :=
  (fourier_ex ..).symm

theorem derivative_T : derivative (T 1 u) Y b = (unif (Step F ρ ι)).cex fun s => derivative u (Y + rankOne s) b := by
  rw [derivative_ex, derivative]
  congr 1
  funext s
  rw [T_one_eq]
  simp only [add_right_comm Y (rankOne s)]

/-- **Lemma 11.8.** The steps with `m ⬝ d ≠ 0` contribute nothing. -/
theorem shear_left (d : ρ → F) (hd : b.1 ⬝ᵥ d ≠ 0) :
    ((unif (ι → F)).cex fun v => derivative u (Y + rankOne (d, v)) b) = 0 := by
  rw [derivative_ex]
  refine fourier_eq_zero_of_periodic (((b.1 ⬝ᵥ d)⁻¹ • d, 0) : Step F ρ ι) (fun s => ?_)
    (by simp [pair_prod, pair_vector, hd])
  rw [← mean_add_right ((b.1 ⬝ᵥ d)⁻¹ • s.2) fun v => u (Y + rankOne (d, v) + rankOne s)]
  refine Law.ex_congr _ fun v => congrArg u (Matrix.ext fun r c => ?_)
  simp only [Matrix.add_apply, rankOne_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul]
  ring

/-- Likewise for the steps with `w ⬝ v ≠ 0`. -/
theorem shear_right (v : ι → F) (hv : b.2 ⬝ᵥ v ≠ 0) :
    ((unif (ρ → F)).cex fun d => derivative u (Y + rankOne (d, v)) b) = 0 := by
  rw [derivative_ex]
  refine fourier_eq_zero_of_periodic ((0, (b.2 ⬝ᵥ v)⁻¹ • v) : Step F ρ ι) (fun s => ?_)
    (by simp [pair_prod, pair_vector, hv])
  rw [← mean_add_right ((b.2 ⬝ᵥ v)⁻¹ • s.1) fun d => u (Y + rankOne (d, v) + rankOne s)]
  refine Law.ex_congr _ fun d => congrArg u (Matrix.ext fun r c => ?_)
  simp only [Matrix.add_apply, rankOne_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul]
  ring

/-- The Fourier weight of `T u` at `b` comes from the neighbors that have the same word `m Y`. -/
theorem sq_derivative_T_le [DecidableEq F] : ‖derivative (T 1 u) Y b‖ ^ 2 ≤
    𝔼 s : Step F ρ ι, (if b.1 ⬝ᵥ s.1 = 0 then ‖derivative u (Y + rankOne s) b‖ ^ 2 else 0) := by
  rw [derivative_T, cex_step, ex_unif_pair]
  refine (Law.norm_cex_sq_le _ _).trans (Law.ex_mono _ fun d => ?_)
  by_cases hd : b.1 ⬝ᵥ d = 0
  · simp only [hd, ite_true]
    exact Law.norm_cex_sq_le _ _
  · simp [hd, shear_left u Y b d hd]

/-- A derivative of `T u` is `1/q` times the mean of the derivative of `u` over a smaller family of steps `K (d v)`, in which
`d` or `v` has been projected to the hyperplane that the frequency defines. -/
theorem exists_smaller_walk (hb : b ≠ 0) : ∃ K : Matrix ρ ι F →+ Matrix ρ ι F,
    (∀ R, b.1 ᵥ* R = 0 → R *ᵥ b.2 = 0 → K R = R) ∧ ∀ (u : Matrix ρ ι F → ℝ) Y,
      card F * derivative (T 1 u) Y b = (unif (Step F ρ ι)).cex fun s => derivative u (Y + K (rankOne s)) b := by
  by_cases hm : b.1 = 0
  · obtain ⟨x, hx⟩ := exists_dotProduct_eq_one (m := b.2) fun hw => hb (Prod.ext hm hw)
    have project (d : ρ → F) (v) : rankOne (d, v) * (1 - vecMulVec b.2 x) = rankOne (d, v - (b.2 ⬝ᵥ v) • x) := by
      simp only [rankOne, vecMulVec_mul, vecMul_sub, vecMul_one, vecMul_vecMulVec, dotProduct_comm]
    refine ⟨addMonoidHomMulRight (1 - vecMulVec b.2 x), fun R _ hR => by simp [Matrix.mul_sub, mul_vecMulVec, hR], fun u Y => ?_⟩
    rw [derivative_T, cex_step, cex_step, Law.cex_comm, cex_hyperplane hx (shear_right u Y b), Law.cex_comm]
    exact Law.cex_congr _ fun d => Law.cex_congr _ fun v => by rw [← project]; rfl
  · obtain ⟨x, hx⟩ := exists_dotProduct_eq_one hm
    have project (d) (v : ι → F) : (1 - vecMulVec x b.1) * rankOne (d, v) = rankOne (d - (b.1 ⬝ᵥ d) • x, v) := by
      simp only [rankOne, mul_vecMulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    refine ⟨addMonoidHomMulLeft (1 - vecMulVec x b.1),
      fun R hR _ => by ext; simp [Matrix.sub_mul, vecMulVec_mul, vecMulVec_apply, hR], fun u Y => ?_⟩
    rw [derivative_T, cex_step, cex_step, cex_hyperplane hx (shear_left u Y b)]
    exact Law.cex_congr _ fun d => Law.cex_congr _ fun v => by rw [← project]; rfl

end SearchToDecision.Cancellation
