import EKEX.Quantum.Math.SeekNumbers
import Shared.Quantum.Operators

/-! # Searching for the coin that never shows true

An iteration of amplitude amplification turns the state of every coin except the one with amplitude zero. So it marks that coin, much as
the oracle of Grover's search does, and we alternate it with a reflection about the starting state `σ`. The target `τ` then turns slowly
in a plane that it almost keeps, towards a vector that has a large overlap with `σ`. Run backwards, this takes `σ` close to `τ`. -/

noncomputable section
namespace EKEX
open Matrix Shared.Quantum
open Real (sin cos)
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Op ι}

theorem norm₂_real_smul (c : ℝ) (ψ : Ket ι) : ‖(c : ℂ) • ψ‖₂ = |c| * ‖ψ‖₂ := by rw [norm₂_smul, Complex.norm_real, Real.norm_eq_abs]

/-- Two shears make a rotation by `2 φ`, and the errors `e` and `e'` add up. -/
theorem slow_rotation (unitary : IsUnitary U) {ω v e e' : Ket ι} {φ : ℝ} (first : U *ᵥ ω = ω - ((2 * sin φ : ℝ) : ℂ) • U *ᵥ v + e)
    (second : U *ᵥ v = v + ((2 * sin φ : ℝ) : ℂ) • ω + e') (r : ℕ) :
    ‖(U ^ r) *ᵥ ((cos φ : ℝ) : ℂ) • ω - (((cos ((2 * r + 1) * φ) : ℝ) : ℂ) • ω - ((sin (2 * r * φ) : ℝ) : ℂ) • v)‖₂ ≤ r * (‖e‖₂ + ‖e'‖₂) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have sine : sin (2 * (r + 1) * φ) = sin (2 * r * φ) + 2 * sin φ * cos ((2 * r + 1) * φ) := by
      rw [show 2 * (r + 1) * φ = (2 * r + 1) * φ + φ by ring, show 2 * r * φ = (2 * r + 1) * φ - φ by ring, Real.sin_add, Real.sin_sub]; ring
    have cosine : cos ((2 * (r + 1) + 1) * φ) = cos ((2 * r + 1) * φ) - 2 * sin φ * sin (2 * (r + 1) * φ) := by
      rw [show (2 * (r + 1) + 1) * φ = 2 * (r + 1) * φ + φ by ring, show (2 * r + 1) * φ = 2 * (r + 1) * φ - φ by ring, Real.cos_add,
        Real.cos_sub]; ring
    rw [Nat.cast_succ, pow_succ', ← mulVec_mulVec, add_mul (r : ℝ), one_mul]
    rw [← unitary.norm₂_mulVec, mulVec_sub] at ih
    refine (norm₂_triangle _ _ _).trans (add_le_add ih ?_)
    calc _ = ‖((cos ((2 * r + 1) * φ) : ℝ) : ℂ) • e - ((sin (2 * (r + 1) * φ) : ℝ) : ℂ) • e'‖₂ := by
          rw [mulVec_sub, mulVec_smul, mulVec_smul, first, second, cosine, sine]
          congr 1; ext i
          simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
          ring
      _ ≤ _ := (norm₂_sub_le _ _).trans (by
          rw [norm₂_real_smul, norm₂_real_smul]
          exact add_le_add (mul_le_of_le_one_left (norm₂_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_left (norm₂_nonneg _) (Real.abs_sin_le_one _)))

/-- One step, backwards. `E` projects onto the outcome `true`, and `Ω` onto the states in which the work register is at its start. -/
def seekStep (Ω E : Op ι) (σ : Ket ι) : Op ι := (1 - (2 : ℂ) • Ω) * ((1 - (2 : ℂ) • ketbra σ σ) * (1 - (2 : ℂ) • (1 - E)))

/-- The slow plane is spanned by `τ - a₀ t² y` and `E y`. -/
theorem slow_plane {Ω E : Op ι} {σ τ y : Ket ι} {a₀ S t φ : ℝ} (unitary : IsUnitary (seekStep Ω E σ)) (hE : E * E = E) (unit : IsState σ)
    (hσ : Ω *ᵥ σ = σ) (hτ : Ω *ᵥ τ = τ) (hy : Ω *ᵥ y = y) (solves : Ω *ᵥ E *ᵥ y = σ - (a₀ : ℂ) • τ) (start : braket σ τ = a₀)
    (mean : braket σ y = S) (overlap : braket σ (E *ᵥ y) = (1 - a₀ ^ 2 : ℝ)) (a0 : 0 ≤ a₀) (t0 : 0 ≤ t) (ht : t ^ 2 * S = 1)
    (angle : sin φ = a₀ * t) (r : ℕ) (D : ℝ) (hD : D = ‖((t ^ 2 : ℝ) : ℂ) • y - σ‖₂) :
    (1 - a₀ ^ 2) * t * sin (2 * r * φ) ≤
      ‖braket σ ((seekStep Ω E σ ^ r) *ᵥ τ)‖ + a₀ * (1 + D) + r * (2 * ‖E *ᵥ τ‖₂ + 2 * a₀ ^ 2 * t * D) := by
  have twice (ψ : Ket ι) : E *ᵥ E *ᵥ ψ = E *ᵥ ψ := by rw [mulVec_mulVec, hE]
  have step (ψ : Ket ι) : seekStep Ω E σ *ᵥ ψ = (2 : ℂ) • E *ᵥ ψ - ψ - (2 : ℂ) • ((2 : ℂ) • Ω *ᵥ E *ᵥ ψ - Ω *ᵥ ψ) +
      (2 * (2 * braket σ (E *ᵥ ψ) - braket σ ψ)) • σ := by
    simp only [seekStep, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, ketbra_mulVec, hσ]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  generalize seekStep Ω E σ = U at unitary step ⊢
  have ht' : (t : ℂ) ^ 2 * S = 1 := by exact_mod_cast ht
  have turns := slow_rotation unitary (ω := τ - (a₀ : ℂ) • ((t ^ 2 : ℝ) : ℂ) • y) (v := (t : ℂ) • E *ᵥ y) (e := ((2 : ℝ) : ℂ) • U *ᵥ E *ᵥ τ)
    (e' := ((2 * a₀ ^ 2 * t : ℝ) : ℂ) • (((t ^ 2 : ℝ) : ℂ) • y - σ)) (φ := φ)
    (by simp only [mulVec_sub, mulVec_smul]
        simp only [step, twice, hτ, hy, solves, start, mean, overlap, angle]
        ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; push_cast
        linear_combination 2 * a₀ * σ i * ht')
    (by simp only [mulVec_smul]
        simp only [step, twice, solves, overlap, angle]
        ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; push_cast; ring) r
  rw [norm₂_real_smul, norm₂_real_smul, unitary.norm₂_mulVec, abs_two, abs_of_nonneg (by positivity), ← hD] at turns
  -- Take the overlap with `σ`.
  have seen (ψ : Ket ι) : |(braket σ ψ).re| ≤ ‖ψ‖₂ :=
    (Complex.abs_re_le_norm _).trans ((norm_braket_le σ ψ).trans_eq (by rw [unit.norm₂_eq, one_mul]))
  have turns := ((le_abs_self _).trans (seen _)).trans turns
  have far : |(braket σ ((U ^ r) *ᵥ ((t ^ 2 : ℝ) : ℂ) • y)).re| ≤ 1 + D := (seen _).trans (by
    rw [(unitary.pow r).norm₂_mulVec, hD, ← unit.norm₂_eq]
    exact le_of_eq_of_le (by rw [add_sub_cancel]) (norm₂_add_le σ _))
  have orthogonal : braket σ (τ - (a₀ : ℂ) • ((t ^ 2 : ℝ) : ℂ) • y) = 0 := by
    rw [braket_sub_right, braket_smul_right, braket_smul_right, start, mean]; push_cast
    linear_combination -a₀ * ht'
  generalize ((t ^ 2 : ℝ) : ℂ) • y = y' at turns far orthogonal
  rw [braket_sub_right, braket_sub_right, braket_smul_right, orthogonal] at turns
  simp only [mulVec_smul, mulVec_sub, braket_smul_right, braket_sub_right, overlap, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, Complex.zero_re] at turns
  have : |cos φ * ((braket σ ((U ^ r) *ᵥ τ)).re - a₀ * (braket σ ((U ^ r) *ᵥ y')).re)| ≤ ‖braket σ ((U ^ r) *ᵥ τ)‖ + a₀ * (1 + D) := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ((abs_sub _ _).trans
      (add_le_add (Complex.abs_re_le_norm _) ?_))
    rw [abs_mul, abs_of_nonneg a0]; exact mul_le_mul_of_nonneg_left far a0
  linarith [(abs_le.1 this).1]

/-- **The search for a zero amplitude.** The control register names one of `m` coins, or an `idle` one that always shows true. Coin `c` is the
projector `E c`, and shows true with probability `x c` when the work register starts at `w`. -/
theorem zero_amplitude {C : Type} [Fintype C] [DecidableEq C] (idle : C) {m r : ℕ} {a : ℝ} (count : Fintype.card C = m + 1) (many : 256 ≤ m)
    (a0 : 0 < a) (ha : a ≤ 1) (enough : 2.2 * √m + 6 ≤ 1.00001 * (2 * r * a)) :
    ∃ s : C → ℝ, ∑ c, s c ^ 2 = 1 ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] (w : W) (E : C → Op W) (x : C → ℝ) (l : C),
      (∀ c, IsStarProjection (E c)) → (∀ c, E c w w = x c) → idle ≠ l → x idle = 1 → (∀ c ≠ l, a ^ 2 ≤ x c ∧ x c ≤ 1) →
      ∀ U, U = seekStep ((1 : Op C) ⊗ₖ proj (· = w)) (controlled E) (tensor (fun c => s c) (ket w)) → IsUnitary U →
        0.7765 ≤ ‖braket (tensor (fun c => s c) (ket w)) ((U ^ r) *ᵥ ket (l, w))‖ + 2 * r * √(x l) := by
  have root : (16 : ℝ) ≤ √m := Real.le_sqrt_of_sq_le (by exact_mod_cast many)
  have r0 : (0 : ℝ) < 2 * r * a := by linarith
  obtain ⟨u, u0, hu⟩ : ∃ u, 0 < u ∧ u * √m = 1 := ⟨(√m)⁻¹, inv_pos.2 (by linarith), inv_mul_cancel₀ (by linarith)⟩
  obtain ⟨β, β0, angle⟩ : ∃ β, 0 < β ∧ 2 * r * (β * a * u) = 1.45 :=
    ⟨1.45 / (2 * r * a * u), by positivity, by linear_combination div_mul_cancel₀ (1.45 : ℝ) (mul_pos r0 u0).ne'⟩
  have small : u ≤ 1 / 16 := by linarith [mul_le_mul_of_nonneg_left root u0.le]
  have hβ : β ≤ 0.6592 - 1.535 * u := le_of_mul_le_mul_left (a := 2.2 + 6 * u) (by
    linarith [mul_le_mul_of_nonneg_left enough (mul_pos β0 u0).le, congrArg (HMul.hMul β) hu, mul_le_mul_of_nonneg_left small u0.le])
    (by linarith)
  obtain ⟨s, unit, idles, coins⟩ : ∃ s : C → ℝ, ∑ c, s c ^ 2 = 1 ∧ s idle ^ 2 = 1 - (β * a) ^ 2 ∧ ∀ c, idle ≠ c → s c = β * a * u := by
    have rest := Real.sq_sqrt (sub_nonneg.2 (pow_le_one₀ (n := 2) (mul_pos β0 a0).le (mul_le_one₀ (by linarith) a0.le ha)))
    have share : u ^ 2 * m = 1 := by rw [← Real.sq_sqrt m.cast_nonneg, ← mul_pow, hu, one_pow]
    refine ⟨fun c => if idle = c then √(1 - (β * a) ^ 2) else β * a * u, ?_, by simpa only [ite_true] using rest, fun c ne => ite_eq_right ne⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idle),
      Finset.sum_congr rfl fun c hc => congrArg (· ^ 2) (ite_eq_right (Finset.ne_of_mem_erase hc).symm)]
    simp only [ite_true, rest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idle), Finset.card_univ, count,
      Nat.add_sub_cancel, nsmul_eq_mul]
    linear_combination (β * a) ^ 2 * share
  refine ⟨s, unit, fun {W _ _} w E x l projects shows ne sure others U hU unitary => ?_⟩
  subst hU
  obtain ⟨z, right, ratio⟩ : ∃ z : C → ℝ, z l = 0 ∧ ∀ c ≠ l, s c = x c * z c := ⟨fun c => if c = l then 0 else s c / x c, ite_eq_left rfl,
    fun c other => by simp only [ite_eq_right other, mul_div_cancel₀ _ ((pow_pos a0 2).trans_le (others c other).1).ne']⟩
  obtain ⟨lower, upper, spread⟩ := seek_moments unit ne sure right fun c other => ⟨ratio c other, others c other⟩
  obtain ⟨t, φ, t0, ht, sine, numbers⟩ := seek_numbers (r := r) (Y := ∑ c, z c * z c) u0 small β0 hβ a0 ha (coins l ne) (coins l ne ▸ angle) lower
    (le_of_mul_le_mul_left (by rw [idles] at upper; linarith) (pow_pos a0 2)) (by linarith)
  -- The states in which the work register is at its start, and what the two projectors do to them.
  let at_start (f : C → ℝ) : Ket (C × W) := tensor (fun c => f c) (ket w)
  have restrict (ψ : Ket (C × W)) : ((1 : Op C) ⊗ₖ proj (· = w)) *ᵥ ψ = tensor (fun c => ψ (c, w)) (ket w) := by
    ext ⟨c, v⟩
    by_cases same : v = w <;> simp [one_kronecker_mulVec, proj_mulVec, ket_apply, same]
  have inner f (ψ : Ket (C × W)) : braket (at_start f) ψ = ∑ c, f c * ψ (c, w) := by
    rw [braket_def, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun c _ => (Finset.sum_eq_single w (fun v _ ne => by simp [at_start, ket_of_ne ne]) (by simp)).trans
      (by simp [at_start])
  have inner' f g : braket (at_start f) (at_start g) = (∑ c, f c * g c : ℝ) := by rw [inner]; simp [at_start]
  have tossed f c : (controlled E *ᵥ at_start f) (c, w) = x c * f c := by
    rw [controlled_mulVec, ← shows]; simp [at_start, mulVec, dotProduct, ket_apply]
  have solved c : (x c * z c : ℂ) = s c - if c = l then (s l : ℂ) else 0 := by
    by_cases same : c = l
    · simp [same, right]
    · simp [same, ratio c same]
  simp only [sq] at unit
  have isState : IsState (at_start s) := by rw [IsState, normSq_eq_re, inner', unit]; rfl
  have plane := slow_plane (σ := at_start s) (τ := ket (l, w)) (y := at_start z) unitary
    ((controlled_mul _ _).trans (congrArg _ (funext fun c => (projects c).mul_self))) isState (by simp [restrict, at_start])
    (by simp [restrict, ← tensor_ket]) (by simp [restrict, at_start])
    (by rw [restrict, ← tensor_ket]; ext ⟨c, v⟩; simp only [tossed, solved]; by_cases same : c = l <;> simp [at_start, ket_apply l, same])
    (by rw [inner]; simp [ket_apply]) (inner' s z)
    (by rw [inner, ← unit]; simp [tossed, solved, mul_sub, Finset.sum_sub_distrib, sq])
    (by rw [coins l ne]; positivity) t0 ht sine r _ rfl
  have rare : ‖controlled E *ᵥ ket (l, w)‖₂ = √(x l) := by
    rw [norm₂_eq_sqrt, normSq_eq_re, braket_mulVec_left, braket_ket_left, mulVec_mulVec, conjTranspose_controlled, controlled_mul, mulVec_ket]
    simp [controlled_apply, (projects l).isHermitian.eq, (projects l).mul_self, shows]
  rw [rare] at plane
  have := numbers ‖((t ^ 2 : ℝ) : ℂ) • at_start z - at_start s‖₂ (norm₂_nonneg _) (by
    rw [norm₂_sq, normSq_sub, re_braket_comm, isState.normSq_eq, normSq_eq_re]
    simp only [braket_smul_left, braket_smul_right, inner', Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    linear_combination -2 * ht)
  linarith

end EKEX
