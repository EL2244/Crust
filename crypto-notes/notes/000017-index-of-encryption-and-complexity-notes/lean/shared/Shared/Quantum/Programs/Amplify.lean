import Shared.Quantum.Programs.Experiment
import Shared.Quantum.Programs.Iteration

/-! # Amplitude amplification, with its cost -/

noncomputable section
namespace Shared.Quantum
open Matrix Complexity Real
variable [Model] {X O W : Type} [Register X] [Register O] [Register W] {g g' q : ℝ} {good : O → Bool}

/-- The reflection about one basis state. -/
theorem reads_reflectAt (w : W) : Reads (2 * len W + 2 ^ 8) fun _ (_ : X) => (1 - (2 : ℂ) • proj (· = w) : Op W) :=
  (((reads_zeroSign w).comap ((IsProj.const (α := X) true).hasCirc (s := 0))).mono (by norm_num [len_bool]; linarith)).congr
    fun _ _ => ite_eq_left rfl

namespace Measures
variable {N : Oracle → X → O → Op W}

/-- A unitary before the measurement. -/
theorem after {U : Oracle → X → Op W} (hU : Reads g' U) : Measures g N → Measures (g' + g) fun H x o => (U H x)ᴴ * (N H x o * U H x)
  | ⟨J, _, V, reads, h⟩ => ⟨J, _, _, hU.andThen reads, fun H x o y w => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U H x), (hU.isIsometry H x).mul_conjTranspose, Matrix.one_mul, ← Matrix.mul_assoc,
        mul_apply]
      simp only [h]
      split_ifs <;> simp [mul_apply]⟩

/-- Changes the sign of the outcomes that a small circuit selects. It may read the input too. -/
theorem reflection {s : ℕ} {select : X × O → Bool} (h : Measures g N) (hs : HasCirc select s) :
    Reads (2 * g + 8 * s + 2 ^ 8) fun H x => 1 - (2 : ℂ) • ∑ o with select (x, o), N H x o := by
  refine (((h.use (reads_sign.comap hs)).rewire .withUnit .withUnit).mono (by norm_num [len_bool]; linarith)).congr fun H x => ?_
  rw [← (h.isResolution H x).total, Finset.sum_filter, Finset.smul_sum, ← Finset.sum_sub_distrib]
  ext a b
  simp only [submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun o _ => ?_
  split_ifs <;> simp
  ring

/-- The iterations of amplitude amplification, and their effect on the basis state `w`. -/
theorem iterations (h : Measures g N) (bit : HasCirc good 0) (w : W) (t : ℕ) :
    ∃ U : Oracle → X → Op W, Reads (2 * t * (g + len W + 2 ^ 8)) U ∧ ∀ H x θ, (∑ o with good o, N H x o) w w = (sin θ ^ 2 : ℝ) →
      ∃ a b : ℝ, U H x *ᵥ ket w = (-1 : ℂ) ^ t • ((a : ℂ) • ket w + (b : ℂ) • (∑ o with good o, N H x o) *ᵥ ket w) ∧
        a + b = gain t θ ∧ a + sin θ ^ 2 * b = cos (2 * t * θ) ∧ |a| ≤ 2 * t + 1 := by
  refine ⟨fun H x => iteration (proj (· = w)) (∑ o with good o, N H x o) ^ t, ?_, fun H x θ angle => ?_⟩
  · have once := (h.reflection (bit.comp_proj IsProj.id.snd)).andThen (reads_reflectAt w)
    induction t with
    | zero => exact (runs_one.reads.mono (by simp)).congr fun _ _ => (pow_zero _).symm
    | succ t ih => exact ((ih.andThen once).mono (by push_cast; linarith)).congr fun _ _ => (pow_succ' _ _).symm
  · have at_w (ψ : Ket W) : proj (· = w) *ᵥ ψ = ψ w • ket w := by
      ext a; by_cases e : a = w <;> simp [proj_mulVec, ket_apply, e]
    exact iteration_pow_mulVec ((h.isResolution H x).isProjection_sum _).mul_self (by rw [at_w, ket_self, one_smul])
      (by rw [at_w, mulVec_ket, ← angle]) t

end Measures

namespace Gives
variable {K : Oracle → X → Law O}

/-- **An odd number of applications** multiplies the amplitude of every good outcome by the same factor. -/
theorem amplify (h : Gives g q K) (bit : HasCirc good 0) (t : ℕ) :
    ∃ K' : Oracle → X → Law O, Gives ((2 * t + 1) * (g + q + 2 ^ 8)) q K' ∧ ∀ H x θ, (K H x).pr (good ·) = sin θ ^ 2 →
      ∀ o, (K' H x).mass o ≤ (2 * t + 1) ^ 2 * (K H x).mass o ∧ (good o → (K' H x).mass o = gain t θ ^ 2 * (K H x).mass o) := by
  obtain ⟨W, _, w, N, h, short, law⟩ := h
  obtain ⟨U, reads, hU⟩ := h.iterations bit w t
  have diagonal H x o (V : Op W) : (Vᴴ * (N H x o * V)) w w = normSq (N H x o *ᵥ V *ᵥ ket w) := by
    have P := (h.isResolution H x).isProjection o
    rw [← braket_self, braket_mulVec_left, P.isHermitian.eq, mulVec_mulVec _ (N H x o) (N H x o), P.mul_self, braket_mulVec_left,
      braket_ket_left, mulVec_mulVec, mulVec_mulVec, mulVec_ket, Matrix.mul_assoc]
  refine ⟨fun H x => .ofMass (fun o => normSq (N H x o *ᵥ U H x *ᵥ ket w)) (fun _ => normSq_nonneg _) (by
      rw [← (h.isResolution H x).normSq_sum, (h.isResolution H x).total, one_mulVec, (reads.isIsometry H x).normSq_mulVec, normSq_ket]),
    ⟨W, _, w, _, (h.after reads).mono ?_, short, fun H x o => by rw [Law.mass_ofMass, diagonal]⟩, fun H x θ angle o => ?_⟩
  · have := Nat.cast_nonneg (α := ℝ) t
    nlinarith [Nat.cast_nonneg (α := ℝ) (len W)]
  obtain ⟨a, b, state, sum, -, small⟩ := hU H x θ (by simp only [← angle, Law.pr_eq_sum, Matrix.sum_apply, law, Complex.ofReal_sum])
  have select : N H x o * ∑ o with good o, N H x o = if good o then N H x o else 0 := by
    rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_eq_single o (fun o' _ ne => by
      split_ifs <;> simp [(h.isResolution H x).orthogonal o o' ne.symm]) (by simp)]
    split_ifs <;> simp [((h.isResolution H x).isProjection o).mul_self]
  have scaled : normSq (N H x o *ᵥ U H x *ᵥ ket w) = (if good o then gain t θ else a) ^ 2 * (K H x).mass o := by
    have before : normSq (N H x o *ᵥ ket w) = (K H x).mass o := by
      rw [← Complex.ofReal_inj, ← law, ← one_mulVec (ket w), ← diagonal]; simp
    have : N H x o *ᵥ U H x *ᵥ ket w = (-1 : ℂ) ^ t • ((if good o then gain t θ else a : ℝ) : ℂ) • N H x o *ᵥ ket w := by
      rw [state, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, select, ← sum]
      split_ifs
      · rw [Complex.ofReal_add, add_smul]
      · rw [zero_mulVec, smul_zero, add_zero]
    simp only [this, normSq_smul, before, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, norm_eq_abs, sq_abs]
  rw [Law.mass_ofMass, scaled]
  refine ⟨mul_le_mul_of_nonneg_right ?_ (Law.mass_nonneg _ _), fun yes => by rw [ite_eq_left yes]⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by split_ifs; exacts [abs_gain_le t θ, small]) 2

/-- **An even number of applications,** and a test whether the work register is back at its start. -/
theorem echo (h : Gives g q K) (bit : HasCirc good 0) (t : ℕ) :
    ∃ K' : Oracle → X → Law Bool, Gives (2 * t * (g + q + 2 ^ 8) + 600 * (q + 1)) q K' ∧
      ∀ H x θ, (K H x).pr (good ·) = sin θ ^ 2 → (K' H x).mass true = cos (2 * t * θ) ^ 2 := by
  obtain ⟨W, _, w, N, h, short, law⟩ := h
  obtain ⟨U, reads, hU⟩ := h.iterations bit w t
  obtain ⟨K', gives, hK'⟩ := of_unitary reads w
  have test : Computes (300 * (q + 1)) fun v : W => decide (v = w) :=
    ⟨_, HasCirc.of_bits fun _ => (hasCirc_eq_const w).congr fun v => by simp [bit_bool], by
      simp only [len_bool]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (len W)]⟩
  refine ⟨_, (gives.map test).mono ?_ short, fun H x θ angle => ?_⟩
  · nlinarith [Nat.cast_nonneg (α := ℝ) t]
  have angle : (∑ o with good o, N H x o) w w = (sin θ ^ 2 : ℝ) := by
    simp only [← angle, Law.pr_eq_sum, Matrix.sum_apply, law, Complex.ofReal_sum]
  obtain ⟨a, b, state, -, back, -⟩ := hU H x θ angle
  have : (U H x *ᵥ ket w) w = (-1) ^ t * (cos (2 * t * θ) : ℝ) := by
    rw [state, ← back, mulVec_ket]
    simp only [Pi.smul_apply, Pi.add_apply, angle, ket_self, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  simp only [Law.mass_map, decide_eq_true_eq, hK', outcomeProb_single, this, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, norm_eq_abs, sq_abs]

end Gives
end Shared.Quantum
