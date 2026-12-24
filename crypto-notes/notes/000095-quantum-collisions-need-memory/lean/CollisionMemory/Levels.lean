import CollisionMemory.Levels.Bounds
import CollisionMemory.Dial.Segment
import CollisionMemory.Model.Cutting
import CollisionMemory.Moments
import CollisionMemory.Surroundings
import Shared.LinearAlgebra.Logb
import Shared.LinearAlgebra.Numerical

/-!
# From `t` queries to `Kt` queries (Lemmas 6.13 and 10.10)

This is where `2 ^ S` becomes `S`. We bound the matrix element of a segment by a sum over all the states of the memory. That
sum is taken off the real axis, so only its logarithm is added to the slope.
-/

noncomputable section
namespace CollisionMemory
open Matrix Shared.Quantum Finset Dial
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {B d t S K : ℕ} {A E Δ lam ρ φ : ℝ}

theorem Λ_mono {d' : ℕ} (S_pos : 1 ≤ S) (S_le : S ≤ d) (le : d ≤ d') : Λ d S ≤ Λ d' S := by
  have : (0 : ℝ) < S := Nat.cast_pos.2 S_pos
  have : (0 : ℝ) < d := Nat.cast_pos.2 (S_pos.trans S_le)
  unfold Λ
  linarith [Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity : (0 : ℝ) < d / S)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 le) S.cast_nonneg)]

theorem Λ_self (S_pos : 1 ≤ S) : Λ S S = 15 := by
  have : (S : ℝ) ≠ 0 := (Nat.cast_pos.2 S_pos).ne'
  simp [Λ, div_self this]

theorem reach_le {v : ℕ} {Λ₀ : ℝ} (S_pos : 1 ≤ S) (S_le : S ≤ t) (hΛ : Λ (K * t) S ≤ Λ₀) (hv : v < K) :
    (v * t + t : ℕ) * Λ (v * t + t) S ≤ (v + 1) * t * Λ₀ :=
  (mul_le_mul_of_nonneg_left ((Λ_mono S_pos (by omega) (Nat.succ_mul v t ▸ Nat.mul_le_mul_right t hv)).trans hΛ)
    (Nat.cast_nonneg _)).trans_eq (by push_cast; ring)

/-- A point of an ellipse, at the fraction `s` of its height. -/
theorem of_mem_ellipse {b ϱ : ℝ} {θ : ℂ} (h : θ ∈ ellipse b ϱ) (hϱ : 0 < ϱ) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
    |θ.im| = |b * ((ϱ - ϱ⁻¹) / 2)| * s ∧ ‖θ‖ ^ 2 = b ^ 2 * (((ϱ + ϱ⁻¹) / 2) ^ 2 - s ^ 2) := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨u, unit, rfl⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * ϱ = z := hz ▸ Complex.exists_norm_mul_eq_self z
  have one : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, unit, one_pow]
  have eq : b * ((u * ϱ + (u * ϱ)⁻¹) / 2) = (⟨b * ((ϱ + ϱ⁻¹) / 2) * u.re, b * ((ϱ - ϱ⁻¹) / 2) * u.im⟩ : ℂ) := by
    rw [mul_inv, ← Complex.ofReal_inv]
    generalize ϱ⁻¹ = σ
    apply Complex.ext <;> simp [one] <;> ring
  refine ⟨|u.im|, abs_nonneg _, unit ▸ Complex.abs_im_le_norm u, ?_, ?_⟩
  · rw [eq]; exact abs_mul _ _
  · rw [eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk, sq_abs]
    rw [Complex.normSq_apply] at one
    have inverse := mul_inv_cancel₀ hϱ.ne'
    generalize ϱ⁻¹ = σ at inverse
    linear_combination b ^ 2 * ((ϱ + σ) / 2) ^ 2 * one - b ^ 2 * u.im ^ 2 * inverse

variable (X Y B) in
/-- The settings of modulus `exp (-lam)` are small enough for the bound on the surroundings, at a radius of about `ρ`. -/
structure Tiny (ρ lam : ℝ) : Prop where
  input : 10 ^ 7 * Fintype.card X ^ 2 * (6 * B * Fintype.card Y) ^ 2 ≤ Real.exp lam
  radius : 4 ≤ ρ * Real.exp lam

omit [DecidableEq X] [Nonempty Y] in
theorem Tiny.nonneg (tiny : Tiny X Y B ρ lam) (ρ_le : ρ ≤ 4) : 0 ≤ lam :=
  Real.one_le_exp_iff.1 (by linarith [tiny.radius, mul_le_mul_of_nonneg_right ρ_le (Real.exp_pos lam).le])

variable [NeZero B]

/-- **The sum over the memory** (equation 2.2). This is the only use of the bound on the space. -/
theorem sum_over_memory {L O F : Type} [Fintype L] [Fintype O] [Fintype F] {U : (X → Y) → Matrix O L ℂ}
    {G : (X → Y) → Ket (L × F)} {β θ α : ℂ} (hB : 1000 ≤ B) (S_pos : 1 ≤ S) (S_le : S ≤ d) (hΔ : d * Λ d S ≤ Δ)
    (memory : Fintype.card L ≤ 2 ^ S) (past : QueryState d (2 ^ S) G) (whole : QueryState d (2 ^ S) (extend U G))
    (segment : ∀ a, (collisionDial X Y B).size (fun f o => U f o a) θ ≤ Real.exp φ)
    (tiny : Tiny X Y B ρ lam) (le_θ : ρ ≤ 4 * ‖θ‖) (θ_le : ‖θ‖ ≤ 1) (hβ : ‖β‖ = Real.exp (-lam)) (hα : ‖α‖ = Real.exp (-lam)) :
    ‖(collisionDial X Y B).matrixElement (extend U G) U G β θ α‖ ≤
      Real.exp (0.36 * S + 1 + (φ + 0.2736 * (Δ * ‖θ‖) ^ 2)) := by
  have hS : (0 : ℝ) ≤ S := S.cast_nonneg
  have all : √(∑ a, (collisionDial X Y B).size (fun f o => U f o a) θ ^ 2) ≤ Real.exp (0.347 * S + φ) := by
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    calc _ ≤ ∑ _a : L, Real.exp φ ^ 2 := sum_le_sum fun a _ => pow_le_pow_left₀ (size_nonneg _ _ _) (segment a) 2
      _ ≤ Real.exp (Real.log 2) ^ S * Real.exp φ ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul, Real.exp_log two_pos]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast memory) (sq_nonneg _)
      _ ≤ _ := by
          simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          push_cast
          linarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hS]
  have reach : (d * Λ d S * ‖θ‖) ^ 2 ≤ (Δ * ‖θ‖) ^ 2 := by
    have : 0 ≤ Λ d S := by linarith [Λ_self S_pos, Λ_mono S_pos le_rfl S_le]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)) 2
  have cancel {x y : ℝ} (h : x ≤ y * Real.exp lam) : Real.exp (-lam) * x ≤ y := by
    rwa [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
  refine (surroundings U (Real.exp_pos _) (whole.hasMoments S_pos S_le hB) (past.hasMoments S_pos S_le hB) (Real.exp_pos _) hβ hα
    ((mul_one _).ge.trans (cancel (by linarith [tiny.radius, mul_le_mul_of_nonneg_right le_θ (Real.exp_pos lam).le])))
    θ_le (cancel (by rw [one_mul]; exact tiny.input))).trans ((mul_le_mul_of_nonneg_right all (by positivity)).trans ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, mul_pow _ (Λ d S), mul_pow _ (d : ℝ),
    Real.sq_sqrt (by norm_num)]
  push_cast
  linarith

/-- **One more segment.** On an ellipse, let the sizes of the segment and of its surroundings multiply to at most `exp m`. -/
theorem Dial.CoeffBound.add_segment {b ϱ m : ℝ} (past : (collisionDial X Y B).CoeffBound d S A E) (hB : 1000 ≤ B)
    (S_pos : 1 ≤ S) (S_le : S ≤ d + t) (hΔ : (d + t : ℕ) * Λ (d + t) S ≤ Δ) (b_pos : 0 < b) (b_le : b ≤ 3 / 5)
    (hϱ : ϱ = 2 ∨ ϱ = 3) (tiny : Tiny X Y B ρ lam) (ρ_le : ρ ≤ 3 * b) (hm : 0 ≤ m)
    (segment : ∀ θ ∈ ellipse b ϱ, ∃ φ, (collisionDial X Y B).SizeBound t S θ φ ∧ φ + 0.2736 * (Δ * ‖θ‖) ^ 2 ≤ m) :
    (collisionDial X Y B).CoeffBound (d + t) S (A + slopeRate b ϱ * (0.36 * S + 20 + m)) (E + slopeRate b ϱ * (2 * lam + 4)) := by
  have between : 2 ≤ ϱ ∧ ϱ ≤ 3 := by rcases hϱ with rfl | rfl <;> norm_num
  have := slopeRate_pos b_pos between.1
  have lam_nonneg := tiny.nonneg (by linarith)
  have radius {θ : ℂ} (hθ : θ ∈ ellipse b ϱ) : 3 / 4 * b ≤ ‖θ‖ ∧ ‖θ‖ ≤ 5 / 3 * b := by
    obtain ⟨s, s_nonneg, s_le, -, eq⟩ := of_mem_ellipse hθ (by linarith [between.1])
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ s_nonneg s_le : s ^ 2 ≤ 1) (sq_nonneg b)
    constructor <;> refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_ <;> rw [eq] <;>
      rcases hϱ with rfl | rfl <;> linarith [sq_nonneg b, sq_nonneg (b * s)]
  refine ⟨add_nonneg past.nonneg (by positivity), le_add_of_le_of_nonneg past.one_le (by positivity), fun {F'} _ G' state => ?_⟩
  obtain ⟨L, O, F, _, _, _, _, _, _, G, U, memory, before, isometry, restarted, whole, same⟩ := state.cut
  have bounded : (collisionDial X Y B).BoundedSegment U G b ϱ (0.36 * S + 1 + m) lam := by
    refine ⟨isometry, b_pos, between.1, between.2, by positivity, lam_nonneg, fun θ hθ β α hβ hα => ?_⟩
    obtain ⟨φ, size, le⟩ := segment θ hθ
    exact (sum_over_memory hB S_pos S_le hΔ memory (before.mono (Nat.le_add_right d t) le_rfl) whole
      (fun a => size _ _ (restarted a)) tiny (by linarith [(radius hθ).1]) (by linarith [(radius hθ).2]) hβ hα).trans
      (Real.exp_le_exp.2 (by linarith))
  have eq : (collisionDial X Y B).coeffNorm G' = (collisionDial X Y B).coeffNorm (extend U G) := by
    obtain ⟨_, _, _, G₀, V, V', hV, hV', first, second⟩ := same
    rw [first, second, coeffNorm_isometry _ hV, coeffNorm_isometry _ hV']
  obtain ⟨slope, coeff⟩ := past.le before
  rw [eq]
  refine ⟨by linarith [bounded.slope_le before.isState whole.isState], fun k => ?_⟩
  have := past.nonneg
  have := zero_le_one.trans past.one_le
  refine (bounded.coeffNorm_le (x := A + E * k) (by linarith [mul_le_mul_of_nonneg_right past.one_le k.cast_nonneg])
    fun i hi => (coeff i).trans (by gcongr)).trans_eq ?_
  exact congrArg (fun x : ℝ => x ^ k / k.factorial) (by ring)

/-- **One level.** If the computations with `t` queries have size at most `exp φ` on a disk of radius `ρ`, then each of `K`
segments adds about `(S + φ) / ρ` to the slope, provided that the surroundings are no larger than that. -/
theorem join_segments {Λ₀ : ℝ} (hB : 1000 ≤ B) (S_pos : 1 ≤ S) (S_le : S ≤ t) (hΛ : Λ (K * t) S ≤ Λ₀) (ρ_pos : 0 < ρ)
    (ρ_le : ρ ≤ 1) (tiny : Tiny X Y B ρ lam) (hφ : 0 ≤ φ) (size : ∀ θ, ‖θ‖ ≤ ρ → (collisionDial X Y B).SizeBound t S θ φ) :
    (collisionDial X Y B).CoeffBound (K * t) S (1.52 * K / ρ * (0.36 * S + 20 + φ + 0.0912 * ((K + 1) * t * Λ₀ * ρ) ^ 2))
      (1 + 1.52 * K / ρ * (2 * lam + 4)) := by
  have b_pos : 0 < 3 / 5 * ρ := by positivity
  have := slopeRate_pos (ϱ := 3) b_pos (by norm_num)
  have lam_nonneg := tiny.nonneg (by linarith)
  have rate : slopeRate (3 / 5 * ρ) 3 ≤ 1.52 / ρ := by
    have three : 1.098 ≤ Real.log 3 := by numerical
    rw [slopeRate, div_le_div_iff₀ (mul_pos b_pos (by linarith)) ρ_pos]
    linarith [mul_le_mul_of_nonneg_left three ρ_pos.le]
  have joined := CoeffBound.iterate (dial := collisionDial X Y B) (S := S) (t := t) (K := K)
    (a := slopeRate (3 / 5 * ρ) 3 * (0.36 * S + 20 + φ)) (c := slopeRate (3 / 5 * ρ) 3 * (0.2736 * (t * Λ₀ * ρ) ^ 2))
    (e := slopeRate (3 / 5 * ρ) 3 * (2 * lam + 4)) (by positivity) fun v hv A E past => by
      refine (past.add_segment (t := t) (m := φ + 0.2736 * ((v + 1) * t * Λ₀ * ρ) ^ 2) hB S_pos (by omega)
        (reach_le S_pos S_le hΛ hv) b_pos (by linarith) (.inr rfl) tiny (by linarith) (by positivity) fun θ hθ => ?_).mono
        le_rfl (le_of_eq (by ring)) le_rfl
      obtain ⟨s, -, -, -, eq⟩ := of_mem_ellipse hθ (by norm_num)
      have inside : ‖θ‖ ^ 2 ≤ ρ ^ 2 := by rw [eq]; linarith [sq_nonneg (ρ * s)]
      exact ⟨φ, size θ (le_of_pow_le_pow_left₀ two_ne_zero ρ_pos.le inside),
        by linarith [mul_le_mul_of_nonneg_left inside (sq_nonneg ((v + 1) * t * Λ₀))]⟩
  have scale {x : ℝ} (hx : 0 ≤ x) : K * slopeRate (3 / 5 * ρ) 3 * x ≤ 1.52 * K / ρ * x :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left rate K.cast_nonneg).trans_eq (by ring)) hx
  exact joined.mono le_rfl (Eq.trans_le (by ring) (scale (by positivity)))
    (by linarith [scale (by positivity : 0 ≤ 2 * lam + 4)])

end CollisionMemory
