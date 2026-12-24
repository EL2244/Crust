import Quantum.Proof.BaseForm
/-! # Samples, part one: squared norms with weights, and a test as an operator -/
noncomputable section
namespace Vrf.Qrom.Samples
open Classical Finset Function Quantum
variable {ι Y : Type} [Fintype ι] [Fintype Y] {w : ι → ℝ}

def sq (w : ι → ℝ) (u : ι → ℂ) : ℝ := ∑ i, w i * ‖u i‖ ^ 2
def ip (w : ι → ℝ) (u v : ι → ℂ) : ℝ := ∑ i, w i * ((starRingEnd ℂ) (u i) * v i).re
def nrm (w : ι → ℝ) (u : ι → ℂ) : ℝ := √(sq w u)
theorem sq_nonneg' (hw : ∀ i, 0 ≤ w i) (u : ι → ℂ) : 0 ≤ sq w u := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
theorem nrm_nonneg (u : ι → ℂ) : 0 ≤ nrm w u := Real.sqrt_nonneg _
theorem nrm_sq (hw : ∀ i, 0 ≤ w i) (u : ι → ℂ) : nrm w u ^ 2 = sq w u := Real.sq_sqrt (sq_nonneg' hw u)
theorem sq_add (u v : ι → ℂ) : sq w (u + v) = sq w u + 2 * ip w u v + sq w v := by
  simp only [sq, ip, mul_sum, ← sum_add_distrib, Pi.add_apply]
  refine sum_congr rfl fun z _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring
theorem sq_smul (c : ℝ) (u : ι → ℂ) : sq w ((c : ℂ) • u) = c ^ 2 * sq w u := by
  simp only [sq, mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  exact sum_congr rfl fun _ _ => by ring
theorem nrm_smul {c : ℝ} (hc : 0 ≤ c) (u : ι → ℂ) : nrm w ((c : ℂ) • u) = c * nrm w u := by
  rw [nrm, sq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, nrm]
theorem nrm_add (hw : ∀ i, 0 ≤ w i) (u v : ι → ℂ) : nrm w (u + v) ≤ nrm w u + nrm w v := by
  have e (u : ι → ℂ) : sq w u = ∑ i, (√(w i) * ‖u i‖) ^ 2 := sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hw i)]
  simp only [nrm, e]
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)) (sqrt_sum_add_sq_le univ _ _)
  rw [← mul_add]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)) 2
/-- Branches that share out two squared norms share out the square of their weighted sum. -/
theorem branch {J : Type} (s : Finset J) {a b : J → ℝ} {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (ha : ∑ j ∈ s, a j ^ 2 ≤ A ^ 2) (hb : ∑ j ∈ s, b j ^ 2 ≤ B ^ 2) : ∑ j ∈ s, (a j + η * b j) ^ 2 ≤ (A + η * B) ^ 2 := by
  have k := sqrt_sum_add_sq_le s a fun j => η * b j
  have e : ∑ j ∈ s, (η * b j) ^ 2 ≤ (η * B) ^ 2 := by
    simp only [mul_pow, ← mul_sum]; exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
  exact (Real.sqrt_le_iff.1 (k.trans (add_le_add (Real.sqrt_le_iff.2 ⟨hA, ha⟩) (Real.sqrt_le_iff.2 ⟨by positivity, e⟩)))).2
/-- Jensen's inequality for a mean of complex numbers. -/
theorem jensen {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1) (u : ι → ℂ) : ‖∑ i, (p i : ℂ) * u i‖ ^ 2 ≤ ∑ i, p i * ‖u i‖ ^ 2 := by
  have a : ‖∑ i, (p i : ℂ) * u i‖ ≤ ∑ i, √(p i) * (√(p i) * ‖u i‖) := (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i), ← mul_assoc, Real.mul_self_sqrt (hp i)])
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
  simp only [mul_pow, Real.sq_sqrt (hp _), one, one_mul]

/-- A flip of the flag, and a fresh draw of the cell's sample. -/
structure Flip (w : ι → ℝ) (p : Y → ℝ) where
  (fl : ι → ι) (θ : Y × ι → Y × ι) (fl_fl : Involutive fl) (w_fl : ∀ i, w (fl i) = w i) (θ_θ : Involutive θ)
  (w_θ : ∀ a, p (θ a).1 * w (θ a).2 = p a.1 * w a.2) (idem : ∀ y y' i, (θ (y', (θ (y, i)).2)).2 = (θ (y', i)).2)
  (comm : ∀ y i, fl (θ (y, i)).2 = (θ (y, fl i)).2)
namespace Flip
set_option linter.unusedSectionVars false
variable {p : Y → ℝ} (F : Flip w p)
def proj (u : ι → ℂ) (i : ι) : ℂ := ∑ y, (p y : ℂ) * u (F.θ (y, i)).2
/-- The exact test. -/
def exact (u : ι → ℂ) : ι → ℂ := u - F.proj u + F.proj u ∘ F.fl
/-- The test with a share ε of the cell itself among the copies. -/
def rough (ε : ℝ) (u : ι → ℂ) : ι → ℂ := ((ε : ℂ) • u ∘ F.fl) + ((1 - ε : ℝ) : ℂ) • F.exact u
theorem sq_fl (u : ι → ℂ) : sq w (u ∘ F.fl) = sq w u := by
  rw [sq, sq, ← Equiv.sum_comp F.fl_fl.toPerm]
  exact sum_congr rfl fun i _ => by simp [F.w_fl, F.fl_fl i]
theorem ip_proj (u v : ι → ℂ) : ip w u (F.proj v) = ip w (F.proj u) v := by
  have l : ip w u (F.proj v) = ∑ a : Y × ι, p a.1 * w a.2 * ((starRingEnd ℂ) (u a.2) * v (F.θ a).2).re := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun i _ => ?_
    simp only [proj, mul_sum, Complex.re_sum]
    exact sum_congr rfl fun y _ => by rw [mul_left_comm _ (p y : ℂ), Complex.re_ofReal_mul]; ring
  have r : ip w (F.proj u) v = ∑ a : Y × ι, p a.1 * w a.2 * ((starRingEnd ℂ) (u (F.θ a).2) * v a.2).re := by
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun i _ => ?_
    simp only [proj, map_sum, sum_mul, mul_sum, Complex.re_sum, map_mul, Complex.conj_ofReal]
    exact sum_congr rfl fun y _ => by rw [mul_assoc (p y : ℂ), Complex.re_ofReal_mul]; ring
  rw [l, r, ← Equiv.sum_comp F.θ_θ.toPerm]
  exact sum_congr rfl fun a _ => by simp only [Involutive.coe_toPerm, F.w_θ, F.θ_θ a]
theorem proj_sub (u v : ι → ℂ) : F.proj (u - v) = F.proj u - F.proj v := by
  funext i; simp only [proj, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem proj_fl (u : ι → ℂ) : F.proj u ∘ F.fl = F.proj (u ∘ F.fl) := by
  funext i; simp only [proj, comp, F.comm]
theorem rough_sub (ε : ℝ) (u v : ι → ℂ) : F.rough ε (u - v) = F.rough ε u - F.rough ε v := by
  funext i; simp only [rough, exact, proj_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, comp, smul_eq_mul]; ring
variable (one : ∑ y, p y = 1) (hw : ∀ i, 0 ≤ w i)
include one
theorem proj_proj (u : ι → ℂ) : F.proj (F.proj u) = F.proj u := by
  funext i
  simp only [proj, F.idem, ← sum_mul]
  rw [← Complex.ofReal_sum, one]; simp
theorem sq_orth (u v : ι → ℂ) : sq w (u - F.proj u + F.proj v) = sq w (u - F.proj u) + sq w (F.proj v) := by
  rw [sq_add, ip_proj, proj_sub, F.proj_proj one, sub_self]; simp [ip]
theorem sq_exact (u : ι → ℂ) : sq w (F.exact u) = sq w u := by
  rw [exact, proj_fl, F.sq_orth one, ← proj_fl, sq_fl, ← F.sq_orth one, sub_add_cancel]
include hw
theorem sq_rest (u : ι → ℂ) : sq w (u - F.proj u) ≤ sq w u := by
  have := F.sq_orth one u u
  rw [sub_add_cancel] at this
  linarith [sq_nonneg' hw (F.proj u)]
theorem nrm_rough {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u : ι → ℂ) : nrm w (F.rough ε u) ≤ nrm w u := by
  refine (nrm_add hw _ _).trans_eq ?_
  rw [nrm_smul h0, nrm_smul (by linarith), nrm, nrm, nrm, sq_fl, F.sq_exact one]; ring
/-- Where the part of `v` that the test refuses has a clear flag, a test moves the distance to the exact run by `√2 ε` at most. -/
theorem step {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (u v : ι → ℂ)
    (clear : ∀ i, (v - F.proj v) i = 0 ∨ (v - F.proj v) (F.fl i) = 0) :
    nrm w (F.rough ε u - F.exact v) ≤ nrm w (u - v) + √2 * ε * nrm w v := by
  have e : F.rough ε u - F.exact v = F.rough ε (u - v) + (ε : ℂ) • ((v - F.proj v) ∘ F.fl + ((-1 : ℝ) : ℂ) • (v - F.proj v)) := by
    rw [rough_sub]; funext i
    simp only [rough, exact, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, comp, smul_eq_mul]; push_cast; ring
  rw [e]
  refine (nrm_add hw _ _).trans (add_le_add (F.nrm_rough one hw h0 h1 _) ?_)
  rw [nrm_smul h0, mul_comm √2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  have z : ip w ((v - F.proj v) ∘ F.fl) (((-1 : ℝ) : ℂ) • (v - F.proj v)) = 0 :=
    sum_eq_zero fun i _ => by rcases clear i with c | c <;> simp only [comp, Pi.smul_apply, c] <;> simp
  rw [nrm, nrm, sq_add, z, sq_smul, sq_fl, ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith [F.sq_rest one hw v])
end Flip
end Vrf.Qrom.Samples
