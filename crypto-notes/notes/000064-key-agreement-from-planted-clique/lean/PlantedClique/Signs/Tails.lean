import PlantedClique.Signs.Noise
import Shared.Probability.Concentration.SubGaussian
import Shared.Probability.Concentration.Jensen

/-!
# Tail bounds

Whenever the paper says without explanation that something holds with overwhelming probability, it is using Hoeffding's
bound. We apply it to vectors that are a fixed one plus sub-Gaussian noise. This property, `Around`, holds for
independent signs, and is kept by linear maps and by adding more noise.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] {μ : Law (I → ℝ)} {u : I → ℝ} {v v' : ℝ} {K : ℕ}

/-- A vector drawn from `μ` is `u` plus noise whose tails are no heavier than those of a Gaussian of variance `v`. This
is the form for vectors of a sub-Gaussian random number (see `Around.subGaussian`). -/
def Around (μ : Law (I → ℝ)) (u : I → ℝ) (v : ℝ) : Prop :=
  ∀ w, (μ.ex fun x => Real.exp (w ⬝ᵥ x)) ≤ Real.exp (w ⬝ᵥ u + v * (w ⬝ᵥ w) / 2)

/-! ## Rules -/

namespace Around

theorem mono (h : Around μ u v) (le : v ≤ v') : Around μ u v' := fun w => (h w).trans <| by
  rw [dotProduct_self_eq_l2Norm_sq]
  gcongr

/-- Noise on top of noise. -/
theorem bind (h : Around μ u v) {f : (I → ℝ) → Law (I → ℝ)} (hf : ∀ x ∈ μ.support, Around (f x) x v') :
    Around (μ.bind f) u (v + v') := fun w =>
  calc _ ≤ μ.ex fun x => Real.exp (w ⬝ᵥ x) * Real.exp (v' * (w ⬝ᵥ w) / 2) :=
        μ.ex_mono_support fun x mem => (hf x mem w).trans_eq (Real.exp_add _ _)
    _ ≤ Real.exp (w ⬝ᵥ u + v * (w ⬝ᵥ w) / 2) * Real.exp (v' * (w ⬝ᵥ w) / 2) := by grw [Law.ex_mul_const, h w]
    _ = _ := (Real.exp_add _ _).symm.trans (congrArg _ (by ring))

theorem const_add (h : Around μ u v) (a : I → ℝ) : Around (μ.map (a + ·)) (a + u) v := fun w => by
  simp only [Law.ex_map, dotProduct_add, add_assoc, Real.exp_add (w ⬝ᵥ a), Law.ex_const_mul]
  grw [h w]

/-- A linear map widens the noise by at most its norm. -/
theorem mulVec (h : Around μ u v) (hv : 0 ≤ v) {A : Matrix J I ℝ} {c : ℝ} (hA : A.opNorm ≤ c) :
    Around (μ.map (A *ᵥ ·)) (A *ᵥ u) (c ^ 2 * v) := fun w => by
  simp only [Law.ex_map, dotProduct_mulVec]
  grw [h _, dotProduct_self_eq_l2Norm_sq, dotProduct_self_eq_l2Norm_sq, l2Norm_vecMul_le w A, hA]
  exact le_of_eq (by ring_nf)

/-- A noisy matrix times a fixed vector. -/
theorem mat_mulVec {μ : Law (I × J → ℝ)} {u : I × J → ℝ} (h : Around μ u v) (ψ : J → ℝ) :
    Around (μ.map (mat · *ᵥ ψ)) (mat u *ᵥ ψ) (v * ψ ⬝ᵥ ψ) := fun w => by
  have bound := h (outer w ψ)
  rw [outer_dotProduct_outer, mul_comm (w ⬝ᵥ w), ← mul_assoc] at bound
  simpa only [Law.ex_map, outer_dotProduct] using bound

/-- The moment generating function of a linear form. -/
theorem ex_exp_le (h : Around μ u v) {w : I → ℝ} {V : ℝ} (variance : v * (w ⬝ᵥ w) ≤ V) (l : ℝ) :
    (μ.ex fun x => Real.exp (l * (w ⬝ᵥ x - w ⬝ᵥ u))) ≤ Real.exp (V * l ^ 2 / 2) := by
  have centered := h.const_add (-u) (l • w)
  simp only [Law.ex_map, neg_add_cancel, dotProduct_zero, zero_add] at centered
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, neg_add_eq_sub, dotProduct_sub, ← mul_sub] at centered
  exact centered.trans (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right variance (sq_nonneg l)]))

/-- The center is the mean. -/
theorem ex_dotProduct (h : Around μ u v) (w : I → ℝ) : (μ.ex fun x => w ⬝ᵥ x) = w ⬝ᵥ u := by
  obtain ⟨V, pos, variance⟩ : ∃ V : ℝ, 0 < V ∧ v * (w ⬝ᵥ w) ≤ V :=
    ⟨max 1 _, lt_max_of_lt_left one_pos, le_max_right _ _⟩
  -- If the two differ by V l, then Jensen's inequality gives V l² ≤ V l² / 2.
  obtain ⟨l, gap⟩ : ∃ l, (μ.ex fun x => w ⬝ᵥ x) - w ⬝ᵥ u = V * l := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  have jensen := Real.exp_le_exp.1 ((μ.jensen_exp _).trans (h.ex_exp_le variance l))
  rw [Law.ex_const_mul, Law.ex_sub, Law.ex_const, gap] at jensen
  have zero : l = 0 := by_contra fun nonzero => by linarith [mul_pos pos (sq_pos_of_ne_zero nonzero)]
  rw [← sub_eq_zero, gap, zero, mul_zero]

theorem ex_apply (h : Around μ u v) (i : I) : (μ.ex fun x => x i) = u i := by
  classical
  simpa using h.ex_dotProduct (Pi.single i 1)

/-- So every linear form is sub-Gaussian, in the sense of the shared library and of Mathlib. -/
theorem subGaussian (h : Around μ u v) {w : I → ℝ} {V : ℝ} (variance : v * (w ⬝ᵥ w) ≤ V) : μ.SubGaussian (w ⬝ᵥ ·) V :=
  fun l => by simpa only [h.ex_dotProduct] using h.ex_exp_le variance l

/-- Hoeffding's bound. -/
theorem tail (h : Around μ u v) (w : I → ℝ) {σ t : ℝ} (hσ : 0 < σ) (variance : v * (w ⬝ᵥ w) ≤ σ ^ 2) (ht : 0 ≤ t) :
    (μ.pr fun x => t * σ < |w ⬝ᵥ x - w ⬝ᵥ u|) ≤ 2 * Real.exp (-(t ^ 2 / 2)) := by
  have bound := (h.subGaussian variance).abs (mul_nonneg ht hσ.le)
  rw [h.ex_dotProduct, show (t * σ) ^ 2 / (2 * σ ^ 2) = t ^ 2 / 2 by field_simp] at bound
  exact (μ.pr_mono fun _ => le_of_lt).trans bound

/-- Clipping changes a number only if it is at least 1/2 away from the center `c`. -/
private theorem abs_clip_sub_le_exp {c l : ℝ} (hc : |c| ≤ 1 / 2) (hl : 1 ≤ l) (z : ℝ) :
    |clip z - z| ≤ (Real.exp (l * (z - c)) + Real.exp (-l * (z - c))) * Real.exp (-(l / 2)) := by
  obtain ⟨_, _⟩ := abs_le.1 hc
  have grows {d e : ℝ} (hd : 0 ≤ d) (le : d + 1 / 2 ≤ e) : d ≤ Real.exp (l * e + -(l / 2)) :=
    le_trans (by nlinarith only [hd, le, hl]) (Real.add_one_le_exp _)
  rw [add_mul, ← Real.exp_add, ← Real.exp_add, neg_mul_comm]
  rcases clip_cases z with ⟨_, e⟩ | ⟨-, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (grows (abs_nonneg _) (by rw [abs_of_nonneg] <;> linarith))
  · rw [sub_self, abs_zero]; positivity
  · exact le_add_of_le_of_nonneg (grows (abs_nonneg _) (by rw [abs_of_nonpos] <;> linarith)) (Real.exp_pos _).le

/-- A narrow linear form that is centered in [-1/2, 1/2] is hardly changed by clipping. -/
theorem ex_abs_clip_sub_le (h : Around μ u v) {w : I → ℝ} {t : ℝ} (ht : 2 ≤ t) (narrow : v * (w ⬝ᵥ w) ≤ 1 / t)
    (centered : |w ⬝ᵥ u| ≤ 1 / 2) : (μ.ex fun x => |clip (w ⬝ᵥ x) - w ⬝ᵥ x|) ≤ 2 * Real.exp (-(t / 8)) := by
  grw [abs_clip_sub_le_exp (l := t / 2) centered (by linarith), Law.ex_mul_const, Law.ex_add, h.ex_exp_le narrow,
    h.ex_exp_le narrow, neg_sq, ← two_mul, mul_assoc, ← Real.exp_add]
  exact (congrArg (2 * Real.exp ·) (by field)).le

/-- In particular, clipping hardly changes the mean of a small multiple of one entry. -/
theorem abs_ex_clip_sub_le (h : Around μ u v) {a t : ℝ} {i : I} (ht : 2 ≤ t) (narrow : v * a ^ 2 ≤ 1 / t)
    (centered : |a * u i| ≤ 1 / 2) : |(μ.ex fun x => clip (a * x i)) - a * u i| ≤ 2 * Real.exp (-(t / 8)) := by
  classical
  have clipping := h.ex_abs_clip_sub_le (w := Pi.single i a) ht
  simp only [single_dotProduct, Pi.single_eq_same, ← sq] at clipping
  rw [← h.ex_apply i, ← Law.ex_const_mul]
  exact (μ.abs_ex_sub_le fun _ => le_rfl).trans (clipping narrow centered)

end Around

/-! ## Signs and their sums -/

/-- Hoeffding's lemma, for independent signs. -/
theorem around_signs (h : ∀ i, |u i| ≤ 1) : Around ((signs u).map fun y i => sgn (y i)) u 1 := fun w => by
  have each (i : I) : ((randomSign (u i)).ex fun b => Real.exp (1 * (w i * sgn b)))
      ≤ Real.exp (w i * u i + w i * w i / 2) := by
    have hoeffding := Law.subGaussian_of_abs_le (μ := randomSign (u i)) (fun b _ => (abs_sgn b).le) (w i)
    simp only [ex_randomSign_sgn, clip_of_abs_le (h i), mul_sub, Real.exp_sub, Law.ex_div_const] at hoeffding
    simpa [Real.exp_add, sq] using (div_le_iff₀' (Real.exp_pos _)).1 hoeffding
  simpa only [one_mul, sum_add_distrib, ← sum_div, Law.ex_map, dotProduct, signs] using
    Law.ex_pi_exp_sum_le (S := univ) fun i _ => each i

/-- A noisy copy of `u` has tails no heavier than those of `u` plus standard Gaussian noise. -/
theorem around_noisyCopy (h : ∀ i, |u i| ≤ √K) : Around (noisyCopy K u) u 1 := fun w => by
  -- A linear form in the sums is a linear form in the signs, with coefficients of the same length.
  have bound := around_signs (u := fun q : I × Fin K => u q.1 / √K) (fun q => abs_div_sqrt_le (h q.1))
    fun q => w q.1 / √K
  have form (y : I × Fin K → Bool) : w ⬝ᵥ rowSum y = (fun q => w q.1 / √K) ⬝ᵥ fun q => sgn (y q) := by
    simp only [dotProduct, rowSum, Fintype.sum_prod_type, Fintype.card_fin, ← mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [noisyCopy, Law.ex_map, form]
  refine bound.trans (Real.exp_le_exp.2 ?_)
  -- Without any signs, both `u` and its copy are 0.
  obtain rfl | pos := K.eq_zero_or_pos
  · obtain rfl : u = 0 := funext fun i => by simpa using h i
    simpa [dotProduct_self_eq_l2Norm_sq w, dotProduct.eq_1 (m := I × Fin 0)] using by positivity
  have repeated (a b : I → ℝ) : (fun q : I × Fin K => a q.1 / √K) ⬝ᵥ (fun q => b q.1 / √K) = a ⬝ᵥ b := by
    simp [dotProduct, Fintype.sum_prod_type, div_mul_div_comm, mul_div_cancel₀, pos.ne']
  rw [repeated, repeated]

/-- Adding noise to `u` and then taking a noisy copy gives `u` plus noise of variance 2. -/
theorem Around.noisyCopy_add (h : Around μ 0 1) (bounded : ∀ g ∈ μ.support, ∀ i, |u i + g i| ≤ √K) :
    Around (μ.bind fun g => noisyCopy K (u + g)) u 2 := by
  have copy : Around ((μ.map (u + ·)).bind (noisyCopy K)) (u + 0) (1 + 1) := (h.const_add u).bind fun _ mem => by
    obtain ⟨g, drawn, rfl⟩ := Law.mem_support_map.1 mem
    exact around_noisyCopy (bounded g drawn)
  rwa [add_zero, one_add_one_eq_two, Law.map_bind] at copy

theorem around_noise : Around (noise K I) 0 1 := noisyCopy_zero (I := I) ▸ around_noisyCopy fun _ => by simp

/-- A matrix of norm at most 1 does not widen noise. -/
theorem around_mulVec_noise {A : Matrix J I ℝ} (hA : A.opNorm ≤ 1) : Around ((noise K I).map (A *ᵥ ·)) 0 1 := by
  simpa only [mulVec_zero, one_pow, one_mul] using (around_noise (K := K)).mulVec zero_le_one hA

end PlantedClique
