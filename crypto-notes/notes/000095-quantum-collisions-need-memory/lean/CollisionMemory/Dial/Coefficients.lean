import CollisionMemory.Dial.Basic
import CollisionMemory.Analysis.TwoVariables

/-!
# The Taylor coefficients of a state (Definition 6.6)

A state is a power series `G[θ] = G₀ + G₁ θ + G₂ θ² + ⋯`. Its size bounds the norms of the coefficients by Cauchy's estimate,
and they bound its size by the triangle inequality.
-/

noncomputable section
namespace CollisionMemory.Dial
open Matrix Shared.Quantum Finset ComplexConjugate
variable {I E E' : Type} [Fintype E] [Fintype E'] (dial : Dial I) {G : I → Ket E}

/-- The norm `‖G_k‖` of a Taylor coefficient. For `k = 1` it is the **slope.** -/
def coeffNorm (G : I → Ket E) (k : ℕ) : ℝ := √(taylorCoeff₂ k k (dial.overlap G G)).re

theorem size_nonneg (G : I → Ket E) (θ : ℂ) : 0 ≤ dial.size G θ := Real.sqrt_nonneg _

theorem coeffNorm_nonneg (G : I → Ket E) (k : ℕ) : 0 ≤ dial.coeffNorm G k := Real.sqrt_nonneg _

/-! ## Inner products -/

theorem entire_triple {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {a b c : Z → ℂ} (ha : Entire a) (hb : Entire b)
    (hc : Entire c) (v u g : I → ℂ) : Entire fun z => dial.triple (a z) (b z) (c z) v u g :=
  (dial.entire v u g).comp (ha.prodMk (hb.prodMk hc))

theorem entire_pair (v g : I → ℂ) : Entire₂ fun β α => dial.pair β α v g := by
  simpa only [dial.triple_one] using dial.entire_triple contDiff_fst (contDiff_const (c := 0)) contDiff_snd v 1 g

theorem entire_overlap (G' G : I → Ket E) : Entire₂ (dial.overlap G' G) := ContDiff.sum fun _ _ => dial.entire_pair _ _

theorem isGram_pair : IsGram fun p q : ℂ × (I → ℂ) => dial.pair (conj p.1) q.1 (star p.2) q.2 :=
  (dial.positive 0 1).congr fun p q => by rw [star_one, mul_one, dial.triple_one]

/-- At a real setting `θ`, the vectors `u[θ] g[α]` have the expected inner products. -/
theorem isGram_triple [Finite I] (θ : ℝ) : IsGram fun p q : ℂ × (I → ℂ) × (I → ℂ) =>
    dial.triple (conj p.1) θ q.1 (star p.2.2) (star p.2.1 * q.2.1) q.2.2 := by
  classical
  have := Fintype.ofFinite I
  refine (IsGram.sum univ fun f _ => (IsGram.rankOne fun p : ℂ × (I → ℂ) × (I → ℂ) => p.2.1 f).mul
    ((dial.positive θ (ket f)).comp fun p : ℂ × (I → ℂ) × (I → ℂ) => (p.1, p.2.2))).congr fun p q => ?_
  have points : star p.2.1 * q.2.1 = ∑ f, (conj (p.2.1 f) * q.2.1 f) • (star (ket f) * ket f) := by
    funext x; simp [Finset.sum_apply, ket_def]
  simp only [points, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

theorem isGram_overlap : IsGram fun p q : ℂ × (I → Ket E) => dial.overlap p.2 q.2 (conj p.1) q.1 :=
  IsGram.sum _ fun e _ => dial.isGram_pair.comp fun p : ℂ × (I → Ket E) => (p.1, fun f => p.2 f e)

theorem isGram_coeff : IsGram fun p q : ℕ × (I → Ket E) => taylorCoeff₂ p.1 q.1 (dial.overlap p.2 q.2) :=
  IsGram.taylorCoeff₂ (K := dial.overlap) dial.isGram_overlap dial.entire_overlap

theorem coeffNorm_sq (G : I → Ket E) (k : ℕ) : dial.coeffNorm G k ^ 2 = (taylorCoeff₂ k k (dial.overlap G G)).re :=
  Real.sq_sqrt (Complex.nonneg_iff.1 (dial.isGram_coeff.nonneg (k, G))).1

theorem norm_coeff_overlap_le (G' G : I → Ket E) (k i : ℕ) :
    ‖taylorCoeff₂ k i (dial.overlap G' G)‖ ≤ dial.coeffNorm G' k * dial.coeffNorm G i :=
  dial.isGram_coeff.cauchy_schwarz (k, G') (i, G)

/-- If `K` gives the inner products of a component of `G[θ]`, then its coefficients are components of those of `G`. -/
theorem component_le {K : ℂ → ℂ → ℂ} (hK : Entire₂ K)
    (part : IsGram fun β α : ℂ => dial.overlap G G (conj β) α - K (conj β) α) (k : ℕ) :
    (taylorCoeff₂ k k K).re ≤ dial.coeffNorm G k ^ 2 := by
  have rest := IsGram.taylorCoeff₂ (K := fun (_ _ : Unit) β α => dial.overlap G G β α - K β α) (part.comp Prod.fst)
    fun _ _ => ContDiff.sub (dial.entire_overlap G G) hK
  have nonneg := (Complex.nonneg_iff.1 (rest.nonneg (k, ()))).1
  simp only [taylorCoeff₂_sub (dial.entire_overlap G G) hK, Complex.sub_re] at nonneg
  rw [coeffNorm_sq]
  linarith

/-! ## Isometries, unit vectors and constant states -/

theorem overlap_isometry [DecidableEq E] {V : Matrix E' E ℂ} (hV : IsIsometry V) (G : I → Ket E) :
    dial.overlap (fun f => V *ᵥ G f) (fun f => V *ᵥ G f) = dial.overlap G G := by
  funext β α
  have expand (e : E') : (fun f => (V *ᵥ G f) e) = ∑ a, V e a • fun f => G f a := by
    funext f; simp [mulVec, dotProduct, Finset.sum_apply]
  have orthonormal (a b : E) : ∑ e, star (V e a) * V e b = if a = b then 1 else 0 := congrFun (congrFun hV a) b
  calc _ = ∑ b, ∑ a, (∑ e, star (V e a) * V e b) * dial.pair β α (star fun f => G f a) fun f => G f b := by
        simp only [overlap, expand, star_sum, star_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine sum_comm.trans (sum_congr rfl fun b _ => sum_comm.trans ?_)
        exact sum_congr rfl fun a _ => sum_congr rfl fun e _ => by ring
    _ = _ := by simp only [orthonormal]; simp [overlap]

theorem coeffNorm_isometry [DecidableEq E] {V : Matrix E' E ℂ} (hV : IsIsometry V) (G : I → Ket E) :
    dial.coeffNorm (fun f => V *ᵥ G f) = dial.coeffNorm G := by
  unfold coeffNorm; rw [dial.overlap_isometry hV]

/-- At a real setting, a state has length one. -/
theorem overlap_real [Finite I] (unit : ∀ f, IsState (G f)) (θ : ℝ) : dial.overlap G G θ θ = 1 := by
  have each (g : I → ℂ) : dial.pair θ θ (star g) g = conj (dial.pair θ θ 1 (star g * g)) := by
    -- Multiplication by `star g` is the adjoint of multiplication by `g`.
    simpa [dial.triple_self] using (dial.isGram_triple θ |>.conj_eq (θ, g, 1) (θ, 1, g)).symm
  have total : ∑ e, (star fun f => G f e) * (fun f => G f e) = (1 : I → ℂ) := by
    funext f; rw [Finset.sum_apply]; exact (unit f).braket_self
  simp only [overlap, each]
  rw [← map_sum, ← map_sum, total, dial.pair_one, map_one]

theorem size_real [Finite I] (unit : ∀ f, IsState (G f)) (θ : ℝ) : dial.size G θ = 1 := by
  simp [size, dial.overlap_real unit]

theorem coeffNorm_zero [Finite I] (unit : ∀ f, IsState (G f)) : dial.coeffNorm G 0 = 1 := by
  have one := dial.overlap_real unit 0
  rw [Complex.ofReal_zero] at one
  simp [coeffNorm, taylorCoeff₂_zero_zero, one]

/-- A state that ignores the input does not move. -/
theorem coeffNorm_const (ψ : Ket E) {k : ℕ} (hk : k ≠ 0) : dial.coeffNorm (fun _ => ψ) k = 0 := by
  have multiple (c : ℂ) : (fun _ : I => c) = c • (1 : I → ℂ) := by funext f; simp
  have constant : dial.overlap (fun _ : I => ψ) (fun _ => ψ) = fun _ _ => ∑ e, ψ e * star (ψ e) := by
    funext β α
    refine sum_congr rfl fun e _ => ?_
    rw [multiple (ψ e)]
    simp [dial.pair_one]
  simp [coeffNorm, constant, taylorCoeff₂, taylorCoeff_const, hk]

/-! ## Size and coefficients -/

/-- Cauchy's estimate for a state. -/
theorem coeffNorm_le_of_size {r B : ℝ} (hr : 0 < r) (h : ∀ θ, ‖θ‖ = r → dial.size G θ ≤ B) (k : ℕ) :
    dial.coeffNorm G k ≤ B / r ^ k := by
  have hB : 0 ≤ B := (dial.size_nonneg G r).trans (h r (by simp [hr.le]))
  have torus (β α : ℂ) (hβ : ‖β‖ = r) (hα : ‖α‖ = r) : ‖dial.overlap G G β α‖ ≤ B * B := by
    simpa using (dial.isGram_overlap.cauchy_schwarz (conj β, G) (α, G)).trans
      (mul_le_mul (h (conj β) (by simpa using hβ)) (h α hα) (Real.sqrt_nonneg _) hB)
  refine Real.sqrt_le_iff.2 ⟨by positivity, (Complex.re_le_norm _).trans ?_⟩
  exact ((dial.entire_overlap G G).norm_taylorCoeff₂_le hr torus k k).trans_eq (by ring)

/-- Summing the series. -/
theorem size_le_of_coeffNorm {θ : ℂ} {B : ℝ} (h : ∀ n, ∑ k ∈ range n, dial.coeffNorm G k * ‖θ‖ ^ k ≤ B) :
    dial.size G θ ≤ B := by
  have hB : 0 ≤ B := by simpa using h 0
  have series {f : ℂ → ℂ} (hf : Entire f) {c : ℝ} (hc : 0 ≤ c) (le : ∀ k, ‖taylorCoeff k f‖ ≤ c * dial.coeffNorm G k)
      {z : ℂ} (hz : ‖z‖ = ‖θ‖) : ‖f z‖ ≤ c * B := by
    refine norm_le_of_taylorCoeff hf fun n => le_trans ?_ (mul_le_mul_of_nonneg_left (h n) hc)
    rw [Finset.mul_sum, hz]
    exact sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right (le k) (by positivity)).trans_eq (mul_assoc _ _ _)
  have entire := dial.entire_overlap G G
  refine Real.sqrt_le_iff.2 ⟨hB, (Complex.re_le_norm _).trans ?_⟩
  rw [sq]
  exact series (entire.left θ) hB (fun k =>
    (series (entire.coeff k) (dial.coeffNorm_nonneg G k) (dial.norm_coeff_overlap_le G G k) rfl).trans_eq (mul_comm _ _))
    (by simp)

/-- The coefficient of `θ²` in the probability of the outcomes `s`, as in the proof of Lemma 6.17(b). -/
theorem norm_taylorCoeff_two_le [Finite I] (unit : ∀ f, IsState (G f)) (s : Finset E) :
    ‖taylorCoeff 2 fun θ => ∑ e ∈ s, dial.pair θ θ (star fun f => G f e) fun f => G f e‖ ≤
      2 * dial.coeffNorm G 2 + dial.coeffNorm G 1 ^ 2 := by
  classical
  let H : I → Ket s := fun f e => G f e
  have eq (β α : ℂ) : ∑ e ∈ s, dial.pair β α (star fun f => G f e) (fun f => G f e) = dial.overlap H H β α :=
    (sum_coe_sort s _).symm
  have le (k : ℕ) : dial.coeffNorm H k ≤ dial.coeffNorm G k := by
    refine Real.sqrt_le_iff.2 ⟨dial.coeffNorm_nonneg G k, dial.component_le (dial.entire_overlap H H) ?_ k⟩
    refine (IsGram.sum sᶜ fun e _ => dial.isGram_pair.comp fun α : ℂ => (α, fun f => G f e)).congr fun β α => ?_
    rw [← eq]
    exact eq_sub_of_add_eq (sum_compl_add_sum s _)
  have term (k i : ℕ) := (dial.norm_coeff_overlap_le H H k i).trans
    (mul_le_mul (le k) (le i) (dial.coeffNorm_nonneg H i) (dial.coeffNorm_nonneg G k))
  simp only [eq]
  rw [(dial.entire_overlap H H).taylorCoeff_diagonal]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => term k (2 - k)).trans_eq ?_)
  simp [sum_range_succ, dial.coeffNorm_zero unit]
  ring

end CollisionMemory.Dial
