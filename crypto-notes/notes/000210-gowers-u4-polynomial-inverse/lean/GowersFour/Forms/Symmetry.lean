import GowersFour.Correlation.Twisted
import GowersFour.Forms.SliceRank
import GowersFour.Forms.Integration
/-!
# Making a form integrable (Sections 9.2 to 9.4)

Derivatives commute, so a form that correlates with them is nearly symmetric. When `p ≤ 3` it also nearly satisfies the
one extra identity that derivatives do. Each time we find a large subspace on which the identity holds exactly, and
project onto it.
-/

noncomputable section

open BigOperators Finset ComplexConjugate

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] {f : G → ℂ} {r : ℝ}

/-! ## The symmetry argument of Green and Tao -/

/-- A bilinear phase of large rank correlates with no product `u(a) v(b)`. -/
theorem mean_bilinear_phase {u v : G → ℂ} (hu : OneBounded u) (hv : OneBounded v) (K : BilinearForm p G) :
    ‖𝔼 a, 𝔼 b, v b * (u a * ω (K a b))‖ ^ 2 ≤ (p : ℝ) ^ (-rank K) := by
  refine (van_der_corput hv (fun b a => u a * ω (K a b)) 1).trans <| le_trans (expect_le_expect fun h _ => ?_)
    (mean_linear_phases (P := fun h b => K h b) fun h a x => by simp [fwdDiff])
  simp only [Δ_mul, Δ_phase, fwdDiff, map_add, LinearMap.add_apply, add_sub_cancel_left, ← mul_expect, ← expect_mul,
    pow_one, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((hu.deriv h).norm_mean_le)

/-- **Lemma 9.2.** A form that correlates with `u(a) v(b) w(a + b)` is symmetric up to small rank. -/
theorem rank_skew_le {u v w : G → ℂ} (hu : OneBounded u) (hv : OneBounded v) (hw : OneBounded w) (B : BilinearForm p G) :
    ‖𝔼 a, 𝔼 b, u a * (v b * w (a + b) * ω (-B a b))‖ ^ 4 ≤ (p : ℝ) ^ (-rank (B - B.flip)) := by
  let g (z b : G) := conj (v b) * w (z - b) * ω (B (z - b) b)
  -- After Cauchy–Schwarz in `a`, substitute `a = z - b - b'`.
  have substitute (b b' : G) : 𝔼 a, v b' * w (a + b') * ω (-B a b') * conj (v b * w (a + b) * ω (-B a b)) =
      𝔼 z, conj (g z b') * (g z b * ω ((B - B.flip) b b')) := by
    refine Eq.trans (expect_congr rfl fun a _ => ?_) (mean_add_right (b + b') _)
    have phases : ω (-B a b') * conj (ω (-B a b)) =
        ω (B (a + b') b) * ω ((B - B.flip) b b') * conj (ω (B (a + b) b')) := by
      simp only [← AddChar.map_add_eq_mul, ← AddChar.map_sub_eq_mul_conj, LinearMap.map_add, LinearMap.add_apply,
        LinearMap.sub_apply, LinearMap.flip_apply]
      exact congrArg _ (by ring)
    simp only [g, show a + (b + b') - b = a + b' by abel, show a + (b + b') - b' = a + b by abel,
      map_mul, Complex.conj_conj]
    linear_combination v b' * w (a + b') * conj (v b) * conj (w (a + b)) * phases
  have squared := cauchy_schwarz hu fun a b => v b * w (a + b) * ω (-B a b)
  rw [expect_congr rfl fun b _ => (expect_congr rfl fun b' _ => substitute b b').trans (expect_comm _ _ _)] at squared
  have bounded (z) : OneBounded (g z) := (hv.conj.mul (hw.comp _)).mul (oneBounded_phase _)
  refine (pow_mul _ 2 2).trans_le ((pow_le_pow_left₀ (sq_nonneg _) squared 2).trans ?_)
  rw [expect_comm]
  exact (norm_mean_pow_le _ 2).trans (expect_le univ_nonempty fun z _ => mean_bilinear_phase (bounded z) (bounded z).conj _)

theorem twisted₂_le_skew (hf : OneBounded f) (B : BilinearForm p G) :
    twisted₂ f B ^ 4 ≤ (p : ℝ) ^ (-rank (B - B.flip)) := by
  rw [← Complex.norm_of_nonneg (twisted₂_nonneg f B), twisted₂_eq]
  refine (norm_mean_pow_le _ 4).trans <| expect_le univ_nonempty fun x _ => le_of_eq_of_le ?_
    (rank_skew_le (.conj fun b => hf.deriv b x) (hf.comp (x + ·)).conj (hf.comp (x + ·)) B)
  congr! 4 with b _ c
  simp only [Δ, show x + (b + c) = x + c + b by abel]
  ring

theorem codim_ker_le_one (ℓ : LinearForm p G) : codim (LinearMap.ker ℓ) ≤ 1 := by
  rw [codim_ker, rank, dim]
  exact_mod_cast (Submodule.finrank_le _).trans_eq (Module.finrank_self _)

/-! ## Bilinear forms -/

/-- A bilinear form that correlates with the second derivatives of `f` can be replaced by the second derivative of a
quadratic. -/
theorem Large.exists_quadratic (hf : OneBounded f) (hr : 1 ≤ r) {B : BilinearForm p G} (h : Large p r (twisted₂ f B)) :
    ∃ (B : BilinearForm p G) (Q : G → ZMod p), (∀ a b x, ∂ b (∂ a Q) x = B a b) ∧ Large p (152 * r) (twisted₂ f B) := by
  obtain ⟨B', π, mem, eq, h⟩ :=
    h.project₂ hf ((codim_ker (B - B.flip)).trans_le (large_rpow_iff.1 ((h.pow 4).trans (twisted₂_le_skew hf B))))
  have symm (a b) : B' a b = B' b a := by
    rw [eq, eq]
    exact sub_eq_zero.1 (LinearMap.congr_fun (LinearMap.mem_ker.1 (mem a)) (π b))
  by_cases two : (2 : ZMod p) = 0
  · let diagonal : LinearForm p G := linearOfAdd (fun a => B' a a) fun a b => by
      simp only [map_add, LinearMap.add_apply]
      linear_combination symm b a + B' a b * two
    obtain ⟨B'', π, mem, eq, h⟩ := h.project₂ hf (codim_ker_le_one diagonal)
    obtain ⟨Q, hQ⟩ := integrate_bilinear B'' (fun a b => by rw [eq, eq, symm]) fun _ a => (eq a a).trans (mem a)
    exact ⟨B'', Q, hQ, h.mono (by push_cast; linarith)⟩
  · obtain ⟨Q, hQ⟩ := integrate_bilinear B' symm fun h => (two h).elim
    exact ⟨B', Q, hQ, h.mono (by push_cast; linarith)⟩

/-! ## Trilinear forms -/

variable {T : TrilinearForm p G}

/-- The form is symmetric in its last two arguments on a large subspace, since the difference has small analytic rank. -/
theorem Large.nearly_symmetric (hf : OneBounded f) (h : Large p r (twisted₃ f T)) :
    ∃ V : Submodule (ZMod p) G, codim V ≤ 12 * r ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, T a b c = T a c b := by
  let K : TrilinearForm p G := linearOfAdd (fun a => T a - (T a).flip) fun a b => by ext; simp [add_sub_add_comm]
  obtain ⟨V, big, vanish⟩ := exists_vanishing_subspace K <| (h.pow 4).trans <|
    (mean_pow_le (fun _ => twisted₂_nonneg _ _) 4).trans <|
      expect_le_expect fun a _ => (twisted₂_le_skew (hf.deriv a) (T a)).trans (pr_apply_eq_zero (K a)).ge
  exact ⟨V, big.trans (by push_cast; linarith), fun a ha b hb c hc => sub_eq_zero.1 (vanish a ha b hb c hc)⟩

/-- **Proposition 9.3.** The form can be made symmetric. -/
theorem Large.exists_symmetric (hf : OneBounded f) (h : Large p r (twisted₃ f T)) :
    ∃ T' : TrilinearForm p G, IsSymmetric T' ∧ Large p (584 * r) (twisted₃ f T') := by
  obtain ⟨V, big, last⟩ := h.nearly_symmetric hf
  obtain ⟨V', big', outer⟩ := (h.trans (twisted₃_flip f T).ge).nearly_symmetric hf
  obtain ⟨T', π, mem, eq, h⟩ := h.project₃ hf ((codim_inf_le V V').trans (add_le_add big big'))
  replace last (a b c) : T' a b c = T' a c b := by rw [eq, eq, last _ (mem a).1 _ (mem b).1 _ (mem c).1]
  replace outer (a b c) : T' a b c = T' c b a := by rw [eq, eq]; exact outer _ (mem b).2 _ (mem a).2 _ (mem c).2
  exact ⟨T', ⟨fun a b c => by rw [last, outer, last], last⟩, h.mono (by linarith)⟩

/-- In odd characteristic, a symmetric form can be replaced by the third derivative of a cubic (Section 9.3). -/
theorem Large.exists_cubic (hf : OneBounded f) (hr : 1 ≤ r) (odd : (2 : ZMod p) ≠ 0) (symm : IsSymmetric T)
    (h : Large p r (twisted₃ f T)) : ∃ (T' : TrilinearForm p G) (P : G → ZMod p),
      (∀ a b c x, ∂ c (∂ b (∂ a P)) x = T' a b c) ∧ Large p (32 * r) (twisted₃ f T') := by
  by_cases three : (3 : ZMod p) = 0
  · let diagonal : LinearForm p G := linearOfAdd (fun a => T a a a) fun a b => by
      simp only [map_add, LinearMap.add_apply, symm.first b a, symm.last _ b a]
      linear_combination (T a a b + T a b b) * three
    obtain ⟨T', π, mem, eq, h⟩ := h.project₃ hf (codim_ker_le_one diagonal)
    obtain ⟨P, hP⟩ := integrate_trilinear (symm.comp eq) (fun h => (odd h).elim) fun _ a => (eq a a a).trans (mem a)
    exact ⟨T', P, hP, h.mono (by linarith)⟩
  · obtain ⟨P, hP⟩ := integrate_trilinear symm (fun h => (odd h).elim) fun h => (three h).elim
    exact ⟨T, P, hP, h.mono (by linarith)⟩

/-- **Lemma 9.4.** In characteristic two, a symmetric form can be made to satisfy `T a a b = T a b b`. -/
theorem Large.exists_balanced (hf : OneBounded f) (two : (2 : ZMod p) = 0) (symm : IsSymmetric T)
    (h : Large p r (twisted₃ f T)) :
    ∃ T' : TrilinearForm p G, IsSymmetric T' ∧ (∀ a b, T' a a b = T' a b b) ∧ Large p (104 * r) (twisted₃ f T') := by
  -- Substitute `(a, b, a + z)` for the three directions, and fix `x` and `z`.
  obtain ⟨x, atPoint⟩ := h.exists_point (twisted₃_eq f T)
  rw [expect_congr rfl fun a _ => (expect_congr rfl fun b _ => (mean_add_left a _).symm).trans (expect_comm _ _ _),
    expect_comm] at atPoint
  obtain ⟨z, atPoint⟩ := (atPoint.trans (RCLike.norm_expect_le (K := ℂ))).exists
  let B := symm.diagonal two + T z
  have value (a b) : B a b = T a a b + T z a b := rfl
  have bounded := (hf.comp (x + ·)).mul (hf.comp (x + z + ·))
  have skew : Large p (4 * r) ((p : ℝ) ^ (-rank (B - B.flip))) := by
    refine (atPoint.pow 4).trans <| le_of_eq_of_le ?_
      (rank_skew_le ((bounded.conj.comp fun _ => 0).mul bounded) bounded bounded.conj B)
    congr! 4 with a _ b
    have twice : a + a = 0 := by rw [← two_smul (ZMod p), two, zero_smul]
    have cancel (y : G) : y + a + a = y := by rw [add_assoc, twice, add_zero]
    rw [value, map_add, symm.last a b a, symm.last a b z, symm.first a z]
    simp only [Δ, map_mul, Complex.conj_conj, add_zero, add_comm a z, ← add_assoc, add_right_comm _ b a, cancel]
    ring
  obtain ⟨T', π, mem, eq, h⟩ := h.project₃ hf ((codim_ker _).trans_le (large_rpow_iff.1 skew))
  refine ⟨T', symm.comp eq, fun a b => ?_, h.mono (by linarith)⟩
  have vanish : B (π a) (π b) - B (π b) (π a) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 (mem a)) (π b)
  simp only [value, symm.last _ (π b) (π a), symm.first (π b) (π a)] at vanish
  rw [eq, eq]
  linear_combination vanish

end GowersFour
