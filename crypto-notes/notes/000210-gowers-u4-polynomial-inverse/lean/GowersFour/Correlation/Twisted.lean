import GowersFour.Correlation.Norms
/-!
# Correlation of derivatives with a multilinear form (Section 8.2)

For a `k`-linear form `T`, the number `twistedₖ f T` is the paper's `‖f‖_T ^ 2 ^ k`, the correlation of the `k`th
derivatives of `f` with the phase of `T`. We need `k ≤ 3`, and define it by recursion, which makes it visibly
nonnegative.

The paper shows that a change of small slice rank costs little by the triangle inequality for the box norm. We pass to
cosets of a subspace on which the two forms agree, and apply Cauchy–Schwarz. This loses another power, which does no
harm.
-/

noncomputable section

open BigOperators Finset Law ComplexConjugate

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G Ω : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G] {f : G → ℂ}

def twisted₁ (f : G → ℂ) (ℓ : LinearForm p G) : ℝ := (correlation f fun x => ω (ℓ x)) ^ 2

def twisted₂ (f : G → ℂ) (B : BilinearForm p G) : ℝ := 𝔼 b, twisted₁ (Δ b f) (B b)

def twisted₃ (f : G → ℂ) (T : TrilinearForm p G) : ℝ := 𝔼 a, twisted₂ (Δ a f) (T a)

theorem twisted₁_nonneg (f : G → ℂ) (ℓ : LinearForm p G) : 0 ≤ twisted₁ f ℓ := sq_nonneg _

theorem twisted₂_nonneg (f : G → ℂ) (B : BilinearForm p G) : 0 ≤ twisted₂ f B := expect_nonneg fun _ _ => twisted₁_nonneg _ _

/-! ## Formula (8.3) -/

omit [Module (ZMod p) G] [Fintype G] in
theorem Δ_twist (F : G → ℂ) (ℓ : G → ZMod p) (add : ∀ a b, ℓ (a + b) = ℓ a + ℓ b) (h a : G) :
    Δ h (fun a => F a * ω (-ℓ a)) a = Δ h F a * ω (-ℓ h) := by
  simp only [Δ_mul, Δ_phase, fwdDiff, add, neg_add, add_sub_cancel_left]

theorem twisted₁_eq (f : G → ℂ) (ℓ : LinearForm p G) : twisted₁ f ℓ = 𝔼 x, 𝔼 c, Δ c f x * ω (-ℓ c) := by
  rw [twisted₁, correlation, ← meanDerivative_one, expect_comm]
  simp only [meanDerivative, ← AddChar.map_neg_eq_conj, Δ_twist f ℓ ℓ.map_add]

theorem twisted₂_eq (f : G → ℂ) (B : BilinearForm p G) :
    twisted₂ f B = 𝔼 x, 𝔼 b, 𝔼 c, Δ c (Δ b f) x * ω (-B b c) := by
  rw [twisted₂, Complex.ofReal_expect, expect_comm]
  simp only [twisted₁_eq]

theorem twisted₃_eq (f : G → ℂ) (T : TrilinearForm p G) :
    twisted₃ f T = 𝔼 x, 𝔼 a, 𝔼 b, 𝔼 c, Δ c (Δ b (Δ a f)) x * ω (-T a b c) := by
  rw [twisted₃, Complex.ofReal_expect, expect_comm]
  simp only [twisted₂_eq]

/-- Derivatives commute. -/
theorem twisted₃_flip (f : G → ℂ) (T : TrilinearForm p G) : twisted₃ f T.flip = twisted₃ f T :=
  (expect_comm _ _ _).trans (expect_congr rfl fun a _ => expect_congr rfl fun b _ => by rw [Δ_comm, LinearMap.flip_apply])

/-! ## Lemma 8.2(a): if the form is the derivative of a phase, divide by that phase -/

theorem twisted₂_eq_gowersNorm {g : G → ℂ} {B : BilinearForm p G} (h : ∀ b c x, Δ c (Δ b g) x = ω (B b c)) (f : G → ℂ) :
    twisted₂ f B = (gowersNorm 2 fun x => f x * conj (g x)) ^ 4 := by
  refine Complex.ofReal_injective (Eq.trans ?_ (meanDerivative_eq 1 _))
  simp only [twisted₂_eq, meanDerivative, Δ_mul_conj, h, AddChar.map_neg_eq_conj]
  exact (expect_comm _ _ _).trans (expect_congr rfl fun _ _ => expect_comm _ _ _)

theorem twisted₃_eq_gowersNorm {g : G → ℂ} {T : TrilinearForm p G} (h : ∀ a b c x, Δ c (Δ b (Δ a g)) x = ω (T a b c))
    (f : G → ℂ) : twisted₃ f T = (gowersNorm 3 fun x => f x * conj (g x)) ^ 8 := by
  refine Eq.trans (expect_congr rfl fun a _ => ?_) (gowersNorm_succ 1 _).symm
  rw [Δ_mul_conj]
  exact twisted₂_eq_gowersNorm (h a) _

/-! ## Inequality (8.2): bounded factors that miss one of the variables can be removed -/

theorem box_inequality₁ (f : G → ℂ) (ℓ : LinearForm p G) (x : G) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖𝔼 c, u * f (x + c) * ω (-ℓ c)‖ ^ 2 ≤ twisted₁ f ℓ := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have shift (c : G) : u * f (x + c) * ω (-ℓ c) = u * ω (ℓ x) * (f (x + c) * conj (ω (ℓ (x + c)))) := by
    rw [show -ℓ c = ℓ x - ℓ (x + c) by simp, AddChar.map_sub_eq_mul_conj]
    ring
  rw [funext shift, ← mul_expect, mean_add_left x fun y => f y * conj (ω (ℓ y)), norm_mul, norm_mul,
    AddChar.norm_apply, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) hu

theorem box_inequality₂ (f : G → ℂ) (B : BilinearForm p G) (x : G) {u v : G → ℂ} (hu : OneBounded u) (hv : OneBounded v) :
    ‖𝔼 b, 𝔼 c, v c * (u b * f (x + b + c) * ω (-B b c))‖ ^ 4 ≤ twisted₂ f B := by
  refine (van_der_corput hv (fun c b => u b * f (x + b + c) * ω (-B b c)) 2).trans <| expect_le_expect fun h _ =>
    (norm_mean_pow_le _ 2).trans <| expect_le univ_nonempty fun b _ =>
      le_of_eq_of_le ?_ (box_inequality₁ (Δ h f) (B h) (x + b) (hu.deriv h b))
  congr! 3 with c
  rw [Δ_twist _ (B · c) (by simp), Δ_mul]
  simp only [Δ, ← add_assoc, add_right_comm _ h c]

theorem box_inequality₃ (f : G → ℂ) (T : TrilinearForm p G) (x : G) {u v w : G → G → ℂ} (hu : ∀ a, OneBounded (u a))
    (hv : ∀ a, OneBounded (v a)) (hw : ∀ b, OneBounded (w b)) :
    ‖𝔼 a, 𝔼 b, 𝔼 c, w b c * (v a c * u a b * f (x + a + b + c) * ω (-T a b c))‖ ^ 8 ≤ twisted₃ f T := by
  have squared := van_der_corput (u := fun y : G × G => w y.1 y.2) (fun y => hw y.1 y.2)
    (fun y a => v a y.2 * u a y.1 * f (x + a + y.1 + y.2) * ω (-T a y.1 y.2)) 4
  simp only [mean_prod] at squared
  refine squared.trans <| expect_le_expect fun h _ =>
    (norm_mean_pow_le _ 4).trans <| expect_le univ_nonempty fun a _ => le_of_eq_of_le ?_
      (box_inequality₂ (Δ h f) (T h) (x + a) ((hu (a + h)).mul (hu a).conj) ((hv (a + h)).mul (hv a).conj))
  congr! 4 with b _ c
  rw [Δ_twist _ (T · b c) (by simp)]
  simp only [Δ, map_mul, ← add_assoc, add_right_comm _ h b, add_right_comm _ h c]
  ring

/-- The same with the second derivative of `f` in place of `f`, whose other three factors each miss a variable. -/
theorem remove_factors₂ (hf : OneBounded f) (B : BilinearForm p G) (x : G) {u v : G → ℂ} (hu : OneBounded u)
    (hv : OneBounded v) : ‖𝔼 b, 𝔼 c, u b * v c * (Δ c (Δ b f) x * ω (-B b c))‖ ^ 4 ≤ twisted₂ f B := by
  refine le_of_eq_of_le ?_
    (box_inequality₂ f B x (hu.mul (.conj fun b => hf.deriv b x)) (hv.mul (hf.comp (x + ·)).conj))
  congr! 4 with b _ c
  simp only [Δ, add_right_comm x c b]
  ring

theorem remove_factors₃ (hf : OneBounded f) (T : TrilinearForm p G) (x : G) {u v w : G → G → ℂ}
    (hu : ∀ a, OneBounded (u a)) (hv : ∀ a, OneBounded (v a)) (hw : ∀ b, OneBounded (w b)) :
    ‖𝔼 a, 𝔼 b, 𝔼 c, u a b * v a c * w b c * (Δ c (Δ b (Δ a f)) x * ω (-T a b c))‖ ^ 8 ≤ twisted₃ f T := by
  refine le_of_eq_of_le ?_
    (box_inequality₃ f T x (fun a => (hu a).mul (.conj fun b => (hf.deriv a).deriv b x))
      (fun a => (hv a).mul ((hf.deriv a).comp (x + ·)).conj) fun b => (hw b).mul (hf.comp (x + · + b)).conj)
  congr! 5 with a _ b _ c
  simp only [Δ, show x + a + b + c = x + c + b + a by abel]
  ring

/-! ## Lemma 8.2(c): the constant term of an affine map can be dropped -/

theorem twisted₂_of_affine (hf : OneBounded f) (B : BilinearForm p G) (ℓ : LinearForm p G) :
    (𝔼 b, twisted₁ (Δ b f) (B b + ℓ)) ^ 4 ≤ twisted₂ f B := by
  rw [← Complex.norm_of_nonneg (expect_nonneg fun _ _ => twisted₁_nonneg _ _), Complex.ofReal_expect,
    expect_congr rfl fun _ _ => twisted₁_eq _ _, expect_comm]
  refine (norm_mean_pow_le _ 4).trans <| expect_le univ_nonempty fun x _ => le_of_eq_of_le ?_
    (remove_factors₂ hf B x (fun _ => norm_one.le) (oneBounded_phase (-ℓ ·)))
  congr! 4 with b _ c
  simp only [LinearMap.add_apply, neg_add, AddChar.map_add_eq_mul]
  ring

theorem twisted₃_of_affine (hf : OneBounded f) (T : TrilinearForm p G) (B : BilinearForm p G) :
    (𝔼 a, twisted₂ (Δ a f) (T a + B)) ^ 8 ≤ twisted₃ f T := by
  rw [← Complex.norm_of_nonneg (expect_nonneg fun _ _ => twisted₂_nonneg _ _), Complex.ofReal_expect,
    expect_congr rfl fun _ _ => twisted₂_eq _ _, expect_comm]
  refine (norm_mean_pow_le _ 8).trans <| expect_le univ_nonempty fun x _ => le_of_eq_of_le ?_
    (remove_factors₃ hf T x (fun _ _ => norm_one.le) (fun _ _ => norm_one.le) fun b => oneBounded_phase (-B b ·))
  congr! 5 with a _ b _ c
  simp only [LinearMap.add_apply, neg_add, AddChar.map_add_eq_mul]
  ring

/-! ## Lemma 8.2(b): only the values of the form on a large subspace matter -/

open Classical in
/-- The indicator function of the coset `a₀ + V`. -/
def onCoset (V : Submodule (ZMod p) G) (a₀ a : G) : ℂ := if a - a₀ ∈ V then 1 else 0

omit [Fintype G] in
theorem oneBounded_onCoset (V : Submodule (ZMod p) G) (a₀ : G) : OneBounded (onCoset V a₀) := fun a => by
  unfold onCoset
  split_ifs <;> simp

variable {r s : ℝ} {V : Submodule (ZMod p) G}

/-- Some coset carries its share of a large mean. -/
theorem Large.exists_coset [Fintype Ω] {F : Ω → ℂ} (h : Large p r ‖𝔼 w, F w‖) (big : codim V ≤ s) (a : Ω → G) :
    ∃ a₀, Large p (s + r) ‖𝔼 w, onCoset V a₀ (a w) * F w‖ := by
  classical
  have density (a : G) : 𝔼 a₀, onCoset V a₀ a = Pr[x, x ∈ V] := by
    rw [pr_eq_expect, ← mean_sub_left (M := ℝ) a, Complex.ofReal_expect]
    exact expect_congr rfl fun a₀ _ => by unfold onCoset; split_ifs <;> rfl
  refine (((large_rpow_iff.2 big).mul h).trans (le_of_eq_of_le ?_ (RCLike.norm_expect_le (K := ℂ)))).exists
  rw [expect_comm]
  simp only [← expect_mul, density, ← mul_expect]
  rw [norm_mul, Complex.norm_of_nonneg (pr_nonneg _ _), pr_mem_subspace]

theorem Large.exists_point {x : ℝ} {F : G → ℂ} (h : Large p r x) (mean : x = 𝔼 y, F y) : ∃ y, Large p r ‖F y‖ :=
  (h.trans (by rw [← Complex.norm_of_nonneg h.pos.le, mean]; exact RCLike.norm_expect_le (K := ℂ))).exists

theorem Large.twisted₂_of_agree (hf : OneBounded f) {B B' : BilinearForm p G} (h : Large p r (twisted₂ f B))
    (big : codim V ≤ s) (agree : ∀ b ∈ V, ∀ c ∈ V, B' b c = B b c) : Large p (4 * (2 * s + r)) (twisted₂ f B') := by
  obtain ⟨x, h⟩ := h.exists_point (twisted₂_eq f B)
  rw [← mean_prod fun y : G × G => Δ y.2 (Δ y.1 f) x * ω (-B y.1 y.2)] at h
  obtain ⟨b₀, h⟩ := h.exists_coset big (·.1)
  obtain ⟨c₀, h⟩ := h.exists_coset big (·.2)
  rw [mean_prod] at h
  -- On a product of cosets, the difference of the forms is a sum of terms that each miss a variable.
  let K := B' - B
  refine ((h.pow 4).mono (by push_cast; linarith)).trans <| le_of_eq_of_le ?_
    (remove_factors₂ hf B' x ((oneBounded_onCoset V b₀).mul (oneBounded_phase fun b => K (b - b₀) c₀))
      ((oneBounded_onCoset V c₀).mul (oneBounded_phase (K b₀))))
  congr! 4 with b _ c
  simp only [onCoset]
  split_ifs with hc hb <;> try ring1
  have split : -B b c = K (b - b₀) c₀ + K b₀ c + -B' b c := by
    have := agree _ hb _ hc
    simp only [K, map_sub, LinearMap.sub_apply] at this ⊢
    linear_combination this
  simp only [split, AddChar.map_add_eq_mul]
  ring

theorem Large.twisted₃_of_agree (hf : OneBounded f) {T T' : TrilinearForm p G} (h : Large p r (twisted₃ f T))
    (big : codim V ≤ s) (agree : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, T' a b c = T a b c) :
    Large p (8 * (3 * s + r)) (twisted₃ f T') := by
  obtain ⟨x, h⟩ := h.exists_point (twisted₃_eq f T)
  replace h : Large p r ‖𝔼 y : G × G × G, Δ y.2.2 (Δ y.2.1 (Δ y.1 f)) x * ω (-T y.1 y.2.1 y.2.2)‖ := by
    simpa only [mean_prod] using h
  obtain ⟨a₀, h⟩ := h.exists_coset big (·.1)
  obtain ⟨b₀, h⟩ := h.exists_coset big (·.2.1)
  obtain ⟨c₀, h⟩ := h.exists_coset big (·.2.2)
  simp only [mean_prod] at h
  let K (a b c : G) := T' a b c - T a b c
  refine ((h.pow 8).mono (by push_cast; linarith)).trans <| le_of_eq_of_le ?_
    (remove_factors₃ hf T' x
      (fun a => ((oneBounded_onCoset V a₀).comp fun _ => a).mul (oneBounded_phase fun b => K (a - a₀) (b - b₀) c₀))
      (fun a => (oneBounded_onCoset V c₀).mul (oneBounded_phase (K (a - a₀) b₀)))
      fun b => ((oneBounded_onCoset V b₀).comp fun _ => b).mul (oneBounded_phase (K a₀ b)))
  congr! 5 with a _ b _ c
  simp only [onCoset]
  split_ifs with hc hb ha <;> try ring1
  have split : -T a b c = K (a - a₀) (b - b₀) c₀ + K (a - a₀) b₀ c + K a₀ b c + -T' a b c := by
    have := agree _ ha _ hb _ hc
    simp only [K, map_sub, LinearMap.sub_apply] at this ⊢
    linear_combination this
  simp only [split, AddChar.map_add_eq_mul]
  ring

/-- Inequality (9.1): a form can be replaced by its projection to a subspace. -/
theorem Large.project₂ (hf : OneBounded f) {B : BilinearForm p G} (h : Large p r (twisted₂ f B)) (big : codim V ≤ s) :
    ∃ (B' : BilinearForm p G) (π : G → G), (∀ a, π a ∈ V) ∧ (∀ b c, B' b c = B (π b) (π c)) ∧
      Large p (4 * (2 * s + r)) (twisted₂ f B') := by
  obtain ⟨π, mem, fix⟩ := exists_projection V
  exact ⟨B.compl₁₂ π π, π, mem, fun _ _ => rfl, h.twisted₂_of_agree hf big fun b hb c hc =>
    show B (π b) (π c) = _ by rw [fix b hb, fix c hc]⟩

theorem Large.project₃ (hf : OneBounded f) {T : TrilinearForm p G} (h : Large p r (twisted₃ f T)) (big : codim V ≤ s) :
    ∃ (T' : TrilinearForm p G) (π : G → G), (∀ a, π a ∈ V) ∧ (∀ a b c, T' a b c = T (π a) (π b) (π c)) ∧
      Large p (8 * (3 * s + r)) (twisted₃ f T') := by
  obtain ⟨π, mem, fix⟩ := exists_projection V
  exact ⟨linearOfAdd (fun a => (T (π a)).compl₁₂ π π) fun _ _ => by ext; simp, π, mem, fun _ _ _ => rfl,
    h.twisted₃_of_agree hf big fun a ha b hb c hc => show T (π a) (π b) (π c) = _ by rw [fix a ha, fix b hb, fix c hc]⟩

end GowersFour
