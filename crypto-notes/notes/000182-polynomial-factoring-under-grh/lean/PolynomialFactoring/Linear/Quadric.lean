import PolynomialFactoring.Linear.Forms

/-!
# The common zeros of the invariant quadratic equations (Section 14.3)

No gain is expected from linear and quadratic equations, so densities are measured inside the set `L` on which all
invariant quadratic phases are one. It is called the *quadric* here. Its indicator is the average of those phases, and
it is dense.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open BigOperators Classical ComplexConjugate Finset

variable {Ω V B C : Type} [Fintype Ω] [Fintype V] [AddCommGroup V] [Coding Ω V] [Coding Ω B] [Coding Ω C]
  (ℓ : ℕ) [Fact ℓ.Prime] (M : Coloring Ω)

local notation "K" => slack Ω
local notation "N" => (Fintype.card V : ℝ)

/-- `χ` is a quadratic phase, and it is invariant on the core. These form the paper's `𝓠`. -/
def IsInvariantPhase (b : B) (χ : V → ℂ) : Prop :=
  (∃ β : V →+ V →+ ZMod ℓ, IsPhase χ β) ∧ ∃ f : V → ℂ, M.Invariant b f ∧ ∀ x ∈ M.core V b, χ x = f x

/-- The vectors at which all invariant phases have the same values as at `z`. -/
def level (b : B) (z : V) : Finset V := {x | ∀ χ : V → ℂ, M.IsInvariantPhase ℓ b χ → χ x = χ z}

variable (V) in
/-- The paper's `L`. -/
def quadric (b : B) : Finset V := M.level ℓ b 0

/-- The indicator of a set. -/
def _root_.PolynomialFactoring.ind (S : Finset V) (x : V) : ℂ := if x ∈ S then 1 else 0

theorem _root_.PolynomialFactoring.mean_ind (S : Finset V) : 𝔼 x, ind S x = (#S / N : ℝ) := by
  simp [Fintype.expect_eq_sum_div_card, ind]

variable {ℓ M} [M.Hides V] [M.Short 230 B] [M.Short 230 C] {b : B} {c : C} {β : V →+ V →+ ZMod ℓ} {χ χ' : V → ℂ}
  {x z t : V}

theorem mem_level : x ∈ M.level ℓ b z ↔ ∀ χ : V → ℂ, M.IsInvariantPhase ℓ b χ → χ x = χ z := by simp [level]

theorem mem_quadric : x ∈ M.quadric V ℓ b ↔ ∀ χ : V → ℂ, M.IsInvariantPhase ℓ b χ → χ x = 1 :=
  mem_level.trans (forall₂_congr fun _ ⟨⟨_, h⟩, _⟩ => by rw [h.zero])

namespace IsInvariantPhase

theorem of_functional {ω : V →+ ZMod ℓ} (h : ∀ x ∈ M.core V b, ψ (ω x) = 1) : M.IsInvariantPhase ℓ b fun x => ψ (ω x) :=
  ⟨⟨_, .functional ω⟩, _, .const _ _ _ 1, h⟩

theorem mul (h : M.IsInvariantPhase ℓ b χ) (h' : M.IsInvariantPhase ℓ b χ') :
    M.IsInvariantPhase ℓ b fun x => χ x * χ' x := by
  obtain ⟨⟨_, phase⟩, f, hf, e⟩ := h
  obtain ⟨⟨_, phase'⟩, f', hf', e'⟩ := h'
  exact ⟨⟨_, phase.mul phase'⟩, fun x => f x * f' x, by invariant, fun x hx => congrArg₂ _ (e x hx) (e' x hx)⟩

theorem eq_of_same (h : M.IsInvariantPhase ℓ b χ) (hx : x ∈ M.core V b) (same : M.Same (x, b) (z, b)) : χ x = χ z := by
  obtain ⟨-, f, hf, e⟩ := h
  rw [e x hx, e z ((invariant_core b same).mp hx), hf same]

/-- The polar form of an invariant phase is invariant. -/
theorem isForm (h : M.IsInvariantPhase ℓ b χ) (phase : IsPhase χ β) : M.IsForm b β := by
  obtain ⟨-, f, hf, e⟩ := h
  refine ⟨fun t x => Function.invFun (ψ : AddChar (ZMod ℓ) ℂ) (f (x + t) / (f x * f t)), by invariant,
    fun t ht x hx => ?_⟩
  beta_reduce
  rw [← e _ (add_mem hx ht), ← e x hx, ← e t ht, phase.add,
    mul_div_cancel_left₀ _ (mul_ne_zero (phase.ne_zero x) (phase.ne_zero t))]
  exact (Function.leftInverse_invFun ZMod.injective_stdAddChar _).symm

/-- An invariant phase is one on the core, or has a very small mean. -/
theorem trivial_or_small (h : M.IsInvariantPhase ℓ b χ) : (∀ x ∈ M.core V b, χ x = 1) ∨ ‖𝔼 x, χ x‖ ≤ (K ^ 3)⁻¹ := by
  obtain ⟨β, phase⟩ := h.1
  have K0 := M.slack_pos
  refine (le_total (β.ker.index : ℝ) (K ^ 12)).imp (fun index => ?_) fun index => ?_
  · have zero := (h.isForm phase).vanishes ((mul_le_mul_of_nonneg_left index (sq_nonneg K)).trans_lt
      (pow_add K 2 12 ▸ M.slack_pow_lt_card V (2 + 12)))
    have sub (x) (hx : x ∈ M.core V b) (y) (hy : y ∈ M.core V b) (e : χ x = χ y) : x - y ∈ M.core V b ∧ χ (x - y) = 1 :=
      ⟨sub_mem hx hy, mul_right_cancel₀ (phase.ne_zero y) (by
        simpa only [sub_add_cancel, zero y hy _ (sub_mem hx hy), AddChar.map_zero_eq_one, mul_one, one_mul, e] using
          (phase.add (x - y) y).symm)⟩
    have kernel : M.Invariant b fun x => x ∈ M.core V b ∧ χ x = 1 :=
      .of_imp fun x y same k => ⟨(invariant_core b same).mp k.1, h.eq_of_same k.1 same ▸ k.2⟩
    exact fun x hx => (kernel.core_le_of_differences (fun x y k k' => sub x k.1 y k'.1 (k.2.trans k'.2.symm))
      (fun x hx y hy same => sub x hx y hy (h.eq_of_same hx same)) x hx).2
  · have bias : U2 χ * β.ker.index = 1 := by
      simpa only [U2, phase.derivative, ← mul_expect, norm_mul, phase.norm, one_mul] using mean_form β
    refine le_of_pow_le_pow_left₀ (by omega) (by positivity) ((norm_mean_le_U2 χ).trans ?_)
    rw [eq_inv_of_mul_eq_one_left bias, inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) index

end IsInvariantPhase

/-- Fixing more shrinks the quadric. -/
theorem Determines.quadric_subset (finer : M.Determines c b) : M.quadric V ℓ c ⊆ M.quadric V ℓ b :=
  fun _ h => mem_quadric.2 fun χ ⟨phase, f, hf, e⟩ =>
    mem_quadric.1 h χ ⟨phase, f, hf.mono finer, fun x hx => e x (finer.core_le hx)⟩

variable [Module (ZMod ℓ) V]

/-- The characters that are trivial on the core are among the invariant phases. -/
theorem mem_core_of_mem_level (h : x ∈ M.level ℓ b z) (hz : z ∈ M.core V b) : x ∈ M.core V b := by
  obtain ⟨π, on, range⟩ := exists_projection ℓ (M.core V b)
  by_contra outside
  obtain ⟨ξ, ne⟩ := (AddChar.exists_apply_ne_zero (a := x - π x)).2 fun e => outside (sub_eq_zero.1 e ▸ range x)
  obtain ⟨ω, hω⟩ := exists_functional ℓ (ξ.compAddMonoidHom (AddMonoidHom.id V - π))
  have trivial (y) (hy : y ∈ M.core V b) : ψ (ω y) = 1 := by simp [← hω, on y hy]
  exact ne ((hω x).trans ((mem_level.1 h _ (.of_functional trivial)).trans (trivial z hz)))

theorem mem_core_of_mem_quadric (h : x ∈ M.quadric V ℓ b) : x ∈ M.core V b := mem_core_of_mem_level h (zero_mem _)

theorem invariant_level (hz : z ∈ M.core V b) : M.Invariant b (· ∈ M.level ℓ b z) :=
  .of_imp fun _ _ same h => mem_level.2 fun χ hχ =>
    (hχ.eq_of_same (mem_core_of_mem_level h hz) same).symm.trans (mem_level.1 h χ hχ)

@[invariant] theorem invariant_quadric (b : B) : M.Invariant b (· ∈ M.quadric V ℓ b) := invariant_level (zero_mem _)

/-- Once `t` is fixed, adding it does not lead out of the quadric. -/
theorem add_mem_quadric (finer : M.Determines c (t, b)) (ht : t ∈ M.quadric V ℓ b) (hx : x ∈ M.quadric V ℓ c) :
    x + t ∈ M.quadric V ℓ b := mem_quadric.2 fun χ h => by
  obtain ⟨β, phase⟩ := h.1
  obtain ⟨f, hf, e⟩ := h.isForm phase
  have : β t x = 0 := Invariant.eq_zero_on_core (M := M) (b := c) (f := fun x => f t x) (by invariant) (β t)
    (fun y hy => e t (mem_core_of_mem_quadric ht) y (finer.snd.core_le hy)) x (mem_core_of_mem_quadric hx)
  simp [phase.add, this, mem_quadric.1 ht χ h, mem_quadric.1 (finer.snd.quadric_subset hx) χ h]

/-- Conjugation takes quadrics to quadrics. -/
theorem invariant_mem_quadric : M.Invariant () fun p : B × V => p.2 ∈ M.quadric V ℓ p.1 := by
  refine .of_imp ?_
  rintro ⟨b, x⟩ ⟨b', x'⟩ same (h : x ∈ M.quadric V ℓ b)
  refine (mem_quadric (b := b') (x := x')).2 fun χ hχ => ?_
  obtain ⟨β, phase⟩ := hχ.1
  obtain ⟨g, hg, eg⟩ := hχ.isForm phase
  obtain ⟨f, hf, ef⟩ := hχ.2
  obtain ⟨F, hF, rfl⟩ := hf.exists_family
  obtain ⟨G, hG, self⟩ := hg.exists_family
  have cores := invariant_mem_core (M := M) (V := V) (B := B)
  have family : M.Invariant () fun b : B => ∀ x ∈ M.core V b, ∀ y ∈ M.core V b, ∀ t ∈ M.core V b,
      G b (x + y, t) = G b (x, t) + G b (y, t) ∧ G b (t, x + y) = G b (t, x) + G b (t, y) ∧
      ‖F b x‖ = 1 ∧ F b (x + t) = F b x * F b t * ψ (G b (t, x)) := by invariant
  have rules := (family.eq_of_same (show M.Same b b' by rearrange same)).mpr fun x hx y hy t ht => by
    simp only [self, ← eg _ (add_mem hx hy) t ht, ← eg t ht _ (add_mem hx hy), ← eg x hx t ht, ← eg y hy t ht,
      ← eg t ht x hx, ← eg t ht y hy, ← ef x hx, ← ef t ht, ← ef _ (add_mem hx ht)]
    exact ⟨by simp, by simp, phase.norm x, phase.add x t⟩
  obtain ⟨π, on, range⟩ := exists_projection ℓ (M.core V b)
  have rules (x y t : V) := rules _ (range x) _ (range y) _ (range t)
  simp only [← map_add] at rules
  let polar : V →+ V →+ ZMod ℓ := .mk' (fun t => .mk' (fun x => G b (π t, π x)) fun x y => (rules x y t).2.1)
    fun x y => AddMonoidHom.ext fun t => (rules x y t).1
  have one := mem_quadric.1 h (fun x => F b (π x))
    ⟨⟨polar, fun x => (rules x x x).2.2.1, fun x t => (rules x x t).2.2.2⟩, fun x => F b x, by invariant,
      fun x hx => congrArg _ (on x hx)⟩
  have hx := mem_core_of_mem_quadric h
  rw [on x hx] at one
  exact (ef x' ((cores same).mp hx)).trans ((hF same).symm.trans one)

/-! ## The indicator is an average of phases -/

variable (M V ℓ) in
/-- The invariant phases form a finite group, so they obey the orthogonality relation of characters. -/
theorem exists_average (b : B) : ∃ Q : Finset (V → ℂ), Q.Nonempty ∧ (∀ χ ∈ Q, M.IsInvariantPhase ℓ b χ) ∧
    ∀ z x, ∑ χ ∈ Q, conj (χ z) * χ x = #Q * ind (M.level ℓ b z) x := by
  obtain ⟨Q, mem⟩ : ∃ Q : Finset (V → ℂ), ∀ χ, χ ∈ Q ↔ M.IsInvariantPhase ℓ b χ :=
    ⟨((finite_phases ℓ V).subset (t := {χ | M.IsInvariantPhase ℓ b χ}) fun _ h => h.1).toFinset, by simp⟩
  refine ⟨Q, ⟨_, (mem _).2 (.of_functional (ω := 0) (by simp))⟩, fun χ => (mem χ).1, fun z x => ?_⟩
  unfold ind
  split_ifs with h
  · rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun χ hχ => ?_
    obtain ⟨_, phase⟩ := ((mem χ).1 hχ).1
    rw [mem_level.1 h χ ((mem χ).1 hχ), mul_comm, phase.mul_conj]
  obtain ⟨θ, hθ, ne⟩ : ∃ θ : V → ℂ, M.IsInvariantPhase ℓ b θ ∧ θ x ≠ θ z := by simpa [mem_level] using h
  obtain ⟨_, phase⟩ := hθ.1
  -- Multiplying by `θ` permutes the phases, and multiplies the sum by a number other than one.
  have injective : Function.Injective fun (χ : V → ℂ) y => θ y * χ y := fun _ _ e =>
    funext fun y => mul_left_cancel₀ (phase.ne_zero y) (congrFun e y)
  have permutes : Q.image (fun χ y => θ y * χ y) = Q := eq_of_subset_of_card_le
    (image_subset_iff.2 fun χ hχ => (mem _).2 (hθ.mul ((mem χ).1 hχ))) (card_image_of_injective _ injective).ge
  have : ∑ χ ∈ Q, conj (χ z) * χ x = conj (θ z) * θ x * ∑ χ ∈ Q, conj (χ z) * χ x := by
    conv_lhs => rw [← permutes, sum_image injective.injOn]
    rw [mul_sum]
    exact sum_congr rfl fun χ _ => by rw [map_mul]; ring
  refine mul_left_cancel₀ (sub_ne_zero.2 ne) ?_
  linear_combination -θ z * this - θ x * (∑ χ ∈ Q, conj (χ z) * χ x) * phase.mul_conj z

/-- What correlates with no invariant phase has a small sum over the quadric. -/
theorem norm_mean_quadric_le {g : V → ℂ} {ε : ℝ} (small : ∀ χ, M.IsInvariantPhase ℓ b χ → ‖𝔼 x, χ x * g x‖ ≤ ε) :
    ‖𝔼 x, ind (M.quadric V ℓ b) x * g x‖ ≤ ε := by
  obtain ⟨Q, nonempty, phases, average⟩ := M.exists_average V ℓ b
  refine norm_mean_le_of_average nonempty (average 0) fun χ h => ?_
  obtain ⟨_, phase⟩ := (phases χ h).1
  simpa [phase.zero] using small χ (phases χ h)

variable (M V ℓ) in
/-- The quadric is dense, since it has nearly the size of the level set of a generic vector. -/
theorem dense_quadric (b : B) : N ≤ K ^ 3 * #(M.quadric V ℓ b) := by
  obtain ⟨z, hz, generic⟩ := M.exists_generic_core V b
  obtain ⟨Q, nonempty, phases, average⟩ := M.exists_average V ℓ b
  have K0 := M.slack_pos
  have N0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have close : ‖𝔼 x, (ind (M.level ℓ b z) x - ind (M.level ℓ b 0) x) * 1‖ ≤ 2 * (K ^ 3)⁻¹ := by
    refine norm_mean_le_of_average (w := fun χ x => (conj (χ z) - conj (χ 0)) * χ x) nonempty
      (fun x => by simp only [sub_mul, sum_sub_distrib, average, mul_sub]) fun χ h => ?_
    obtain ⟨_, phase⟩ := (phases χ h).1
    simp only [mul_one, ← mul_expect, norm_mul]
    rcases (phases χ h).trivial_or_small with one | small
    · rw [one z hz, phase.zero, sub_self, norm_zero, zero_mul]
      positivity
    · refine mul_le_mul ((norm_sub_le _ _).trans_eq ?_) small (norm_nonneg _) zero_le_two
      rw [phase.conjugate.norm, phase.conjugate.norm, one_add_one_eq_two]
  simp only [mul_one, expect_sub_distrib, mean_ind, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at close
  have close := (le_abs_self _).trans close
  rw [← sub_div, ← div_eq_mul_inv, div_le_div_iff₀ N0 (by positivity)] at close
  have dense := mul_le_mul_of_nonneg_left
    ((invariant_level (ℓ := ℓ) hz).dense (mem_level.2 fun _ _ => rfl) generic) K0.le
  have := mul_le_mul_of_nonneg_right M.le_slack N0.le
  unfold quadric
  nlinarith

end PolynomialFactoring.Coloring
