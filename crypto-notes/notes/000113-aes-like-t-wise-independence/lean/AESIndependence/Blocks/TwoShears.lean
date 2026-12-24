import AESIndependence.Blocks.Escape

/-!
# The angle between two transvection groups

This is the toy of Section 3. One group adds a function of `y` to `x`, and the other adds a random function `g` to `y`.
A character of the first group escapes only if `g` solves an equation. The equation is linear if the function of `y` is
affine, and it has degree three if that function is cubic.
-/

noncomputable section
namespace AESIndependence
open Equiv

variable {V X Y Z K C : Type} [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Field K]
  [AddCommGroup C] [Fintype C]

/-- Two groups of shears commute if neither reads the target of the other. -/
theorem commute_shears {x : Block V X} {y : Block V Y} {𝓕 : AddSubgroup (V → X)} {𝓖 : AddSubgroup (V → Y)}
    (h𝓕 : ∀ f ∈ 𝓕, Ignores y f) (h𝓖 : ∀ g ∈ 𝓖, Ignores x g) : ∀ g ∈ shears x 𝓕, ∀ h ∈ shears y 𝓖, Commute g h :=
  fun _ ⟨f, hf, _, e⟩ _ ⟨g, hg, _, e'⟩ => Equiv.ext fun v => by
    rw [Perm.mul_apply, Perm.mul_apply, e, e', e', e, h𝓕 f hf, h𝓖 g hg, add_right_comm]

/-- Adding `b` to the block `y` adds `A b` to the value of `f`. -/
def HasSlope (y : Block V Y) (f : V → X) (A : Y →+ X) : Prop := ∀ v b, f (v + y.incl b) = f v + A b

variable [Module (ZMod 2) V] [Fintype V]

/-- Lemma 8.3 for two groups of shears. -/
theorem spreads_shears_shears [Finite Y] (x : Block V X) (y : Block V Y) {𝓕 : AddSubgroup (V → X)}
    {𝓖 : AddSubgroup (V → Y)} (h𝓕 : ∀ f ∈ 𝓕, Ignores x f) (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g) {p : ℝ}
    (escape : ∀ (χ : Character (V → X)) (g : 𝓖), ∀ f ∈ 𝓕, (χ fun v => f (v + y.incl (g.1 v))) ≠ 0 →
      ((unif 𝓖).pr fun g => ∀ f ∈ 𝓕, (χ fun v => f (v + y.incl (g.1 v))) = 0) ≤ p) :
    Spreads (shears x 𝓕) (shears y 𝓖) p := by
  have value (g : 𝓖) := shearFamily_apply (h𝓖 g g.2).2
  refine spreads_shears x h𝓕 (unif 𝓖) (fun g => shearFamily y g) (mem_shears_iff_family fun g hg => (h𝓖 g hg).2)
    (fun g v a => by rw [value, value, (h𝓖 g g.2).1, add_right_comm]) ?_
  simp only [value]
  exact fun χ ⟨g, f, hf, h⟩ => escape χ g f hf h

/-! ## A linear equation -/

/-- **Lemma 8.7(a)**, in general. The maps `s c` play the part of multiplication by `c` on the block `y`. They keep `𝓖`,
and the slopes of `𝓕` can be divided by them. -/
theorem spreads_shears_of_slopes (x : Block V X) (y : Block V Y) {𝓕 : AddSubgroup (V → X)} {𝓖 : AddSubgroup (V → Y)}
    (h𝓕 : ∀ f ∈ 𝓕, Ignores x f) (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g)
    (s : C →+ Y →+ Y) (closed : ∀ c, ∀ g ∈ 𝓖, s c ∘ g ∈ 𝓖)
    (slopes : ∀ f ∈ 𝓕, ∃ A, HasSlope y f A ∧ ∀ c ≠ 0, ∃ f' ∈ 𝓕, ∃ A', HasSlope y f' A' ∧ ∀ b, A' (s c b) = A b) :
    Spreads (shears x 𝓕) (shears y 𝓖) (Fintype.card C : ℝ)⁻¹ := by
  have := Finite.of_injective _ y.incl_injective
  refine spreads_shears_shears x y h𝓕 h𝓖 fun χ g₀ f hf touched => ?_
  have split {f : V → X} {A : Y →+ X} (h : HasSlope y f A) (g : V → Y) :
      (χ fun v => f (v + y.incl (g v))) = χ f + χ fun v => A (g v) :=
    (congrArg χ (funext fun v => h v (g v))).trans (map_add χ f fun v => A (g v))
  obtain ⟨A, slope, divide⟩ := slopes f hf
  by_cases flat : ∀ g : 𝓖, (χ fun v => A (g.1 v)) = 0
  · -- The equation does not involve `g`, and so it has no solution.
    rw [Law.pr_eq_zero _ fun g all => touched (by simpa only [split slope, flat] using all f hf)]
    positivity
  obtain ⟨h, steep⟩ := not_forall.1 flat
  refine pr_le_of_lines (fun c => (⟨s c ∘ h.1, closed c h h.2⟩ : 𝓖)) fun g c c' first second => ?_
  by_contra ne
  obtain ⟨f', hf', A', slope', undo⟩ := divide (c - c') (sub_ne_zero.2 ne)
  have same := (first f' hf').trans (second f' hf').symm
  rw [split slope', split slope', add_right_inj, ← sub_eq_zero, ← map_sub] at same
  exact steep ((congrArg χ (funext fun v => by simp [← undo])).trans same)

theorem cosLE_shears_of_slopes (x : Block V X) (y : Block V Y) {𝓕 : AddSubgroup (V → X)} {𝓖 : AddSubgroup (V → Y)}
    (h𝓕 : ∀ f ∈ 𝓕, Ignores x f) (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g)
    (s : C →+ Y →+ Y) (closed : ∀ c, ∀ g ∈ 𝓖, s c ∘ g ∈ 𝓖)
    (slopes : ∀ f ∈ 𝓕, ∃ A, HasSlope y f A ∧ ∀ c ≠ 0, ∃ f' ∈ 𝓕, ∃ A', HasSlope y f' A' ∧ ∀ b, A' (s c b) = A b) :
    CosLE (shears x 𝓕 ⊔ shears y 𝓖) (shears x 𝓕) (shears y 𝓖) (√(Fintype.card C))⁻¹ :=
  Real.sqrt_inv _ ▸ (spreads_shears_of_slopes x y h𝓕 h𝓖 s closed slopes).cosLE

/-- **Lemma 8.7(a)**, over a field. -/
theorem cosLE_shears_field [Fintype K] [Module K X] [Module K Y] (x : Block V X) (y : Block V Y)
    (𝓕 : Submodule K (V → X)) (𝓖 : Submodule K (V → Y)) (h𝓕 : ∀ f ∈ 𝓕, Ignores x f)
    (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g) (slopes : ∀ f ∈ 𝓕, ∃ A : Y →ₗ[K] X, ∀ v b, f (v + y.incl b) = f v + A b) :
    CosLE (shears x 𝓕.toAddSubgroup ⊔ shears y 𝓖.toAddSubgroup) (shears x 𝓕.toAddSubgroup) (shears y 𝓖.toAddSubgroup)
      (√(Fintype.card K))⁻¹ := by
  refine cosLE_shears_of_slopes x y h𝓕 h𝓖 (smulAddHom K Y) (fun c _ hg => 𝓖.smul_mem c hg) fun f hf => ?_
  obtain ⟨A, slope⟩ := slopes f hf
  exact ⟨A.toAddMonoidHom, slope, fun c hc => ⟨c⁻¹ • f, 𝓕.smul_mem _ hf, (c⁻¹ • A).toAddMonoidHom,
    fun v b => by simp [slope], fun b => show c⁻¹ • A (c • b) = A b by rw [map_smul, inv_smul_smul₀ hc]⟩⟩

/-- A space of bits can be given a multiplication in which one can divide. -/
theorem exists_multiplication (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] :
    ∃ s : Y →+ Y →+ Y, ∀ c ≠ 0, ∃ c', ∀ b, s c' (s c b) = b := by
  rcases subsingleton_or_nontrivial Y with _ | _
  · exact ⟨0, fun c hc => absurd (Subsingleton.elim _ _) hc⟩
  obtain ⟨K, _, _, ⟨e⟩⟩ := Binary.exists_field Y
  refine ⟨.mk' (fun c => .mk' (fun b => e.symm (e c * e b)) (by simp [mul_add]))
    fun c c' => AddMonoidHom.ext (by simp [add_mul]), fun c hc => ⟨e.symm (e c)⁻¹, fun b => ?_⟩⟩
  simp [inv_mul_cancel_left₀ (show e c ≠ 0 from fun h => hc (e.injective (h.trans (map_zero e).symm)))]

/-- **Lemma 8.7(a)**, over the bits. -/
theorem cosLE_affineShears_shears [Fintype Y] {x : Block V X} {y : Block V Y} (hxy : x.Disjoint y)
    {𝓖 : AddSubgroup (V → Y)} (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g) (closed : ∀ A : Y →+ Y, ∀ g ∈ 𝓖, A ∘ g ∈ 𝓖) :
    CosLE (affineShears x y ⊔ shears y 𝓖) (affineShears x y) (shears y 𝓖) (√(Fintype.card Y))⁻¹ := by
  let _ := y.module
  obtain ⟨s, divide⟩ := exists_multiplication Y
  refine cosLE_shears_of_slopes x y hxy.ignores_affine h𝓖 s (fun c => closed (s c)) fun f ⟨A, d, e⟩ =>
    ⟨A, fun v b => by simp [e, add_right_comm], fun c hc => ?_⟩
  obtain ⟨c', undo⟩ := divide c hc
  exact ⟨_, ⟨A.comp (s c'), 0, fun _ => rfl⟩, A.comp (s c'), fun v b => by simp, fun b => congrArg A (undo b)⟩

theorem cosLE_affine_affine [Fintype Y] {x : Block V X} {y : Block V Y} {z : Block V Z} (hxy : x.Disjoint y)
    (hxz : x.Disjoint z) (hyz : y.Disjoint z) :
    CosLE (affineShears x y ⊔ affineShears y z) (affineShears x y) (affineShears y z) (√(Fintype.card Y))⁻¹ :=
  cosLE_affineShears_shears hxy (fun g hg => ⟨hxz.ignores_affine g hg, hyz.ignores_affine g hg⟩)
    fun L _ ⟨A, d, e⟩ => ⟨L.comp A, L d, by simp [e]⟩

theorem cosLE_affine_cubic [Fintype Y] {x : Block V X} {y : Block V Y} {z : Block V K} (hxy : x.Disjoint y)
    (hxz : x.Disjoint z) (hyz : y.Disjoint z) :
    CosLE (affineShears x y ⊔ cubicShears y z) (affineShears x y) (cubicShears y z) (√(Fintype.card Y))⁻¹ :=
  cosLE_affineShears_shears hxy (fun g hg => ⟨hxz.ignores_cubic g hg, hyz.ignores_cubic g hg⟩)
    fun L _ ⟨B, A, d, e⟩ => ⟨L.comp B, L.comp A, L d, by simp [e]⟩

/-! ## A cubic equation -/

variable (K) in
/-- The functions all of whose bits the character `χ` annihilates. -/
def annihilated (χ : Character (V → X)) : Submodule K (V → K) where
  carrier := {h | ∀ A : K →+ X, (χ fun v => A (h v)) = 0}
  zero_mem' A := (congrArg χ (funext fun _ => map_zero A)).trans (map_zero χ)
  add_mem' {h h'} e e' A := ((congrArg χ (funext fun v => map_add A (h v) (h' v))).trans
    (map_add χ (fun v => A (h v)) fun v => A (h' v))).trans (by rw [e A, e' A, add_zero])
  smul_mem' c _ e A := e (A.comp (.mulLeft c))

variable [Fintype K]

/-- **Lemma 8.7(b).** -/
theorem spreads_cubicShears_shears {x : Block V X} {y : Block V K} (hxy : x.Disjoint y) {𝓖 : AddSubgroup (V → K)}
    (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g) (closed : ∀ c : K, ∀ g ∈ 𝓖, c • g ∈ 𝓖) :
    Spreads (cubicShears x y) (shears y 𝓖) (3 / Fintype.card K) := by
  refine spreads_shears_shears x y hxy.ignores_cubic h𝓖 fun χ g₀ f ⟨B, A, d, e⟩ touched => ?_
  by_cases constant : (χ fun _ => d) ≠ 0
  · rw [Law.pr_eq_zero _ fun g all => constant (all (fun _ => d) ⟨0, 0, d, by simp⟩)]
    positivity
  by_cases linear : (fun v => (y.proj v + g₀.1 v) ^ 1) ∉ annihilated K χ
  · refine (Law.pr_mono _ fun g all A => ?_).trans ((pr_pow_mem_le closed y.proj g₀ linear).trans
      (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))
    simpa using all (fun v => A (y.proj v)) ⟨0, A, 0, by simp⟩
  have cube : (fun v => (y.proj v + g₀.1 v) ^ 3) ∉ annihilated K χ := fun cube => touched <| by
    have sum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (cube B) (not_not.1 linear A)) (not_not.1 constant)
    simp only [← map_add χ, add_zero] at sum
    exact (congrArg χ (funext fun v => by simp [e])).trans sum
  refine (Law.pr_mono _ fun g all B => ?_).trans ((pr_pow_mem_le closed y.proj g₀ cube).trans (by simp))
  simpa using all (fun v => B (y.proj v ^ 3)) ⟨B, 0, 0, by simp⟩

theorem cosLE_cubicShears_shears {x : Block V X} {y : Block V K} (hxy : x.Disjoint y) {𝓖 : AddSubgroup (V → K)}
    (h𝓖 : ∀ g ∈ 𝓖, Ignores x g ∧ Ignores y g) (closed : ∀ c : K, ∀ g ∈ 𝓖, c • g ∈ 𝓖) :
    CosLE (cubicShears x y ⊔ shears y 𝓖) (cubicShears x y) (shears y 𝓖) √(3 / Fintype.card K) :=
  (spreads_cubicShears_shears hxy h𝓖 closed).cosLE

theorem cosLE_cubic_affine {x : Block V X} {y : Block V K} {z : Block V Z} (hxy : x.Disjoint y) (hxz : x.Disjoint z)
    (hyz : y.Disjoint z) :
    CosLE (cubicShears x y ⊔ affineShears y z) (cubicShears x y) (affineShears y z) √(3 / Fintype.card K) :=
  cosLE_cubicShears_shears hxy (fun g hg => ⟨hxz.ignores_affine g hg, hyz.ignores_affine g hg⟩)
    fun c _ ⟨A, d, e⟩ => ⟨(AddMonoidHom.mulLeft c).comp A, c * d, by simp [e, mul_add]⟩

end AESIndependence
