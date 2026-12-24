import BeyondAlekhnovich.Conventions.Cosets
import BeyondAlekhnovich.Conventions.Rules

/-!
# Substituting for a fresh uniform part (Lemma 9.1(b) and (c))
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]
  {W : ℕ → Type} [∀ n, AddCommGroup (W n)] [∀ n, Module F2 (W n)] [∀ n, Bits (W n)] [∀ n, Finite (W n)] [hW : PolySpace W]

omit [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] hX [∀ n, Module F2 (V n)] hV in
theorem LooksUniformGiven.drop_public {μ : ∀ n, Law (X n × V n)} (h : LooksUniformGiven μ) :
    LooksUniform fun n => (μ n).map Prod.snd :=
  (Indistinguishable.map h (.of_isProj fun _ => IsProj.id.snd)).trans (.of_eq fun _ => Law.prod_map_snd ..)

/-- **Rerandomization.** An array that enters through a public linear map may be made fresh and uniform. -/
theorem CanLookUniform.to_coset {P : ∀ n, X n → V n → Prop} {Q : ∀ n, Submodule F2 (V n) → V n → Prop}
    (h : CanLookUniform P) {d : ℕ} {A : ℕ → Type} [∀ n, AddCommGroup (A n)] [∀ n, Module F2 (A n)] [∀ n, Finite (A n)]
    (Λ : ∀ n, X n → A n →ₗ[F2] V n) (hΛ : ∀ n H, DegLE (fun π => Λ n π H) d)
    (step : ∀ᶠ n in atTop, ∀ π T, P n π T → ∃ H F, T = Λ n π H + F ∧ Q n (LinearMap.range (Λ n π)) F) :
    CosetCanLookUniform Q := by
  obtain ⟨μ, looks, form⟩ := h
  have masked : LooksUniformGiven fun n => (unif (A n)).bind fun H => (μ n).map fun x => ((0 : F2), x.2 + Λ n x.1 H) :=
    .bind _ fun H _ => looks.transform (fun _ _ => (0 : F2)) (fun n π => Λ n π (H n)) (fun _ => .id) (fun _ => .const _)
      (fun n => hΛ n _) (.of_forall fun _ => Function.surjective_id)
  refine ⟨fun n => (μ n).bind fun x => law fun H => Λ n x.1 H + x.2,
    .trans (.of_eq fun n => Law.ext' fun φ => ?_) masked.drop_public, ?_⟩
  · simp only [Law.ex_bind, Law.ex_map, ex_law]
    rw [Law.ex_comm]
    simp only [add_comm]
  · filter_upwards [form, step] with n form step
    refine .bind _ fun x hx => ?_
    obtain ⟨H, F, hT, hQ⟩ := step _ _ (form x hx)
    rw [law_eq_uniformCoset, hT, uniformCoset_shift (LinearMap.mem_range_self _ H)]
    exact .single hQ

private theorem indist_with_advice {A B Y Z : ℕ → Type} [∀ n, Bits (Y n)] [∀ n, Bits (Z n)] {μ ν : ∀ n, Law (Y n)}
    (h : Indistinguishable μ ν) (ρ : ∀ n, Law (A n)) (σ : ∀ n, A n → Law (B n)) (f : ∀ n, A n → B n → Y n → Z n)
    (hf : ∀ (a : ∀ n, A n) (b : ∀ n, B n), PolySize fun n => f n (a n) (b n)) :
    Indistinguishable (fun n => (ρ n).bind fun a => (σ n a).bind fun b => (μ n).map (f n a b))
      fun n => (ρ n).bind fun a => (σ n a).bind fun b => (ν n).map (f n a b) :=
  .bind ρ fun a _ => .bind (fun n => σ n (a n)) fun b _ => h.map (hf a b)

namespace CosetCanLookUniform
variable {P R : ∀ n, Submodule F2 (V n) → V n → Prop} {Q : ∀ n, Submodule F2 (W n) → W n → Prop}

theorem map (h : CosetCanLookUniform P)
    (step : ∀ᶠ n in atTop, ∃ Λ : V n →ₗ[F2] W n, Function.Surjective Λ ∧ ∀ S F, P n S F → Q n (S.map Λ) (Λ F)) :
    CosetCanLookUniform Q := by
  obtain ⟨ν, looks, form⟩ := h
  obtain ⟨Λ, hΛ⟩ := Filter.skolem.1 step
  have := hV.linear; have := hW.linear
  exact ⟨fun n => (ν n).map (Λ n), (Indistinguishable.map looks (polySize_of_affine fun n => .linearMap (Λ n) .id)).trans
    (.of_eventuallyEq (hΛ.mono fun n h => law_of_surjective (Λ n).toAddMonoidHom h.1)),
    (form.and hΛ).mono fun n h => h.1.map _ h.2.2⟩

omit [∀ n, Bits (W n)] hV hW in
/-- The element can be written as `Λ(H) + v`, where `H` is fresh and uniform and `v` is uniform in a smaller coset. -/
theorem split {G : ∀ n, (W n →ₗ[F2] V n) → Submodule F2 (V n) → V n → Prop} (h : CosetCanLookUniform P)
    (step : ∀ᶠ n in atTop, ∀ S F, P n S F → ∃ Λ S₁, S = S₁ ⊔ LinearMap.range Λ ∧ G n Λ S₁ F) :
    ∃ ρ : ∀ n, Law ((W n →ₗ[F2] V n) × Submodule F2 (V n) × V n), (∀ᶠ n in atTop, ∀ x ∈ (ρ n).support, G n x.1 x.2.1 x.2.2) ∧
      LooksUniform fun n => (ρ n).bind fun x =>
        (uniformCoset x.2.1 x.2.2).bind fun v => (unif (W n)).map fun H => x.1 H + v := by
  obtain ⟨ν, looks, form⟩ := h
  suffices h : ∀ᶠ n in atTop, ∃ ρ : Law ((W n →ₗ[F2] V n) × Submodule F2 (V n) × V n), (∀ x ∈ ρ.support, G n x.1 x.2.1 x.2.2) ∧
      (ρ.bind fun x => (uniformCoset x.2.1 x.2.2).bind fun v => (unif (W n)).map fun H => x.1 H + v) = ν n from
    let ⟨ρ, h⟩ := Filter.skolem.1 h
    ⟨ρ, h.mono fun _ => And.left, .trans (.of_eventuallyEq (h.mono fun _ => And.right)) looks⟩
  filter_upwards [form, step] with n ⟨ρ, form, eq⟩ step
  choose! Λ S₁ hS hG using step
  refine ⟨ρ.map fun x => (Λ x.1 x.2, S₁ x.1 x.2, x.2), fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hy
    exact hG _ _ (form x hx)
  · rw [eq, Law.map_bind]
    refine ρ.bind_congr_support fun x hx => ?_
    have sum := uniformCoset_add (S₁ x.1 x.2) (LinearMap.range (Λ x.1 x.2)) x.2 0
    rw [← hS _ _ (form x hx), add_zero, ← law_eq_uniformCoset] at sum
    rw [← sum]
    exact Law.ext' fun φ => by simp only [ex_add_law, Law.ex_bind, Law.ex_map, ex_law, add_zero, zero_add, add_comm]

/-- **Substitution** of a fresh element that is pseudorandom given `π`. The result may miss its form with negligible
probability. -/
theorem subst_of_negligible {R : ∀ n, X n → V n → Prop} (h : CosetCanLookUniform P) {μ : ∀ n, Law (X n × W n)}
    (fresh : LooksUniformGiven μ) {ε : ℕ → ℝ} (hε : Negligible ε)
    (step : ∀ᶠ n in atTop, ∀ S F, P n S F → ∃ Λ : W n →ₗ[F2] V n, S = LinearMap.range Λ ∧
      ((μ n).pr fun y => ¬R n y.1 (Λ y.2 + F)) ≤ ε n) : CanLookUniform R := by
  have := hX.linear; have := hV.linear; have := hW.linear
  obtain ⟨ρ, form, looks⟩ := h.split (G := fun n Λ S F => S = ⊥ ∧ ((μ n).pr fun y => ¬R n y.1 (Λ y.2 + F)) ≤ ε n)
    (step.mono fun n step S F h => let ⟨Λ, eq, rare⟩ := step S F h; ⟨Λ, ⊥, by simp [eq], rfl, rare⟩)
  have replaced := indist_with_advice fresh ρ (fun _ x => uniformCoset x.2.1 x.2.2) (fun _ x v y => (y.1, x.1 y.2 + v))
    fun x v => polySize_of_affine fun n => IsAffine.id.fst.prodMk ((IsAffine.id.snd.linearMap (x n).1).add (.const (v n)))
  have ideal := (Indistinguishable.refl fun n => (μ n).map Prod.fst).prod looks
  refine .of_negligible (.of_indist (replaced.trans (.trans (.of_eq fun n => Law.ext' fun φ => ?_) ideal))) hε ?_
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod']
  · filter_upwards [form] with n form
    rw [Law.pr_bind]
    refine Law.ex_le_const_support _ fun x hx => ?_
    rw [(form x hx).1, uniformCoset_bot, Law.pure_bind, Law.pr_map]
    exact (form x hx).2

/-- **Substitution** for the whole of the uniform part. -/
theorem subst {Q : ∀ n, X n → W n → Prop} {R : ∀ n, X n → V n → Prop} (h : CosetCanLookUniform P) (fresh : CanLookUniform Q)
    (step : ∀ᶠ n in atTop, ∀ S F, P n S F → ∃ Λ : W n →ₗ[F2] V n, S = LinearMap.range Λ ∧ ∀ π H, Q n π H → R n π (Λ H + F)) :
    CanLookUniform R := by
  obtain ⟨μ, looks, form⟩ := fresh
  refine h.subst_of_negligible looks .zero ?_
  filter_upwards [form, step] with n form step S F hP
  obtain ⟨Λ, eq, hR⟩ := step S F hP
  exact ⟨Λ, eq, (Law.pr_eq_zero_iff.2 fun y hy => not_not.2 (hR _ _ (form y hy))).le⟩

/-- **Substitution** for some of the uniform part, of an element that has a uniform part of its own. -/
theorem subst_coset (h : CosetCanLookUniform P) (fresh : CosetCanLookUniform Q)
    (step : ∀ᶠ n in atTop, ∀ S F, P n S F → ∃ (Λ : W n →ₗ[F2] V n) (S₁ : Submodule F2 (V n)), S = S₁ ⊔ LinearMap.range Λ ∧
      ∀ S' F', Q n S' F' → R n (S₁ ⊔ S'.map Λ) (F + Λ F')) : CosetCanLookUniform R := by
  have := hV.linear; have := hW.linear
  obtain ⟨ρ, form, looks⟩ := h.split (W := W) (G := fun n Λ S F => ∀ S' F', Q n S' F' → R n (S ⊔ S'.map Λ) (F + Λ F')) step
  obtain ⟨ν, looks', form'⟩ := fresh
  have replaced := indist_with_advice looks' ρ (fun _ x => uniformCoset x.2.1 x.2.2) (fun _ x v H => x.1 H + v)
    fun x v => polySize_of_affine fun n => (IsAffine.id.linearMap (x n).1).add (.const (v n))
  refine ⟨_, replaced.trans looks, ?_⟩
  filter_upwards [form, form'] with n form form'
  refine RandomCoset.bind (ρ n) fun x hx => ?_
  have sum : ((uniformCoset x.2.1 x.2.2).bind fun v => (ν n).map fun H => x.1 H + v) =
      uniformCoset x.2.1 x.2.2 + (ν n).map x.1 :=
    Law.ext' fun φ => by
      simp only [ex_add_law, Law.ex_bind, Law.ex_map]
      exact Law.ex_congr _ fun v => Law.ex_congr _ fun H => congrArg φ (add_comm _ v)
  rw [sum]
  exact (RandomCoset.single (P := fun S F => S = x.2.1 ∧ F = x.2.2) ⟨rfl, rfl⟩).add
    (form'.map (Q := fun S F => R n (x.2.1 ⊔ S) (x.2.2 + F)) x.1 (form x hx)) (by rintro _ _ _ _ ⟨rfl, rfl⟩ h; exact h)

end CosetCanLookUniform

end BeyondAlekhnovich
