import EKEM.FourCodes.Rates.Kinds

/-! # A correct guess gives one of the hybrids

The code is uniform, and by Witt's theorem any three functionals can be added to `ρ`, `s₁` and `s₂` without changing the
distribution. So these are uniform and independent. -/

noncomputable section
namespace EKEM.Rates
open Module QuadraticSpace

variable (ν β : Fin 2)

theorem isFrame_guessFrame (σ : Mask (n + 1)) : IsFrame (guessFrame ν σ) where
  form_eq := fun (c, s) (c', s') => by
    simp only [guessFrame_apply, form_prod, form_pi, Mask.apply_dotProduct]
    split_ifs <;> simp [dotProduct, Fin.sum_univ_succ] <;>
      linear_combination (s 0 * s' 0 + s 1 * s' 1 + s 2 * s' 2) * six_mul_six
  eq_zero s zero := by
    have h₀ : s 0 = 0 := (mul_eq_zero.1 (congrArg (·.2.2 0) zero : 6 * s 0 = 0)).resolve_left (by decide)
    funext i
    fin_cases i
    exacts [h₀, congrArg (·.2.2 1) zero, congrArg (·.2.2 3) zero]
  finrank_eq := by simp only [finrank_prod, finrank_fin_fun]; omega

instance : Split Short := (isFrame_guessFrame 0 1).split

instance : Split Long := (isFrame_fixedFrame.widen (M := Moving)).split

/-- The three functionals `⟨θᵢ, ·⟩`. -/
def functionals (θ : Fin 3 → Word) : Word →ₗ[F] Fin 3 → F := .pi fun i => form (θ i)

def triple (C : Submodule F Word) (θ : Fin 3 → Word) : Triple := C.map (LinearMap.id.prod (functionals θ))

theorem mem_triple {C : Submodule F Word} {θ : Fin 3 → Word} {p : Word × (Fin 3 → F)} :
    p ∈ triple C θ ↔ p.1 ∈ C ∧ p.2 = functionals θ p.1 :=
  ⟨by rintro ⟨d, hd, rfl⟩; exact ⟨hd, rfl⟩, fun h => ⟨p.1, h.1, Prod.ext rfl h.2.symm⟩⟩

theorem exists_triple {X : Triple} (determined : ∀ s, (0, s) ∈ X → s = 0) : ∃ θ, X = triple (X.map (.fst F _ _)) θ := by
  obtain ⟨g, hg⟩ := (LinearMap.fst F _ _ ∘ₗ X.subtype).exists_leftInverse_of_injective <|
    (Submodule.eq_bot_iff _).2 fun p (zero : p.1.1 = 0) =>
      Subtype.ext (Prod.ext zero (determined p.1.2 (by rw [← zero]; exact p.2)))
  choose θ hθ using fun i : Fin 3 => exists_form_eq (.proj i ∘ₗ .snd F Word (Fin 3 → F) ∘ₗ X.subtype ∘ₗ g)
  have value {p} (hp : p ∈ X) : functionals θ p.1 = p.2 := funext fun i =>
    (hθ i p.1).trans (congrArg (·.1.2 i) (LinearMap.congr_fun hg ⟨p, hp⟩))
  refine ⟨θ, Submodule.ext fun p => ⟨fun hp => mem_triple.2 ⟨⟨p, hp, rfl⟩, (value hp).symm⟩, ?_⟩⟩
  rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  change (p.1, functionals θ p.1) ∈ X
  rwa [value hp]

/-- The preimage under this map adds `θ` to the functionals. -/
def shear (θ : Fin 3 → Word) : Word × (Fin 3 → F) →ₗ[F] Word × (Fin 3 → F) :=
  (LinearMap.fst F _ _).prod (.snd F _ _ - functionals θ ∘ₗ .fst F _ _)

theorem shear_apply (θ : Fin 3 → Word) (p : Word × (Fin 3 → F)) : shear θ p = (p.1, p.2 - functionals θ p.1) := rfl

theorem comap_shear (C : Submodule F Word) (θ θ' : Fin 3 → Word) :
    (triple C θ).comap (shear θ') = triple C (θ + θ') := by
  have (c : Word) : functionals (θ + θ') c = functionals θ c + functionals θ' c :=
    funext fun i => by simp [functionals]
  ext p
  simp only [Submodule.mem_comap, shear_apply, mem_triple, sub_eq_iff_eq_add, this]

theorem combine_triple (v : Fin 3 → F) (C : Submodule F Word) (θ : Fin 3 → Word) :
    combine v (triple C θ) = withPad C (∑ i, v i • θ i) := by
  have (c : Word) : form (∑ i, v i • θ i) c = v ⬝ᵥ functionals θ c := by simp [dotProduct, functionals]
  ext c
  simp only [mem_combine, mem_triple, mem_withPad, this]
  exact ⟨by rintro ⟨_, ⟨h, rfl⟩, eq⟩; exact ⟨h, eq.symm⟩, fun h => ⟨_, ⟨h.1, rfl⟩, h.2.symm⟩⟩

/-- The pads `s₁`, `s₁ + ρ` and `s₂` are uniform and independent as well. -/
theorem ex_arrange_triple (φ : Square → ℝ) (C : Submodule F Word) :
    ((unif (Fin 3 → Word)).ex fun θ => φ (arrange ν β (triple C θ) (triple C θ))) =
      (unif (Fin 3 → Word)).ex fun θ => φ fun i j => withPad C (θ (padIndex ⟨ν + β, by omega⟩ i j)) := by
  let pads (θ : Fin 3 → Word) : Fin 3 → Word := if ν = 0 then ![θ 1, θ 0 + θ 1, θ 2] else ![θ 1, θ 2, θ 0 + θ 1]
  have inj : pads.Injective := Function.LeftInverse.injective
    (g := fun t => if ν = 0 then ![t 1 - t 0, t 0, t 2] else ![t 2 - t 0, t 0, t 1])
    fun θ => funext fun i => by by_cases h : ν = 0 <;> fin_cases i <;> simp [pads, h]
  refine Eq.trans ?_ (ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 inj)) _)
  refine Law.ex_congr _ fun θ => congrArg φ (funext₂ fun i j => ?_)
  rw [arrange, ite_self, combine_triple]
  refine congrArg (withPad C) ?_
  fin_cases ν <;> fin_cases β <;> cases i <;> cases j <;> simp [pads, padOf, padIndex, fromFirst, Fin.sum_univ_succ]

theorem mean_correct {B : Square → ℝ} (hB : ∀ X, B X ∈ Set.Icc 0 1) :
    |mean B ν β 1 1 - (hybrid ⟨ν + β, by omega⟩).ex B| ≤ 1 / 2 ^ 1000 := by
  classical
  have frame := isFrame_guessFrame ν 1
  let φ (X : Triple) := scrambled B (arrange ν β X X)
  let W := LinearMap.range (guessFrame ν 1 ∘ₗ .inr F Word (Fin 3 → F))
  have sheared (θ) : ((randomSelfDual Short).ex fun Z => φ ((Z.comap (guessFrame ν 1)).comap (shear θ))) =
      mean B ν β 1 1 :=
    invariant_randomSelfDual.ex_comap (e := guessFrame ν 1 ∘ₗ shear θ) (frame.injective.comp
      (Function.LeftInverse.injective (g := fun p => (p.1, p.2 + functionals θ p.1)) fun p => by simp [shear_apply]))
      frame.injective (fun p q => (frame.form_eq _ _).trans (frame.form_eq p q).symm) φ
  have rare := pr_inf_ne_bot (U := W) (by
    have : finrank F W ≤ _ := LinearMap.finrank_range_le _
    rw [frame.finrank_eq, finrank_word, R_eq]
    omega)
  have unit (X : (Fin 3 → Word) → Square) : ((unif _).ex fun θ => scrambled B (X θ)) ∈ Set.Icc 0 1 :=
    ⟨Law.ex_nonneg _ _ fun _ => (scrambled_mem hB _).1, Law.ex_le_const _ fun _ => (scrambled_mem hB _).2⟩
  rw [← (Law.ex_congr (unif _) sheared).trans (Law.ex_const ..), Law.ex_comm, ex_hybrid, ← frame.map_red, Law.ex_map,
    ← Law.ex_sub]
  rw [Law.pr_eq] at rare
  refine (Law.abs_ex_le ..).trans ((Law.ex_mono_support _ fun Z _ => ?_).trans rare)
  split_ifs with meets
  · exact abs_sub_le_iff.2 ⟨(sub_le_self _ (unit _).1).trans (unit _).2, (sub_le_self _ (unit _).1).trans (unit _).2⟩
  · obtain ⟨θ₀, eq⟩ := exists_triple (X := Z.comap (guessFrame ν 1)) fun s hs =>
      frame.eq_zero s ((not_not.1 meets).le ⟨hs, s, rfl⟩)
    replace eq : _ = triple (red (guessFrame ν 1) Z) θ₀ := eq
    simp only [eq, comap_shear]
    rw [ex_unif_comp (law_add_left θ₀) fun θ => φ (triple _ θ), ex_arrange_triple, sub_self, abs_zero]

end EKEM.Rates
