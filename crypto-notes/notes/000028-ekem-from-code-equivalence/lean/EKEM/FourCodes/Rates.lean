import EKEM.FourCodes.Pool
import EKEM.FourCodes.Rates.Correct
import EKEM.FourCodes.Rates.Opposite

/-! # The experiments accept at the rates of the table, for almost every instance (Lemmas 12.3 and 12.4)

The instance is the shortening of a uniform self-dual code `Z`. Whichever extensions the reduction has found, they are
`Z` and `Zμ` up to isometries of the added block, which the experiment hides. So the probability of acceptance is the
average of one function of the resampled code. Lemma 12.4 gives its mean, and Lemma 12.3 its variance. -/

noncomputable section
namespace EKEM
open Module QuadraticSpace Problem

namespace Rates

/-- **Lemma 12.4.** -/
theorem table {B : Square → ℝ} (hB : ∀ X, B X ∈ Set.Icc 0 1) (l : Fin n) (ν β : Fin 2) (μ : Mask (n + 1))
    (guess : Guess) :
    |mean B ν β (pointer guess.1 false) (μ⁻¹ * pointer guess.2.1 guess.2.2) -
      rate (fun l => (hybrid l).ex B) (mean B · 0 1 (flip true)) (mean B · 1 1 (pointer l.succ false)) ν β μ guess| ≤
        1 / 2 ^ 1000 := by
  obtain ⟨i, j, ζ⟩ := guess
  have equal {x y : ℝ} (h : x = y) : |x - y| ≤ 1 / 2 ^ 1000 := by rw [h, sub_self, abs_zero]; positivity
  unfold rate
  dsimp only
  by_cases place : μ.perm i = j
  · rw [ite_eq_left place, mean_of_eq B ν β (by simp [pointer, ← place]),
      show ((μ⁻¹ * pointer j ζ).negates 0 ^^ (pointer i false).negates 0) = (ζ ^^ μ.negates i) by
        simp [pointer, ← place]]
    split_ifs with sign
    · rw [mean_congr B ν β (τ' := 1) rfl (by simp [target, flip, sign])]
      exact mean_correct ν β hB
    · rw [show (ζ ^^ μ.negates i) = true by simpa using Ne.symm sign]
      obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
      exacts [equal rfl, equal (mean_opposite B ν)]
  · rw [ite_eq_right place, mean_of_ne B ν β (by simpa [pointer, Equiv.symm_apply_eq] using Ne.symm place) l]
    obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
    exacts [equal ((mean_wrong B ν l).trans (ite_eq_left rfl).symm), equal (ite_eq_right (by decide)).symm]

theorem toLong_apply (v : Fin (n + 1 + ℓ) → F) : toLong v = ((v ∘ Fin.castAdd ℓ, 0), v ∘ Fin.natAdd (n + 1)) := rfl

theorem form_toLong (u v : Fin (n + 1 + ℓ) → F) : form (toLong u) (toLong v) = form u v := by
  simp only [toLong_apply, form_prod, form_pi, map_zero, add_zero]
  exact (Fin.sum_univ_add fun i => u i * v i).symm

theorem toLong_append (u : Fin (n + 1) → F) (v : Fin ℓ → F) : toLong (Fin.append u v) = ((u, 0), v) := by
  simp [toLong_apply, Function.comp_def]

/-- Two extensions of one code differ by an isometry of the added block. -/
theorem exists_isometry_of_isExtension {Y : Code (n + 1 + ℓ)} {Z Z' : Submodule F Long} (h : IsExtension Y Z)
    (h' : IsExtension Y Z') :
    ∃ a : Isometries Block, ((1 : Mask (n + 1)).isometry.prod a).prod (1 : Isometries (Fin ℓ → F)) • Z = Z' := by
  let e : ((Fin (n + 1) → F) × (Fin ℓ → F)) × Block →ₗ[F] Long :=
    { toFun p := ((p.1.1, p.2), p.1.2), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have onto : Function.Surjective e := fun z => ⟨((z.1.1, z.2), z.1.2), rfl⟩
  have same (p q) : form (e p) (e q) = form p q := add_right_comm ..
  have selfDual {Z : Submodule F Long} (hZ : Z.SelfDual) : (Z.comap e).SelfDual := Submodule.ext fun p => by
    rw [Submodule.mem_comap, hZ.mem_iff, onto.forall]
    simp only [same]
    rfl
  obtain ⟨a, ha⟩ := exists_isometry_of_same_part (selfDual h.1) (selfDual h'.1) fun m => by
    have := SetLike.ext_iff.1 (h.2.trans h'.2.symm) (Fin.append m.1 m.2)
    rwa [Submodule.mem_comap, Submodule.mem_comap, toLong_append] at this
  exact ⟨a, Orthogonal.smul_eq_iff.2 fun z => Orthogonal.smul_eq_iff.1 ha ((z.1.1, z.2), z.1.2)⟩

theorem isExtension_mask {Y : Code (n + 1 + ℓ)} {Z : Submodule F Long} (h : IsExtension Y Z) (μ : Mask (n + 1)) :
    IsExtension (image μ.applyFirst Y)
      ((μ.isometry.prod (1 : Isometries Block)).prod (1 : Isometries (Fin ℓ → F)) • Z) := by
  refine ⟨(Orthogonal.selfDual_smul _).2 h.1, ?_⟩
  rw [image_applyFirst, eq_comm, Orthogonal.smul_eq_iff, ← h.2]
  intro v
  rw [Submodule.mem_comap, Submodule.mem_comap, Mask.coe_isometryFirst, Mask.applyFirst, toLong_append]
  exact (Orthogonal.apply_mem_smul ((μ.isometry.prod (1 : Isometries Block)).prod 1) (toLong v)).symm

theorem resample_smul (γ : Isometries (Fin ℓ → F)) (g : Isometries Moving) (Z : Submodule F Long) :
    resample γ (g.prod (1 : Isometries (Fin ℓ → F)) • Z) = g.prod (1 : Isometries Kept) • resample γ Z := by
  ext x
  simp [resample, Orthogonal.mem_smul, mem_red, widen]

/-- The experiment on any two extensions, as a function of one extension `Z` of the first code. -/
theorem ex_experiment (B : Square → ℝ) (ν β : Fin 2) (guess : Guess) {μ : Mask (n + 1)} {Y : Code (n + 1 + ℓ)}
    {Z Z₁ Z₂ : Submodule F Long} (h : IsExtension Y Z) (h₁ : IsExtension Y Z₁)
    (h₂ : IsExtension (image μ.applyFirst Y) Z₂) :
    ((unif ExperimentCoins).ex fun coins => B (experiment ν β guess coins Z₁ Z₂)) =
      (unif (Isometries (Fin ℓ → F))).ex fun γ => scrambled B (arrange ν β
        ((resample γ Z).comap (guessFrame ν (pointer guess.1 false)))
        ((resample γ Z).comap (guessFrame ν (μ⁻¹ * pointer guess.2.1 guess.2.2)))) := by
  obtain ⟨a₁, rfl⟩ := exists_isometry_of_isExtension h h₁
  obtain ⟨a₂, rfl⟩ := exists_isometry_of_isExtension (isExtension_mask h μ) h₂
  refine (ex_unif_pair _).trans (Law.ex_congr _ fun γ => ?_)
  have untwisted (X : Triple) : X.comap (twist ν 1 1) = X := Submodule.ext fun p => by simp [twist]
  have unfolded (Z₁ Z₂ : Submodule F Long) : ((unif Scrambler).ex fun s => B (experiment ν β guess (γ, s) Z₁ Z₂)) =
      scrambled B (arrange ν β ((resample γ Z₁).comap (guessFrame ν (pointer guess.1 false)))
        ((resample γ Z₂).comap (guessFrame ν (pointer guess.2.1 guess.2.2)))) := by simp only [experiment, scrambled]
  rw [unfolded]
  simp only [resample_smul, comap_smul, inv_one, one_mul, untwisted, scrambled_twist]

/-- The shortening of a uniform self-dual code almost always has dimension `k`. -/
theorem pr_finrank_shortening : ((randomSelfDual Long).pr fun Z => finrank F (Z.comap toLong) ≠ k) ≤ 1 / 2 ^ 1000 :=
  pr_finrank_comap_ne (injective_of_form form_toLong) (by rw [k_def]; omega)
    (by simp only [finrank_prod, finrank_fin_fun]; rw [n_eq, w_def, ℓ_def, k_def])

theorem le_dual_of_isExtension {Y : Code (n + 1 + ℓ)} {Z : Submodule F Long} (h : IsExtension Y Z) : Y ≤ Y.dual := by
  obtain ⟨hZ, rfl⟩ := h
  exact fun u hu v hv => (form_toLong v u).symm.trans (hZ.form_eq_zero hv hu)

/-- It is then a uniform instance. -/
theorem close_shortening :
    Close (1 / 2 ^ 1000) ((randomSelfDual Long).map (·.comap toLong)) (randomCode (n + 1 + ℓ) k) := by
  refine ((invariant_randomSelfDual.comap form_toLong).close (P := fun Y : Code _ => finrank F Y = k)
    invariant_randomCode
    fun X hX dim Y hY => ?_).mono pr_finrank_shortening
  obtain ⟨Z, hZ, rfl⟩ := Law.mem_support_map.1 hX
  obtain ⟨le, dim'⟩ := (mem_support_randomCode (by rw [n_eq, ℓ_def, k_def]; omega)).1 hY
  exact exists_smul_eq (le_dual_of_isExtension ⟨mem_support_randomSelfDual.1 hZ, rfl⟩) le (dim.trans dim'.symm)

end Rates
open Rates

/-- Let `B X` be the probability that a test accepts the four codes `X`. Given the instance, an experiment then accepts
with a probability that is close, in mean square, to the entry of the table. -/
theorem exists_rates (B : Square → ℝ) (nonneg : ∀ X, 0 ≤ B X) (le_one : ∀ X, B X ≤ 1) :
    ∃ u w : Fin 2 → ℝ, (∀ ν, 0 ≤ u ν) ∧ (∀ ν, 0 ≤ w ν) ∧
      ∀ extend : Code (n + 1 + ℓ) → Submodule F Long,
        (∀ Y : Code _, Y ≤ Y.dual → Y.dim = k → IsExtension Y (extend Y)) →
      ∀ (ν β : Fin 2) (μ : Mask (n + 1)) (guess : Guess),
        let r := rate (fun l => (hybrid l).ex B) u w ν β μ guess
        ((randomCode (n + 1 + ℓ) k).ex fun Y => (((unif ExperimentCoins).ex fun coins =>
          B (experiment ν β guess coins (extend Y) (extend (image μ.applyFirst Y)))) - r) ^ 2) ≤
            1.1 / 37 ^ 44 * r + 1 / 2 ^ 900 := by
  classical
  have unit {α : Type} (μ : Law α) {φ : α → ℝ} (h : ∀ a, φ a ∈ Set.Icc 0 1) : μ.ex φ ∈ Set.Icc 0 1 :=
    ⟨μ.ex_nonneg _ fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩
  have hB (X) : B X ∈ Set.Icc 0 1 := ⟨nonneg X, le_one X⟩
  have hmean (ν β σ σ') : mean B ν β σ σ' ∈ Set.Icc 0 1 := unit _ fun _ => scrambled_mem hB _
  obtain ⟨l⟩ : Nonempty (Fin n) := ⟨⟨0, by rw [n_eq]; omega⟩⟩
  refine ⟨(mean B · 0 1 (Rates.flip true)), (mean B · 1 1 (pointer l.succ false)), fun _ => (hmean ..).1,
    fun _ => (hmean ..).1, fun extend isExtension ν β μ guess => ?_⟩
  intro r
  let ω (Y : Code (n + 1 + ℓ)) := (unif ExperimentCoins).ex fun coins =>
    B (experiment ν β guess coins (extend Y) (extend (image μ.applyFirst Y)))
  let m := mean B ν β (pointer guess.1 false) (μ⁻¹ * pointer guess.2.1 guess.2.2)
  have hω (Y) : ω Y ∈ Set.Icc 0 1 := unit _ fun _ => hB _
  have hm : m ∈ Set.Icc 0 1 := hmean ..
  have hr : r ∈ Set.Icc 0 1 := by unfold r rate; split_ifs <;> first | exact hmean .. | exact unit _ hB
  have near : |m - r| ≤ 1 / 2 ^ 1000 := table hB l ν β μ guess
  have bounded (Y) : (ω Y - m) ^ 2 ≤ 1 := by nlinarith only [(hω Y).1, (hω Y).2, hm.1, hm.2]
  have pool := resampling_concentrates (M := Moving) isFrame_fixedFrame (a := 6268) (by omega)
    (by simp only [finrank_prod, finrank_fin_fun]; rw [n_eq, w_def, ℓ_def])
    (by simp only [finrank_prod, finrank_fin_fun]; rw [w_def]; omega) fun Z => scrambled_mem hB (arrange ν β
      (Z.comap (guessFrame ν (pointer guess.1 false))) (Z.comap (guessFrame ν (μ⁻¹ * pointer guess.2.1 guess.2.2))))
  have shortened : ((randomSelfDual Long).ex fun Z => (ω (Z.comap toLong) - m) ^ 2) ≤
      Flag.decay ^ finrank F (Fin D → F) * m + 10 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 := by
    refine le_trans ?_ (add_le_add pool pr_finrank_shortening)
    rw [Law.pr_eq, ← Law.ex_add]
    refine Law.ex_mono_support _ fun Z hZ => ?_
    split_ifs with dim
    · exact le_add_of_nonneg_of_le (sq_nonneg _) (bounded _)
    · have h : IsExtension (Z.comap toLong) Z := ⟨mem_support_randomSelfDual.1 hZ, rfl⟩
      rw [add_zero]
      exact (congrArg (fun x => (x - m) ^ 2) (ex_experiment B ν β guess h
        (isExtension _ (le_dual_of_isExtension h) (not_not.1 dim))
        (isExtension _ (le_dual_of_isExtension (isExtension_mask h μ))
          (by rw [image_applyFirst]; exact (Orthogonal.finrank_smul ..).trans (not_not.1 dim))))).le
  have uniform := (abs_le.1 (close_shortening.abs_ex_sub_le (fun Y => sq_nonneg (ω Y - m)) bounded)).1
  have decay : Flag.decay ^ finrank F (Fin D → F) ≤ 1.1 / 37 ^ 44 := by
    rw [finrank_fin_fun, D_def]; norm_num [Flag.decay]
  have small : (1 : ℝ) / 2 ^ 900 = 2 ^ 100 * (1 / 2 ^ 1000) := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  have ε₀ := close_shortening.nonneg
  rw [Law.ex_map] at uniform
  rw [small]
  generalize (1 : ℝ) / 2 ^ 1000 = ε at near shortened uniform ε₀ ⊢
  rw [abs_le] at near
  have recentre := (randomCode (n + 1 + ℓ) k).ex_mono fun Y => show (ω Y - r) ^ 2 ≤ (ω Y - m) ^ 2 + 2 * ε by
    nlinarith only [near.1, near.2, (hω Y).1, (hω Y).2, hm.1, hm.2, hr.1, hr.2]
  rw [Law.ex_add, Law.ex_const] at recentre
  exact recentre.trans (by linarith only [uniform, shortened, mul_le_mul_of_nonneg_right decay hm.1, near.2, ε₀])

end EKEM
