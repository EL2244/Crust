import EKEM.Background.Frames
import EKEM.Background.Isotropic
import EKEM.Background.Symmetry
import EKEM.FourCodes.Square
import Shared.Algebra.QuadraticSpaces.Witt

/-! # Random self-orthogonal codes (Section 9)

By Witt's theorem, a random code whose distribution is invariant under isometries contains all vectors of one length
with the same probability. So it meets a fixed subspace about as often as a uniform subspace would. This is (9.1). -/

noncomputable section
namespace EKEM
open Module Submodule QuadraticSpace

variable {V V' W : Type} [AddCommGroup V] [Module F V] [QuadraticSpace F V] [Finite V]
  [AddCommGroup V'] [Module F V'] [Finite V'] [AddCommGroup W] [Module F W] [Finite W]

namespace Invariant
variable {μ : Law (Submodule F V)} {d : ℕ}

theorem pr_mem_le (h : Invariant (Isometries V) μ) (dim : ∀ X ∈ μ.support, finrank F X = d) (long : 4 ≤ finrank F V)
    {v : V} (hv : v ≠ 0) : μ.pr (v ∈ ·) ≤ 39 * (37 ^ d / 37 ^ finrank F V) := by
  classical
  have many : 1 / 39 ≤ (unif V).pr fun u => form u u = form v v ∧ u ≠ 0 := by
    have length := (abs_le.1 (abs_pr_length_sub_le (⊤ : Submodule F V) (form v v) (m := 2) long)).1
    have zero := pr_mem_subspace_le (X := (⊥ : Submodule F V)) (m := 4) (by simpa)
    have := (unif V).pr_le_add (E := fun u => form u u = form v v) (F := fun u => form u u = form v v ∧ u ≠ 0)
      (G := (· ∈ (⊥ : Submodule F V))) fun u hu => by simp [hu, em']
    simp only [mem_top, true_and, Law.pr_true] at length
    linarith
  have count : ((unif V).pr fun u => form u u = form v v ∧ u ≠ 0) * μ.pr (v ∈ ·) ≤ 37 ^ d / 37 ^ finrank F V := calc
    _ ≤ (unif V).ex fun u => μ.pr (u ∈ ·) := by
      rw [(unif V).pr_eq, ← Law.ex_mul_const]
      refine Law.ex_mono _ fun u => ?_
      split_ifs with hu
      · obtain ⟨g, -, rfl⟩ := exists_isometry_fixing (X := ⊥) (x := v) (y := u) hv hu.2 hu.1.symm (by simp)
        simp [← h.pr g (g v ∈ ·)]
      · simpa using μ.pr_nonneg _
    _ = μ.ex fun X => (unif V).pr (· ∈ X) := Law.ex_comm ..
    _ ≤ _ := μ.ex_le_const_support fun X hX => by rw [pr_mem_subspace, dim X hX]
  nlinarith [μ.pr_nonneg (v ∈ ·)]

/-- A union bound over the lines of `U`. -/
theorem pr_meets_le (h : Invariant (Isometries V) μ) (dim : ∀ X ∈ μ.support, finrank F X = d) (long : 4 ≤ finrank F V)
    (U : Submodule F V) : (μ.pr fun X => ∃ v ∈ X, v ∈ U ∧ v ≠ 0) ≤ 1.1 * 37 ^ (d + finrank F U) / 37 ^ finrank F V := by
  classical
  have := Fintype.ofFinite U
  calc _ ≤ μ.ex fun X => ((Finset.univ.filter fun v : U => v.1 ∈ X ∧ v.1 ≠ 0).card : ℝ) / 36 := by
        refine μ.pr_le_ex (fun _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
          fun X ⟨v, hX, hU, ne⟩ => (one_le_div (by norm_num)).2 ?_
        exact_mod_cast (by decide : 36 = (Finset.univ.filter fun c : F => c ≠ 0).card).trans_le
          (Finset.card_le_card_of_injOn (· • (⟨v, hU⟩ : U)) (fun c hc => by simpa [X.smul_mem c hX, ne] using hc)
            fun c _ c' _ eq => smul_left_injective F ne (congrArg Subtype.val eq))
    _ ≤ (∑ _ : U, 39 * (37 ^ d / 37 ^ finrank F V)) / 36 := by
        rw [Law.ex_div_const, Law.ex_card_filter]
        gcongr with v
        by_cases zero : v.1 = 0
        · rw [μ.pr_eq_zero fun _ h => h.2 zero]; positivity
        · exact (μ.pr_mono fun _ => And.left).trans (h.pr_mem_le dim long zero)
    _ = 39 / 36 * 37 ^ (d + finrank F U) / 37 ^ finrank F V := by
        rw [Finset.sum_const, Finset.card_univ, card_eq_pow_finrank (K := F), card_F, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by gcongr; norm_num

/-- The part of an invariant code that an embedding sees depends only on the form that the embedding induces. -/
theorem ex_comap (h : Invariant (Isometries V) μ) {e e' : V' →ₗ[F] V} (he : Function.Injective e)
    (he' : Function.Injective e') (same : ∀ x y, form (e x) (e y) = form (e' x) (e' y)) (φ : Submodule F V' → ℝ) :
    (μ.ex fun Z => φ (Z.comap e)) = μ.ex fun Z => φ (Z.comap e') := by
  obtain ⟨g, hg⟩ := witt he he' same
  refine Eq.trans (μ.ex_congr fun Z => congrArg φ ?_) (h g fun Z => φ (Z.comap e'))
  ext x
  simp [← hg]

theorem comap [QuadraticSpace F V'] (h : Invariant (Isometries V) μ) {e : V' →ₗ[F] V}
    (same : ∀ x y, form (e x) (e y) = form x y) : Invariant (Isometries V') (μ.map (·.comap e)) := fun g =>
  h.ex_comap (e := e ∘ₗ g⁻¹.linear) ((injective_of_form same).comp g⁻¹.injective) (injective_of_form same)
    (by simp [same])

end Invariant

/-! ## Uniform self-orthogonal codes -/

section SelfOrthogonal
variable {N k : ℕ}

theorem mem_support_randomCode (h : 2 * k ≤ N) {Y : Code N} : Y ∈ (randomCode N k).support ↔ Y ≤ Y.dual ∧ Y.dim = k :=
  (Law.mem_support_cond (pr_unif_pos (exists_selfOrthogonal h))).trans (and_iff_right (mem_support_unif Y))

theorem invariant_randomCode : Invariant (Isometries (Fin N → F)) (randomCode N k) :=
  invariant_unif.cond fun g Y => and_congr g.smul_le_ortho (g.finrank_smul Y).congr_left

theorem pr_randomCode_meets (h : 2 * k ≤ N) (long : 4 ≤ N) (U : Code N) :
    ((randomCode N k).pr fun Y => ∃ v ∈ Y, v ∈ U ∧ v ≠ 0) ≤ 1.1 * 37 ^ (k + finrank F U) / 37 ^ N := by
  simpa only [finrank_fin_fun] using
    invariant_randomCode.pr_meets_le (fun _ hY => ((mem_support_randomCode h).1 hY).2) (by simpa) U

theorem pr_dual_meets (h : 2 * k ≤ N) (long : 4 ≤ N) (U : Code N) :
    ((randomCode N k).pr fun Y => ∃ v ∈ Y.dual, v ∈ U ∧ v ≠ 0) ≤ 1.1 * 37 ^ finrank F U / 37 ^ k := by
  have dual : Invariant (Isometries (Fin N → F)) ((randomCode N k).map ortho) := fun g φ => by
    simpa only [Law.ex_map, g.smul_ortho] using invariant_randomCode g fun Y => φ (ortho Y)
  refine (dual.pr_meets_le (d := N - k) (fun X hX => ?_) (by simpa) U).trans_eq ?_
  · obtain ⟨Y, hY, rfl⟩ := Law.mem_support_map.1 hX
    have dim : finrank F Y = k := ((mem_support_randomCode h).1 hY).2
    have := (finrank_add_finrank_ortho Y).trans (finrank_fin_fun F)
    omega
  · rw [finrank_fin_fun, pow_add, ← pow_sub_mul_pow (37 : ℝ) (show k ≤ N by omega)]
    field_simp

end SelfOrthogonal

/-! ## Uniform self-dual codes -/

theorem invariant_randomSelfDual : Invariant (Isometries V) (randomSelfDual V) :=
  invariant_unif.cond fun g _ => g.selfDual_smul

variable [Split V]

theorem mem_support_randomSelfDual {Z : Submodule F V} : Z ∈ (randomSelfDual V).support ↔ Z.SelfDual :=
  (Law.mem_support_cond (pr_unif_pos Split.exists_selfDual)).trans (and_iff_right (mem_support_unif Z))

/-- A uniform self-dual code almost never meets a subspace of much less than half the dimension. -/
theorem pr_inf_ne_bot {U : Submodule F V} (small : 2 * finrank F U + 400 ≤ finrank F V) :
    ((randomSelfDual V).pr fun Z => Z ⊓ U ≠ ⊥) ≤ 1 / 2 ^ 1000 := by
  have meets := invariant_randomSelfDual.pr_meets_le (d := finrank F V / 2)
    (fun Z hZ => by have := (mem_support_randomSelfDual.1 hZ).finrank_eq; omega) (by omega) U
  calc _ ≤ _ := (Law.pr_mono _ fun Z ne => by simpa [and_assoc] using (Submodule.ne_bot_iff _).1 ne).trans meets
    _ ≤ 1.1 * 37 ^ (finrank F V / 2 + finrank F U) / 37 ^ (finrank F V / 2 + finrank F U + 200) := by
      gcongr <;> first | omega | norm_num
    _ = 1.1 / 37 ^ 200 := by rw [pow_add _ _ 200, mul_comm, mul_div_mul_left _ _ (by positivity)]
    _ ≤ 1 / (2 ^ 5) ^ 200 := by norm_num
    _ = _ := by rw [← pow_mul]

/-- So, by duality, it meets a large subspace in the least possible dimension. -/
theorem pr_finrank_comap_ne {e : V' →ₗ[F] V} (he : Function.Injective e) {d : ℕ} (large : 200 ≤ d)
    (dim : 2 * finrank F V' = finrank F V + 2 * d) :
    ((randomSelfDual V).pr fun Z => finrank F (Z.comap e) ≠ d) ≤ 1 / 2 ^ 1000 := by
  have range := LinearMap.finrank_range_of_inj he
  have := (LinearMap.range e).finrank_add_finrank_ortho
  refine (Law.pr_mono_support _ fun Z hZ ne bot => ne ?_).trans
    (pr_inf_ne_bot (U := (LinearMap.range e).ortho) (by omega))
  have selfDual := mem_support_randomSelfDual.1 hZ
  have meet := selfDual.finrank_inf (LinearMap.range e)
  have := selfDual.finrank_eq
  rw [bot, finrank_bot] at meet
  rw [finrank_comap, LinearMap.ker_eq_bot.2 he, finrank_bot, inf_comm]
  omega

/-- Removing hyperbolic planes from a uniform self-dual code leaves a uniform self-dual code. -/
theorem IsFrame.map_red [QuadraticSpace F V'] [Split V'] {j : V' × W →ₗ[F] V} (h : IsFrame j) :
    (randomSelfDual V).map (red j) = randomSelfDual V' := by
  refine Invariant.eq (fun g φ => ?_) invariant_randomSelfDual fun X hX Y hY => ?_
  · refine Eq.trans (Law.ex_congr (randomSelfDual V) fun Z => congrArg φ ?_) (invariant_randomSelfDual.ex_comap
      (e := j ∘ₗ g⁻¹.linear.prodMap .id) (h.injective.comp (g⁻¹.injective.prodMap Function.injective_id)) h.injective
      (by simp [h.form_eq]) fun X => φ (X.map (.fst F V' W)))
    ext x
    simp [Orthogonal.mem_smul, mem_red]
  · obtain ⟨Z, hZ, rfl⟩ := Law.mem_support_map.1 hX
    have hX := h.selfDual_red (mem_support_randomSelfDual.1 hZ)
    have hY := mem_support_randomSelfDual.1 hY
    exact exists_smul_eq hX.le hY.le (by have := hX.finrank_eq.trans hY.finrank_eq.symm; omega)

end EKEM
