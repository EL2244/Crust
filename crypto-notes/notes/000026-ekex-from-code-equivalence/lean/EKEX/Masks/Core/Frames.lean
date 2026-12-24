import EKEX.Geometry.Resampling

/-! # The codes with a given shortening

Let `W` be the space of the marked coordinates. A code is determined by its base, the codewords that vanish on `W`, and a frame.
The codes with one base form an orbit of the isometries that fix `W` and the base. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {W X Y U U' : Code p I} {H j D : ℕ} {g : Isom p I}

/-- The codewords that vanish on the marked coordinates. -/
def base (W Y : Code p I) : Code p I := Y ⊓ W.dual

/-- A self-orthogonal code that takes all values on the marked coordinates. Nearly all do. -/
def Regular (H : ℕ) (W Y : Code p I) : Prop := SelfOrthogonal H Y ∧ Detects Y W

/-- The code with the base `X` and a uniform frame. -/
def overBase (H : ℕ) (W X : Code p I) : Law (Code p I) := uniformOn fun Y => Regular H W Y ∧ base W Y = X

/-- For each base, averaging over the isometries of the marked coordinates leaves at most a share `l` of the variance of any
function of `Δ`. -/
def Mixes (H : ℕ) (W : Code p I) (Δ : Code p I → ℝ) (l : ℝ) : Prop :=
  ∀ Y, Regular H W Y → ∀ χ : ℝ → ℝ, (overBase H W (base W Y)).variance (average W.dual fun Y => χ (Δ Y)) ≤
    l * (overBase H W (base W Y)).variance fun Y => χ (Δ Y)

theorem base_smul (keeps : g • W = W) : base W (g • Y) = g • base W Y := by rw [base, base, smul_inf, smul_dual, keeps]

theorem regular_smul (keeps : g • W = W) : Regular H W (g • Y) ↔ Regular H W Y :=
  and_congr selfOrthogonal_smul <| by
    rw [Detects, Detects, ← smul_left_cancel_iff g (x := W ⊓ Y.dual), smul_inf, smul_dual, keeps,
      (fixes_bot g).smul_of_le le_rfl]

theorem base_turn (a : Fixes W.dual g) : base W (g • Y) = base W Y := by
  rw [base_smul (a.smul_of_dual_le (dual_dual W).le), a.smul_of_le (X := base W Y) inf_le_right]

/-- Uniform distributions on codes move along with an isometry, even if they are degenerate. -/
theorem map_smul_uniformOn (g : Isom p I) {P Q : Code p I → Prop} (same : ∀ Y, Q (g • Y) ↔ P Y) :
    (uniformOn P).map (g • ·) = uniformOn Q := by
  by_cases ex : ∃ Y, P Y
  · exact map_uniformOn_equiv ex ⟨(g • ·), (g⁻¹ • ·), inv_smul_smul g, smul_inv_smul g⟩ same
  · rw [uniformOn_of_not ex, uniformOn_of_not fun ⟨Y, h⟩ => ex ⟨g⁻¹ • Y, (same _).1 (by rwa [smul_inv_smul])⟩, Law.map_pure]
    exact congrArg _ ((fixes_bot g).smul_of_le le_rfl)

theorem overBase_smul (keeps : g • W = W) : (overBase H W X).map (g • ·) = overBase H W (g • X) :=
  map_smul_uniformOn g fun Y => by rw [regular_smul keeps, base_smul keeps, smul_left_cancel_iff]

theorem stable_overBase (H : ℕ) (W Y : Code p I) : Stable W.dual (overBase H W (base W Y)) := fun g a f => by
  have := overBase_smul (H := H) (X := base W Y) (a.smul_of_dual_le (dual_dual W).le)
  rw [a.smul_of_le (show base W Y ≤ _ from inf_le_right)] at this
  exact congrArg (·.ex f) this

theorem Regular.inf_dual (r : Regular H W Y) : (W ⊔ base W Y) ⊓ Y.dual = base W Y := by
  rw [sup_comm, sup_inf_assoc_of_le _ (show base W Y ≤ _ from inf_le_left.trans r.1.1), show W ⊓ Y.dual = ⊥ from r.2,
    sup_bot_eq]

theorem Regular.orbit (r : Regular H W Y) : (fixing (W ⊔ base W Y)).map (· • Y) = overBase H W (base W Y) := by
  have above {Y} (r : Regular H W Y) : Y ⊔ dual (W ⊔ base W Y) = dual (base W Y) := by
    conv_rhs => rw [← r.inf_dual]
    rw [dual_inf, dual_dual, sup_comm]
  have below {Y} (r : Regular H W Y) : Y ⊓ (W ⊔ base W Y) = base W Y :=
    le_antisymm (le_trans (le_inf inf_le_right (inf_le_left.trans r.1.1)) r.inf_dual.le) (le_inf inf_le_left le_sup_right)
  refine fixing_orbit fun Y' => ⟨fun ⟨r', e⟩ => witt_code r.1 r'.1 ?_ ?_, ?_⟩
  · rw [above r, ← e, above r']
  · rw [below r, ← e, below r']
  · rintro ⟨g, a, rfl⟩
    have keeps : g • W = W := a.smul_of_le le_sup_left
    exact ⟨(regular_smul keeps).2 r, by rw [base_smul keeps, a.smul_of_le le_sup_right]⟩

/-- Dimensions can also be forgotten modulo a part `X` of the radical that stays fixed. -/
theorem covariance_sq_le_modulo (F : Forgets W U U' j D) (inside : X ≤ U) (orth : X ≤ U'.dual) (deep : 9 ≤ j + 2 * D)
    {φ ψ : Isom p I → ℝ} (small : ∀ g s, Fixes (W ⊔ X) g → Fixes (W ⊔ U) s → φ (g * s) = φ g)
    (symm : ∀ g s, Fixes (W ⊔ X) g → Fixes (W ⊔ X) s → s • U' = U' → ψ (g * s) = ψ g) :
    (fixing (W ⊔ X)).covariance φ ψ ^ 2 ≤
      (fixing (W ⊔ X)).variance φ * (forgetting p j D * (fixing (W ⊔ X)).variance ψ) := by
  obtain ⟨Z, compl⟩ := Submodule.exists_isCompl X
  have split {V : Code p I} (le : X ≤ V) : X ⊔ Z ⊓ V = V := by rw [← sup_inf_assoc_of_le _ le, compl.sup_eq_top, top_inf_eq]
  have size {V : Code p I} (le : X ≤ V) : V.dim = X.dim + dim (Z ⊓ V) := by
    rw [← dim_sup, split le, ← inf_assoc, compl.inf_eq_bot, bot_inf_eq, dim_bot, add_zero]
  have whole : W ⊔ X ⊔ Z ⊓ U = W ⊔ U := by rw [sup_assoc, split inside]
  have inside' := inside.trans F.le
  have F' : Forgets (W ⊔ X) (Z ⊓ U) (Z ⊓ U') j D := by
    refine ⟨?_, ?_, inf_le_inf_left _ F.le, ?_, ?_, F.two, whole ▸ F.room, by omega⟩
    · rw [dual_sup]; exact inf_le_right.trans (le_inf F.orth (le_dual_comm.1 orth))
    · rw [disjoint_iff, inf_comm Z, ← inf_assoc, sup_comm, sup_inf_assoc_of_le _ inside', F.apart.eq_bot, sup_bot_eq,
        compl.inf_eq_bot]
    · have wider : U'.dual ≤ Z ⊓ U ⊔ dual (Z ⊓ U') := (dual_le_dual inf_le_right).trans le_sup_right
      exact inf_le_right.trans (F.radical.trans (sup_le ((split inside).ge.trans (sup_le (orth.trans wider) le_sup_left)) wider))
    · have := size inside; have := size inside'; have := F.dim; omega
  refine F'.covariance_sq_le (fun g s a b => small g s a (whole ▸ b)) fun g s a b e => symm g s a b ?_
  rw [← split inside', smul_sup, e, b.smul_of_le le_sup_right]

/-- In a self-dual code the isometries of the marked coordinates reach every frame. -/
theorem mixes_of_selfDual (half : 2 * H = Fintype.card I) (Δ : Code p I → ℝ) : Mixes H W Δ 0 := by
  intro Y r χ
  have above {Y} (r : Regular H W Y) : Y ⊔ W.dual.dual = dual (base W Y) := by
    rw [base, dual_inf, ← eq_of_dim_le r.1.1 (by have := dim_add_dim_dual Y; have := r.1.2; omega)]
  have constant : ∀ Y' ∈ (overBase H W (base W Y)).support,
      average W.dual (fun Y => χ (Δ Y)) Y' = average W.dual (fun Y => χ (Δ Y)) Y := fun Y' m => by
    obtain ⟨r', e⟩ := (mem_support_uniformOn ⟨Y, r, rfl⟩).1 m
    obtain ⟨g, a, rfl⟩ := witt_code (W := W.dual) r.1 r'.1 (by rw [above r, above r', e]) e.symm
    exact invariant_average _ _ g a Y
  rw [zero_mul, Law.variance, Law.ex_congr_support _ constant, Law.ex_const]
  exact Law.ex_le_const_support _ fun Y' m => by simp [constant Y' m]

end EKEX.Masks
