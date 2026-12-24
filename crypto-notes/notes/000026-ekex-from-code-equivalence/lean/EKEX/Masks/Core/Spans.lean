import EKEX.Masks.Core.Frames

/-! # Functions that see only part of the frame

Let a function of a code see only its codewords in a space `T`, which leaves the unmarked coordinates free. Average it over the
isometries of the marked coordinates that keep `T`. Given the base, the result depends only on the span of the frame vectors
that the function sees. So the average over all isometries can be taken in steps, from a smaller span to a larger one, and each
step leaves only as much variance as the two spans have correlation. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode
variable {p : ℕ} [Modulus p] {I : Type} [Fintype I] {W T T' V V' Y : Code p I} {H : ℕ} {g : Isom p I} {F : Code p I → ℝ}
  {c l : ℝ} {x x' v v' : I → ZMod p}

/-- `F` depends only on the codewords in `T`. -/
def Sees (T : Code p I) (F : Code p I → ℝ) : Prop := ∀ Y Y' : Code p I, Y ⊓ T = Y' ⊓ T → F Y = F Y'

/-- An isometry of the marked coordinates that keeps `T`. -/
def Keeps (W T : Code p I) (g : Isom p I) : Prop := Fixes W.dual g ∧ g • T = T

theorem exists_keeps : ∃ g : Isom p I, Keeps W T g := ⟨1, fixes_one, one_smul ..⟩

/-- The mean of `F` over these isometries. -/
def partMean (W T : Code p I) (F : Code p I → ℝ) (Y : Code p I) : ℝ := (uniformOn (Keeps W T)).ex fun g => F (g • Y)

theorem ex_keeps {φ : Isom p I → ℝ} (e : ∀ g, Keeps W T g → φ g = c) : (uniformOn (Keeps W T)).ex φ = c :=
  (Law.ex_congr_support _ fun g m => e g ((mem_support_uniformOn exists_keeps).1 m)).trans (Law.ex_const _ c)

theorem partMean_smul (k : Keeps W T g) (F : Code p I → ℝ) (Y : Code p I) : partMean W T F (g • Y) = partMean W T F Y := by
  simp only [partMean, ← mul_smul]
  exact ex_uniformOn_equiv exists_keeps (Equiv.mulRight g) (R := Keeps W T) (fun s => and_congr
    ⟨fun b => by simpa using b.mul k.1.inv, (·.mul k.1)⟩ (by rw [Equiv.coe_mulRight, mul_smul, k.2])) fun s => F (s • Y)

theorem Sees.partMean (sees : Sees T F) : Sees T (partMean W T F) := fun Y Y' e => Law.ex_congr_support _ fun g m =>
  sees _ _ (by rw [← ((mem_support_uniformOn exists_keeps).1 m).2, ← smul_inf, ← smul_inf, e])

theorem average_partMean (F : Code p I → ℝ) : average W.dual (partMean W T F) = average W.dual F := funext fun Y =>
  (Law.ex_comm ..).trans (ex_keeps fun g k => by simpa only [mul_smul, average] using fixing_left k.1 fun s => F (s • Y))

theorem covariance_partMean {μ : Law (Code p I)} (stable : Stable W.dual μ) (T : Code p I) (F : Code p I → ℝ) :
    μ.covariance (partMean W T F) F = μ.variance (partMean W T F) := by
  have key (φ : Code p I → ℝ) (inv : ∀ g, Keeps W T g → ∀ Y, φ (g • Y) = φ Y) :
      (μ.ex fun Y => φ Y * partMean W T F Y) = μ.ex fun Y => φ Y * F Y := by
    simp only [partMean, ← Law.ex_const_mul]
    exact (Law.ex_comm ..).trans (ex_keeps fun g k => by simpa only [inv g k] using stable g k.1 fun Y => φ Y * F Y)
  have mean := key (fun _ => 1) fun _ _ _ => rfl
  simp only [one_mul] at mean
  rw [← Law.covariance_self, Law.covariance_eq, Law.covariance_eq, key _ fun g k => partMean_smul k F, mean]

theorem variance_le_of_covariance {α : Type} {μ : Law α} {φ ψ : α → ℝ} (same : μ.covariance φ ψ = μ.variance φ) (c0 : 0 ≤ c)
    (bound : μ.covariance φ ψ ^ 2 ≤ μ.variance φ * c) : μ.variance φ ≤ c := by
  rcases (μ.variance_nonneg φ).eq_or_lt with zero | pos
  · exact zero.ge.trans c0
  · exact le_of_mul_le_mul_left (by rwa [same, sq] at bound) pos

/-- `φ g` depends only on the span of those frame vectors of `g • Y` that `T` shows. -/
def OfSpan (W Y T : Code p I) (φ : Isom p I → ℝ) : Prop :=
  ∀ g s, Fixes (W ⊔ base W Y) g → Fixes (W ⊔ base W Y) s → s • (Y ⊓ T ⊔ W) = Y ⊓ T ⊔ W → φ (g * s) = φ g

theorem Sees.ofSpan (sees : Sees T F) (r : Regular H W Y) (wide : W.dual ≤ T) :
    OfSpan W Y T fun g => Masks.partMean W T F (g • Y) := fun g s a b e => by
  have a := a.mono le_sup_left
  have o : SelfOrthogonal _ (Y ⊓ T) := ⟨orth_mono r.1.1 inf_le_left, rfl⟩
  obtain ⟨k, c, same⟩ := witt_code (W := W.dual) (X' := s • (Y ⊓ T)) o (selfOrthogonal_smul.2 o)
    (by rw [dual_dual, ← e, smul_sup, b.smul_of_le le_sup_left])
    ((b.smul_of_le (X := Y ⊓ T ⊓ W.dual) ((inf_le_inf_right _ inf_le_left).trans le_sup_right)).symm.trans (by
      rw [smul_inf, smul_dual, b.smul_of_le le_sup_left]))
  have whole : W.dual ⊔ Y ⊓ T = T := by rw [← sup_inf_assoc_of_le _ wide, sup_comm, r.2.sup_dual, top_inf_eq]
  have sT := (b.mono le_sup_left).smul_of_dual_le wide
  have kT : k • T = T := Eq.trans (by
    rw [← whole, smul_sup, smul_sup, same, c.smul_of_le le_rfl, (b.mono le_sup_left).smul_of_dual_le le_rfl]) sT
  refine (sees.partMean _ ((g * k * g⁻¹) • g • Y) ?_).trans (partMean_smul
    ⟨a.smul_of_dual_le le_rfl ▸ c.conj g, by rw [mul_smul, mul_smul, a.inv.smul_of_dual_le wide, kT, a.smul_of_dual_le wide]⟩ F _)
  simpa only [smul_inf, kT, sT, a.smul_of_dual_le wide, mul_smul, inv_smul_smul] using congrArg (g • ·) same.symm

/-- Over the base of `Y`, the isometries of the marked coordinates leave a share `c` of the variance of whatever sees only `T`. -/
def Mixing (H : ℕ) (W Y T : Code p I) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ F, Sees T F →
  (overBase H W (base W Y)).variance (average W.dual F) ≤ c * (overBase H W (base W Y)).variance F

theorem mixing_top : Mixing H W Y ⊤ 1 :=
  ⟨zero_le_one, fun F _ => ((stable_overBase H W Y).variance_average_le F).trans (one_mul _).ge⟩

omit [Fintype I] in
theorem Sees.mono (sees : Sees T F) (le : T ≤ T') : Sees T' F := fun Y Y' e =>
  sees _ _ (by rw [← inf_eq_right.2 le, ← inf_assoc, ← inf_assoc, e])

theorem Mixing.mono (m : Mixing H W Y T' c) (le : T ≤ T') (more : c ≤ l) : Mixing H W Y T l :=
  ⟨m.1.trans more, fun F sees => (m.2 F (sees.mono le)).trans (mul_le_mul_of_nonneg_right more (Law.variance_nonneg ..))⟩

/-- One step, from the span for `T` to the larger span for `T'`. -/
theorem Mixing.step (m : Mixing H W Y T' c) (r : Regular H W Y) (wide : W.dual ≤ T) (le : T ≤ T') (l0 : 0 ≤ l)
    (correlation : ∀ φ ψ, OfSpan W Y T' φ → OfSpan W Y T ψ → (fixing (W ⊔ base W Y)).covariance φ ψ ^ 2 ≤
      (fixing (W ⊔ base W Y)).variance φ * (l * (fixing (W ⊔ base W Y)).variance ψ)) : Mixing H W Y T (c * l) := by
  refine ⟨mul_nonneg m.1 l0, fun F sees => ?_⟩
  have stable := stable_overBase H W Y
  have sees' := (sees.partMean (W := W)).mono le
  have first := variance_le_of_covariance (covariance_partMean stable T F) (Law.variance_nonneg ..) (Law.covariance_sq_le ..)
  have second := variance_le_of_covariance (covariance_partMean stable T' (partMean W T F))
    (mul_nonneg l0 ((overBase H W (base W Y)).variance_nonneg (partMean W T F)))
    (by rw [← r.orbit]; exact correlation _ _ (sees'.ofSpan r (wide.trans le)) (sees.ofSpan r wide))
  have third := m.2 _ (sees'.partMean (W := W))
  rw [average_partMean, average_partMean] at third
  rw [mul_assoc]
  exact third.trans (mul_le_mul_of_nonneg_left (second.trans (mul_le_mul_of_nonneg_left first l0)) m.1)

/-! ## The span itself -/

/-- The base, and the frame vectors that belong to the part `V` of the marked space. -/
def frameSpan (W Y V : Code p I) : Code p I := (Y ⊔ V) ⊓ W.dual

theorem mem_frameSpan : x ∈ frameSpan W Y V ↔ x ∈ W.dual ∧ ∃ v ∈ V, x + v ∈ Y :=
  ⟨fun m => let ⟨y, my, v, mv, e⟩ := Submodule.mem_sup.1 m.1; ⟨m.2, -v, neg_mem mv, by simpa [← e] using my⟩,
    fun ⟨m, _, mv, my⟩ => ⟨(Submodule.add_mem_iff_left _ (Submodule.mem_sup_right mv)).1 (Submodule.mem_sup_left my), m⟩⟩

theorem base_le_frameSpan : base W Y ≤ frameSpan W Y V := inf_le_inf_right _ le_sup_left

theorem frameSpan_sup (le : V ≤ W) : Y ⊓ (V ⊔ W.dual) ⊔ W = frameSpan W Y V ⊔ W := by
  have a : Y ⊓ (V ⊔ W.dual) ⊔ V = frameSpan W Y V ⊔ V := by
    rw [frameSpan, inf_sup_assoc_of_le _ (le_sup_right : V ≤ Y ⊔ V), sup_comm, ← sup_inf_assoc_of_le _ le_sup_left, sup_comm V,
      sup_comm V]
  simpa only [sup_assoc, sup_eq_right.2 le] using congrArg (· ⊔ W) a

namespace Regular
variable (r : Regular H W Y)
include r

theorem exists_frame_vector (v : I → ZMod p) : ∃ x ∈ W.dual, x + v ∈ Y :=
  let ⟨y, my, z, mz, e⟩ := Submodule.mem_sup.1 (r.2.sup_dual.ge (Submodule.mem_top (x := v)))
  ⟨-z, neg_mem mz, by simpa [← e] using my⟩

theorem frame_dot (mx : x ∈ W.dual) (mx' : x' ∈ W.dual) (mv : v ∈ W) (mv' : v' ∈ W) (m : x + v ∈ Y) (m' : x' + v' ∈ Y) :
    x ⬝ᵥ x' = -(v ⬝ᵥ v') := by
  have := r.1.1 m' _ m
  simp only [add_dotProduct, dotProduct_add, mx' v mv, dual_dot mx mv'] at this
  linear_combination this

theorem dim_frameSpan (le : V ≤ W) : (frameSpan W Y V).dim + W.dim = H + V.dim := by
  have d : Detects (Y ⊔ V) W := detects_iff.2 fun w m k => detects_iff.1 r.2 w m (dual_le_dual le_sup_left k)
  rw [frameSpan, d.dim_inf, ← r.1.2, ← dim_sup, show Y ⊓ V = ⊥ from
    bot_unique fun x m => (Submodule.mem_bot _).2 (detects_iff.1 r.2 x (le m.2) (r.1.1 m.1)), dim_bot, add_zero]

theorem base_le_dual : base W Y ≤ dual (Y ⊔ W) := by rw [dual_sup]; exact inf_le_inf_right _ r.1.1

theorem base_le_dual_frameSpan (le : V ≤ W) : base W Y ≤ (frameSpan W Y V).dual :=
  r.base_le_dual.trans (dual_le_dual (inf_le_left.trans (sup_le_sup_left le Y)))

end Regular
end EKEX.Masks
