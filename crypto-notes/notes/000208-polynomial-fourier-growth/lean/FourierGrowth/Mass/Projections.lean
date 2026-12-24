import FourierGrowth.Existence
import FourierGrowth.Modules.Projections
/-!
# The image of a projection represents the right function (Lemma 5.2)

Let `e` be a projection that raises degrees by `d`. Its image `J` in a heart has its phases under control, but it is a
complex, and might represent some other function. The identity e² = e rules this out: going from `J` into `M` and back
is the identity, once degrees are ignored.
-/
namespace FourierGrowth
open CategoryTheory Limits Real Set

/-- The identity e² = e, with `j` cancelled on one side and `p` on the other. -/
theorem Cuts.IsImage.retract {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {Q : Cuts C} {T : C ⥤ C} [T.CommShift ℤ]
    [T.IsTriangulated] {t : T ⟶ 𝟭 C} {α β : ℝ} {M J : C} {e : T.obj M ⟶ M} {p : T.obj M ⟶ J} {j : J ⟶ M}
    (image : Q.IsImage α e p j) (projection : IsProjection t e) (turns : Q.TurnedBy T β)
    (high : Q.above α (T.obj (T.obj M))) (low : Q.atMost (α + β + π) J) : T.map j ≫ p = t.app J := by
  refine sub_eq_zero.1 <| (image.map T turns).cancel_epi low <| image.cancel_mono high ?_
  obtain rfl := image.factors
  simpa [IsProjection, sub_eq_zero] using projection

variable {σ : Parameters} (𝒮 : StabilityConditions σ) {n : ℕ} {d : ℤ} {nonneg : 0 ≤ d}

/-- **Lemma 5.2.** The three objects M(-2d), M(-d) and M have to fit into the heart above α. -/
theorem image_of_projection {M : 𝒟 σ.K n} {α a b : ℝ} {e : (𝒟.twist (-d)).obj M ⟶ M}
    (projection : IsProjection (𝒟.timesT nonneg) e) (hM : (𝒮.P n).within (Icc a b) M) (le : a ≤ b)
    (lower : α < a - 2 * d * σ.ϑ) (upper : b + d * σ.ϑ ≤ α + π) :
    (𝒮.P n).cuts.InHeart α ((𝒟.twist (-d)).obj M) ∧ (𝒮.P n).cuts.InHeart α M ∧
      ∀ (J : 𝒟 σ.K n) (p : _ ⟶ J) (j : J ⟶ M), (𝒮.P n).cuts.IsImage α e p j →
        (𝒮.P n).within (Icc (a - d * σ.ϑ) b) J ∧ r J = rankFunction e.hom := by
  let P := 𝒮.P n
  have turn : 0 ≤ d * σ.ϑ := mul_nonneg (Int.cast_nonneg nonneg) σ.pos.le
  have once := (𝒮.twists n).within (-d) (J := Icc (a - d * σ.ϑ) b) hM fun φ h => by
    push_cast; constructor <;> linarith [h.1, h.2]
  have twice := (𝒮.twists n).within (-d) (J := Ioi α) once fun φ h => mem_Ioi.2 (by push_cast; linarith [h.1])
  refine ⟨P.between_iff.2 (P.within_mono once fun φ h => by constructor <;> linarith [h.1, h.2]),
    P.between_iff.2 (P.within_mono hM fun φ h => by constructor <;> linarith [h.1, h.2]), fun J p j image => ?_⟩
  have phases : P.within (Icc (a - d * σ.ϑ) b) J := P.image_within image (P.within_mono once fun _ h => h.1)
    (P.within_mono hM fun _ h => h.2) (by linarith) (by linarith)
  have retract := image.retract projection ((𝒮.twists n).turns (-d)) twice
    (P.within_mono phases fun φ h => mem_Iic.2 (by push_cast; linarith [h.2]))
  exact ⟨phases, image.factors ▸ r_of_retract retract⟩

/-- There is such an image. -/
theorem exists_image_of_projection {M : 𝒟 σ.K n} {α a b : ℝ} {e : (𝒟.twist (-d)).obj M ⟶ M}
    (projection : IsProjection (𝒟.timesT nonneg) e) (hM : (𝒮.P n).within (Icc a b) M) (le : a ≤ b)
    (lower : α < a - 2 * d * σ.ϑ) (upper : b + d * σ.ϑ ≤ α + π) :
    ∃ (J : 𝒟 σ.K n) (p : _ ⟶ J) (j : J ⟶ M), (𝒮.P n).cuts.IsImage α e p j ∧
      (𝒮.P n).within (Icc (a - d * σ.ϑ) b) J ∧ r J = rankFunction e.hom :=
  have ⟨source, target, every⟩ := image_of_projection 𝒮 projection hM le lower upper
  have ⟨J, p, j, isImage⟩ := (𝒮.P n).cuts.exists_image source target e
  ⟨J, p, j, isImage, every J p j isImage⟩

end FourierGrowth
