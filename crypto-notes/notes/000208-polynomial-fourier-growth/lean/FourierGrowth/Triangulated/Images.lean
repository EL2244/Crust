import FourierGrowth.Triangulated.TStructures
/-!
# Images in a heart (Lemma 3.4)

The objects whose phases lie within a half turn resemble vector spaces: a map between two of them has a kernel, an
image and a cokernel among these objects.
-/
namespace FourierGrowth.Cuts
open CategoryTheory Limits Real

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (Q : Cuts C) {α β : ℝ} {M M' M'' J J' T : C}

/-- `E` lies in the heart of the cut at `α`: its phases are in (α, α + π]. -/
abbrev InHeart (α : ℝ) (E : C) : Prop := Q.Between α (α + π) E

/-- The factorization M → J → M' of `f` makes `J` an image of `f` in the heart at `α`. -/
structure IsImage (α : ℝ) (f : M ⟶ M') (p : M ⟶ J) (j : J ⟶ M') : Prop where
  factors : p ≫ j = f
  inHeart : Q.InHeart α J
  kernel : ∃ (N : C) (k : N ⟶ M), IsTriangle k p ∧ Q.InHeart α N
  cokernel : ∃ (W : C) (c : M' ⟶ W), IsTriangle j c ∧ Q.InHeart α W

/-- **Lemma 3.4 (a).** Images exist. The kernel and the cokernel are the two truncations of the cocone. -/
theorem exists_image [IsTriangulated C] (hM : Q.InHeart α M) (hM' : Q.InHeart α M') (f : M ⟶ M') :
    ∃ (J : C) (p : M ⟶ J) (j : J ⟶ M'), Q.IsImage α f p j := by
  obtain ⟨K, k, tK⟩ := exists_cocone f
  obtain ⟨N, W, ⟨n, _, tN⟩, hN, hW⟩ := (Q.cut α).truncate K
  obtain ⟨J, p, tJ⟩ := exists_cone (n ≫ k)
  obtain ⟨_, j, tW, factors⟩ := tN.octahedron tJ tK
  obtain ⟨c, tc⟩ := tW.rotate
  have W_low : Q.atMost (α + π) W := Q.atMost_mono hW (by linarith [pi_pos])
  have K_low := (Q.cut _).cocone_low tK.isExtension hM.atMost hM'.atMost
  have J_high := (Q.cut α).cone_high tJ.isExtension hN hM.above
  exact ⟨J, p, j, factors, ⟨J_high, ExtClosed.extension _ tW.isExtension W_low hM'.atMost⟩,
    ⟨N, _, tJ, hN, (Q.cut _).cocone_low tN.isExtension K_low W_low⟩,
    ⟨_, c, tc, (Q.cut α).cone_high tc.isExtension J_high hM'.above, Q.shift_atMost hW⟩⟩

namespace IsImage
variable {Q} {f : M ⟶ M'} {p : M ⟶ J} {j : J ⟶ M'} (image : Q.IsImage α f p j)
include image

/-- **Lemma 3.4 (b).** The map onto the image is an epimorphism. -/
theorem cancel_epi (hT : Q.atMost (α + π) T) {g : J ⟶ T} (h : p ≫ g = 0) : g = 0 := by
  obtain ⟨N, _, t, hN⟩ := image.kernel
  exact t.cancel_epi ((Q.cut _).orthogonal (Q.shift_above hN.above) hT) h

/-- **Lemma 3.4 (b).** The map out of the image is a monomorphism. -/
theorem cancel_mono (hT : Q.above α T) {g : T ⟶ J} (h : g ≫ j = 0) : g = 0 := by
  obtain ⟨W, _, t, hW⟩ := image.cokernel
  exact t.cancel_mono ((Q.cut _).orthogonal (Q.shift_above hT) hW.atMost) h

/-- The phases of the image are no higher than those of the target. -/
theorem atMost {b : ℝ} (hM' : Q.atMost b M') (le : α ≤ b) : Q.atMost b J := by
  obtain ⟨W, _, t, hW⟩ := image.cokernel
  exact Q.cocone_atMost t.isExtension hM' hW.atMost (by linarith)

/-- A functor that turns all phases carries an image to an image in the turned heart. -/
theorem map (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated] (turns : Q.TurnedBy F β) :
    Q.IsImage (α + β) (F.map f) (F.map p) (F.map j) :=
  have heart {E} (hE : Q.InHeart α E) : Q.InHeart (α + β) (F.obj E) :=
    ⟨turns.above.2 hE.above, add_right_comm α π β ▸ turns.atMost.2 hE.atMost⟩
  let ⟨_, _, tN, hN⟩ := image.kernel
  let ⟨_, _, tW, hW⟩ := image.cokernel
  ⟨by rw [← F.map_comp, image.factors], heart image.inHeart, ⟨_, _, tN.map F, heart hN⟩, _, _, tW.map F, heart hW⟩

/-- **Lemma 3.4 (c).** If two maps compose to zero, then the object between them is built from their two images and
one more object `G` of the heart, the cohomology. -/
theorem exists_cohomology [IsTriangulated C] {f' : M' ⟶ M''} {p' : M' ⟶ J'} {j' : J' ⟶ M''}
    (image' : Q.IsImage α f' p' j') (hM'' : Q.InHeart α M'') (zero : f ≫ f' = 0) :
    ∃ G W, IsExtension J M' W ∧ IsExtension G W J' ∧ Q.InHeart α G := by
  obtain ⟨W, _, tW, hW⟩ := image.cokernel
  obtain ⟨N, k, tN, hN⟩ := image'.kernel
  rw [← image.factors, ← image'.factors, Category.assoc, ← Category.assoc j] at zero
  obtain ⟨v, hv⟩ := tN.lift j (image'.cancel_mono image.inHeart.above (image.cancel_epi hM''.atMost zero))
  obtain ⟨G, _, tG⟩ := exists_cone v
  obtain ⟨_, _, t, -⟩ := tG.octahedron (hv ▸ tW) tN
  exact ⟨G, W, tW.isExtension, t.isExtension, (Q.cut α).cone_high tG.isExtension image.inHeart.above hN.above,
    (Q.cut _).cocone_low t.isExtension hW.atMost image'.inHeart.atMost⟩

end IsImage

end FourierGrowth.Cuts
