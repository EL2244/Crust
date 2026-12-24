import RealLDC.Shrinking.Forms

/-!
# Nearly orthogonal components cannot cancel (Section 8)

This step takes place at one edge. Shrinking becomes a projection in a larger space, which has a fresh copy of `𝔽ᵏ` for
each set `L` of queries. The direction `S L *ᵥ x` of `L` is tilted by giving it the entry `(S L)^{1/2} x` in that copy.

A family `u` of vectors, one for each `L`, stands here for the sum over `L` of the tilted directions `S L *ᵥ u L`. The inner
products of these sums can be written without square roots. They make up the paper's space `𝒢_all`, apart from the kernel of
each `S L` in its own copy, which is orthogonal to everything that we use.
-/

noncomputable section

namespace RealLDC

open Finset Matrix
open RCLike (re)
open scoped ComplexOrder MatrixOrder

variable {𝔽 ι : Type} [RCLike 𝔽] {k q : ℕ} {S : Finset (Fin q) → Mat 𝔽 k} {I J L : Finset (Fin q)}

/-! ## The larger space -/

/-- The part of `u` that lies in the original space. -/
def shadow (S : Finset (Fin q) → Mat 𝔽 k) (u : Finset (Fin q) → Fin k → 𝔽) : Fin k → 𝔽 := ∑ L, S L *ᵥ u L

/-- The real inner product of the larger space: that of the shadows, plus those in the fresh copies. -/
def tiltedInner (S : Finset (Fin q) → Mat 𝔽 k) (u w : Finset (Fin q) → Fin k → 𝔽) : ℝ :=
  re (star (shadow S u) ⬝ᵥ shadow S w + ∑ L, star (S L *ᵥ u L) ⬝ᵥ w L)

private theorem re_dotProduct_comm (x y : Fin k → 𝔽) : re (star x ⬝ᵥ y) = re (star y ⬝ᵥ x) := by
  rw [star_dotProduct, RCLike.star_def, RCLike.conj_re]

theorem shadow_sum [Fintype ι] (u : ι → Finset (Fin q) → Fin k → 𝔽) : shadow S (∑ i, u i) = ∑ i, shadow S (u i) := by
  simp only [shadow, Finset.sum_apply, mulVec_sum]
  exact sum_comm

theorem tiltedInner_eq (u w : Finset (Fin q) → Fin k → 𝔽) :
    tiltedInner S u w = re (∑ L, star (S L *ᵥ u L) ⬝ᵥ (shadow S w + w L)) := by
  simp only [dotProduct_add, sum_add_distrib, ← sum_dotProduct, ← star_sum, tiltedInner, shadow]

theorem tiltedInner_sum [Fintype ι] (u : Finset (Fin q) → Fin k → 𝔽) (w : ι → Finset (Fin q) → Fin k → 𝔽) :
    tiltedInner S u (∑ i, w i) = ∑ i, tiltedInner S u (w i) := by
  simp only [tiltedInner_eq, shadow_sum, Finset.sum_apply, ← sum_add_distrib, dotProduct_sum, map_sum]
  exact sum_comm

/-! ## The components -/

/-- The projection of `x` onto the component of `I`, which is the part of the directions of `I` that is orthogonal to the
directions of all sets above `I`. -/
def component (S : Finset (Fin q) → Mat 𝔽 k) (I : Finset (Fin q)) (x : Fin k → 𝔽) (L : Finset (Fin q)) : Fin k → 𝔽 :=
  (if L = I then (T S I)⁻¹ *ᵥ x else 0) - if I ⊂ L then Y S I *ᵥ x else 0

/-- The correlation between the components of two incomparable sets, as in (8.1). -/
def overlap (S : Finset (Fin q) → Mat 𝔽 k) (I J : Finset (Fin q)) : ℝ :=
  if I ⊆ J ∨ J ⊆ I then 0 else tr (Y S I * T S (I ∪ J) * Y S J * T S (I ∪ J))

theorem component_self (x : Fin k → 𝔽) : component S I x I = (T S I)⁻¹ *ᵥ x := by
  simp [component, Finset.ssubset_iff_subset_ne]

theorem component_above (h : I ⊆ L) (ne : L ≠ I) (x : Fin k → 𝔽) : component S I x L = -(Y S I *ᵥ x) := by
  simp [component, Finset.ssubset_iff_subset_ne, h, ne, ne.symm]

theorem component_eq_zero (h : ¬I ⊆ L) (x : Fin k → 𝔽) : component S I x L = 0 := by
  have ne : L ≠ I := fun e => h (e ▸ Subset.rfl)
  simp [component, Finset.ssubset_iff_subset_ne, h, ne]

variable (hS : ∀ I, (S I).PosSemidef)
include hS

theorem tiltedInner_comm (u w : Finset (Fin q) → Fin k → 𝔽) : tiltedInner S u w = tiltedInner S w u := by
  simp only [tiltedInner, map_add, map_sum, re_dotProduct_comm (shadow S u)]
  exact congrArg _ (sum_congr rfl fun L _ => by rw [re_dotProduct_comm, (hS L).isHermitian.star_mulVec_dotProduct])

/-- Back in the original space, the projection onto the component of `I` is `Y S I`. -/
theorem shadow_component (I) (x : Fin k → 𝔽) : shadow S (component S I x) = Y S I *ᵥ x := by
  simp only [shadow, component, mulVec_sub, fun L => apply_ite (mulVec (S L)), mulVec_zero, sum_sub_distrib, sum_ite_eq',
    mem_univ, ite_true]
  rw [← sum_filter, ← sum_mulVec, mulVec_mulVec, ← B_mul_Y hS, ← mulVec_mulVec, B, add_mulVec, one_mulVec,
    add_sub_cancel_right]

/-- The component of `I` is orthogonal to the directions of the sets above `I`. So if `u` is made of those and the directions
of `I` itself, then only `u I` counts. -/
theorem tiltedInner_component {u : Finset (Fin q) → Fin k → 𝔽} (hu : ∀ L, ¬I ⊆ L → u L = 0) (x : Fin k → 𝔽) :
    tiltedInner S u (component S I x) = re (star (S I *ᵥ u I) ⬝ᵥ (B S I)⁻¹ *ᵥ x) := by
  rw [tiltedInner_eq, shadow_component hS, Fintype.sum_eq_single I, component_self, ← add_mulVec, Y, sub_add_cancel]
  intro L ne
  by_cases h : I ⊆ L
  · simp [component_above h ne]
  · simp [hu L h]

theorem tiltedInner_component_self (I) (x : Fin k → 𝔽) :
    tiltedInner S (component S I x) (component S I x) = quad (Y S I) x := by
  rw [tiltedInner_component hS fun L h => component_eq_zero h x, component_self, mulVec_mulVec, ← B_mul_Y hS,
    ← mulVec_mulVec, (posDef_B hS I).isHermitian.star_mulVec_dotProduct, mulVec_mulVec,
    mul_nonsing_inv _ (posDef_B hS I).isUnit_det, one_mulVec, re_dotProduct_comm, quad]

/-- The components of comparable sets are orthogonal. -/
theorem tiltedInner_comparable (h : I ⊆ J) (ne : I ≠ J) (x y : Fin k → 𝔽) :
    tiltedInner S (component S J y) (component S I x) = 0 := by
  rw [tiltedInner_component hS fun L hL => component_eq_zero (mt h.trans hL) y,
    component_eq_zero (mt (Subset.antisymm h) ne)]
  simp

/-- The components of incomparable sets share only the original space and the copies of the sets above both. -/
theorem tiltedInner_incomparable (h : ¬I ⊆ J) (h' : ¬J ⊆ I) (x y : Fin k → 𝔽) :
    tiltedInner S (component S I x) (component S J y) = re (star (Y S I *ᵥ x) ⬝ᵥ T S (I ∪ J) *ᵥ Y S J *ᵥ y) := by
  rw [tiltedInner, shadow_component hS, shadow_component hS, T_eq, add_mulVec, one_mulVec, sum_mulVec, dotProduct_add,
    dotProduct_sum, sum_filter]
  refine congrArg re (congrArg _ (sum_congr rfl fun L _ => ?_))
  split_ifs with hL <;> rw [union_subset_iff] at hL
  · rw [component_above hL.1 fun e => h' (e ▸ hL.2), component_above hL.2 fun e => h (e ▸ hL.1),
      (hS L).isHermitian.star_mulVec_dotProduct, mulVec_neg, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  · rcases not_and_or.1 hL with hL | hL <;> simp [component_eq_zero hL]

theorem overlap_nonneg (I J) : 0 ≤ overlap S I J := by
  unfold overlap
  split_ifs
  · rfl
  · simpa only [(posDef_T hS _).isHermitian.eq, Matrix.mul_assoc] using
      tr_mul_nonneg (posSemidef_Y hS I) ((posSemidef_Y hS J).mul_mul_conjTranspose_same (T S (I ∪ J)))

/-- The overlap bounds the squared cosine of any angle between two different components. -/
theorem tiltedInner_sq_le (ne : I ≠ J) (x y : Fin k → 𝔽) :
    tiltedInner S (component S I x) (component S J y) ^ 2 ≤ overlap S I J * (quad (Y S I) x * quad (Y S J) y) := by
  by_cases h : I ⊆ J
  · rw [tiltedInner_comm hS, tiltedInner_comparable hS h ne]; simp [overlap, h]
  by_cases h' : J ⊆ I
  · rw [tiltedInner_comparable hS h' ne.symm]; simp [overlap, h']
  rw [tiltedInner_incomparable hS h h', overlap, ite_eq_right (not_or.2 ⟨h, h'⟩)]
  exact re_sq_le_tr_mul (posSemidef_Y hS I) (posSemidef_Y hS J) (posDef_T hS _).isHermitian x y

/-- The components together span all the tilted directions. The equations for the `x I` are triangular. -/
theorem exists_eq_sum_component (u : Finset (Fin q) → Fin k → 𝔽) :
    ∃ x : Finset (Fin q) → Fin k → 𝔽, u = ∑ I, component S I (x I) := by
  let x : Finset (Fin q) → Fin k → 𝔽 :=
    Finset.strongInduction fun L x => T S L *ᵥ (u L + ∑ I, if h : I ⊂ L then Y S I *ᵥ x I h else 0)
  have hx (L) : x L = T S L *ᵥ (u L + ∑ I, if I ⊂ L then Y S I *ᵥ x I else 0) := Finset.strongInduction_eq _ L
  refine ⟨x, funext fun L => ?_⟩
  rw [Finset.sum_apply]
  simp only [component, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [hx L, mulVec_mulVec, nonsing_inv_mul _ (posDef_T hS L).isUnit_det, one_mulVec, add_sub_cancel_right]

/-- **Pythagoras' theorem** holds up to a factor of two for nearly orthogonal components. -/
theorem pythagoras (small : ∑ I, ∑ J, overlap S I J ≤ 1 / 4) (x : Finset (Fin q) → Fin k → 𝔽) :
    ∑ I, quad (Y S I) (x I) ≤ 2 * tiltedInner S (∑ I, component S I (x I)) (∑ I, component S I (x I)) := by
  let a (I) := quad (Y S I) (x I)
  let cross (I J) := tiltedInner S (component S I (x I)) (component S J (x J)) - if I = J then a I else 0
  have ha (I) : 0 ≤ a I := quad_nonneg (posSemidef_Y hS I) _
  have expand : tiltedInner S (∑ I, component S I (x I)) (∑ I, component S I (x I)) = ∑ I, a I + ∑ I, ∑ J, cross I J := by
    rw [tiltedInner_sum]
    simp only [tiltedInner_comm hS (∑ I, component S I (x I))]
    simp [cross, tiltedInner_sum]
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (_ × _)) (r := fun p => cross p.1 p.2)
    (fun p _ => overlap_nonneg hS p.1 p.2) (fun p _ => mul_nonneg (ha p.1) (ha p.2)) fun ⟨I, J⟩ _ => by
      by_cases h : I = J
      · simp [cross, a, h, tiltedInner_component_self hS, overlap]
      · simpa only [cross, ite_eq_right h, sub_zero] using tiltedInner_sq_le hS h (x I) (x J)
  simp only [Fintype.sum_prod_type, ← sum_mul_sum] at cs
  have total : 0 ≤ ∑ I, a I := sum_nonneg fun I _ => ha I
  have half := abs_le_of_sq_le_sq' (b := (∑ I, a I) / 2)
    ((cs.trans (mul_le_mul_of_nonneg_right small (mul_self_nonneg _))).trans_eq (by ring)) (by linarith)
  change ∑ I, a I ≤ _
  linarith [half.1]

/-- **Lemma 8.1.** The left side measures how much of a vector lies in the sum of the components. If they are nearly
orthogonal, it is at most twice the total of the amounts in each. -/
theorem one_sub_inv_le_sum_Y (small : ∑ I, ∑ J, overlap S I J ≤ 1 / 4) :
    1 - (1 + ∑ I, S I)⁻¹ ≤ (2 : ℝ) • ∑ I, Y S I := by
  have all : (1 + ∑ I, S I).PosDef := PosDef.one.add_posSemidef (posSemidef_sum _ fun I _ => hS I)
  have hY : (∑ I, Y S I).PosSemidef := posSemidef_sum _ fun I _ => posSemidef_Y hS I
  refine le_of_quad_le (isHermitian_one.sub all.inv.isHermitian) (hY.isHermitian.real_smul 2) fun h => ?_
  -- Project `h` onto the sum of the components, and split the projection `u` among them.
  let u (_ : Finset (Fin q)) := (1 + ∑ I, S I)⁻¹ *ᵥ h
  have normal (L) : shadow S u + u L = h := by
    rw [shadow, ← sum_mulVec, ← one_mulVec (u L), ← add_mulVec, add_comm, mulVec_mulVec, mul_nonsing_inv _ all.isUnit_det,
      one_mulVec]
  have amount : quad (1 - (1 + ∑ I, S I)⁻¹) h = re (star h ⬝ᵥ shadow S u) := by
    rw [quad, sub_mulVec, one_mulVec, eq_sub_of_add_eq (normal ∅)]
  have length : tiltedInner S u u = re (star h ⬝ᵥ shadow S u) := by
    simp only [tiltedInner_eq, normal]
    rw [← sum_dotProduct, ← star_sum, re_dotProduct_comm, shadow]
  obtain ⟨x, split⟩ := exists_eq_sum_component hS u
  have parts := pythagoras hS small x
  have cs := sum_re_sq_le (posSemidef_Y hS) h x
  simp only [← shadow_component hS, ← shadow_sum, ← split, length] at cs parts
  rw [amount, quad_smul]
  nlinarith only [cs.trans (mul_le_mul_of_nonneg_left parts (quad_nonneg hY h)), quad_nonneg hY h]

end RealLDC
