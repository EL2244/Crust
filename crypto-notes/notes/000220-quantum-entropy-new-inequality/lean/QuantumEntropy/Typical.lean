import QuantumEntropy.Systems.Allows
import QuantumEntropy.Systems.Products

/-!
# Typical projectors, flattening and ties (Section 4.3)

What the proof uses about many repetitions of a state is that every set of systems has a typical projector. Here that property is
a hypothesis, so the number of repetitions does not appear: `S` stands for N times the entropy, and `δ` for the paper's Nδ.
The hypothesis is proved in `Repetition`.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
variable {α : Type} [Fintype α] [DecidableEq α] {d : α → Type} [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)] [∀ a, Nonempty (d a)]
variable {Ω φ : Ket (Config d)} {J : Finset α} {P : Op (Config d)} {S : Finset α → ℝ} {k δ e : ℝ}

/-- `P` behaves as the spectral projector of the marginal Ω_J for the eigenvalues between 2^(−k−δ) and 2^(−k+δ), and it moves `Ω`
by at most `e`. -/
structure IsTypical (Ω : Ket (Config d)) (J : Finset α) (P : Op (Config d)) (k δ e : ℝ) : Prop where
  actsOn : ActsOn P J
  isProjection : IsStarProjection P
  near : ‖P *ᵥ Ω - Ω‖₂ ≤ e
  conj_le : P * reduced Ω J * Pᴴ ≤ reduced Ω J
  upper : P * reduced Ω J * Pᴴ ≤ (2 ^ (-(k - δ)) : ℝ) • 1
  lower : P * Pᴴ ≤ (2 ^ (k + δ) : ℝ) • reduced Ω J

/-- `Ω` is a unit vector, and every set `J` has a typical projector for the entropy `S J`. -/
structure HasTypicalProjectors (Ω : Ket (Config d)) (S : Finset α → ℝ) (δ e : ℝ) : Prop where
  unit : IsState Ω
  typical : ∀ J, ∃ P, IsTypical Ω J P (S J) δ e

namespace IsTypical
variable (h : IsTypical Ω J P k δ e)
include h

theorem gentle : Gentle Ω P e := ⟨h.isProjection.opNorm_le_one, h.near⟩

/-- The rank is at most 2^(k+δ). -/
theorem allows (unit : IsState Ω) : Allows P J (k + δ) := by
  have total : MinEntropyGE Ω ∅ 0 := by
    simpa [MinEntropyGE, unit.norm₂_eq] using pow_le_pow_left₀ maxSchmidt_nonneg (maxSchmidt_le_norm Ω ∅) 2
  rw [minEntropyGE_iff_reduced_le, reduced_eq_traceOut (empty_subset J), sdiff_empty, neg_zero, Real.rpow_zero, one_smul] at total
  exact (traceOut_mono h.lower).trans ((traceOut_smul _ _).trans_le (smul_le_smul_of_nonneg_left total (two_rpow_pos _).le))

theorem minEntropyGE (below : reduced φ J ≤ reduced Ω J) : MinEntropyGE (P *ᵥ φ) J (k - δ) := by
  rw [minEntropyGE_iff_reduced_le, h.actsOn.reduced_mulVec]
  exact (mul_mul_conjTranspose_le below P).trans h.upper

/-- The projector keeps a marginal below that of `Ω`, on `J` and on every subset. -/
theorem reduced_le (below : reduced φ J ≤ reduced Ω J) {X : Finset α} (sub : X ⊆ J) : reduced (P *ᵥ φ) X ≤ reduced Ω X :=
  reduced_le_of_subset ((h.actsOn.reduced_mulVec φ).trans_le ((mul_mul_conjTranspose_le below P).trans h.conj_le)) sub

end IsTypical

/-! ## Flattening on nested and disjoint sets -/

/-- Any two sets of the family are nested or disjoint. -/
def Laminar {β : Type} (𝓛 : Finset (Finset β)) : Prop := ∀ X ∈ 𝓛, ∀ Y ∈ 𝓛, X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y

theorem Laminar.insert {β : Type} [DecidableEq β] {𝓛 : Finset (Finset β)} {X : Finset β} (h : Laminar 𝓛)
    (side : ∀ Y ∈ 𝓛, X ⊆ Y ∨ Disjoint X Y) : Laminar (insert X 𝓛) := by
  simp only [Laminar, forall_mem_insert]
  exact ⟨⟨.inl subset_rfl, fun Y hY => (side Y hY).imp_right .inr⟩, fun Y hY => ⟨.inr ((side Y hY).imp_right (·.symm)), h Y hY⟩⟩

/-- **The state can be made flat on all the sets of a laminar family at once** (Section 7.2, Step 2), by applying their typical
projectors from the largest set to the smallest. -/
theorem HasTypicalProjectors.exists_flat (h : HasTypicalProjectors Ω S δ e) {𝓛 : Finset (Finset α)} (laminar : Laminar 𝓛) :
    ∃ F, Gentle Ω F (𝓛.card * e) ∧ ∀ J ∈ 𝓛, Flat (F *ᵥ Ω) J (S J) δ := by
  -- Along the way, the marginal on every set that may still be added stays below that of `Ω`.
  suffices ∃ F, (Gentle Ω F (𝓛.card * e) ∧ ∀ J ∈ 𝓛, Flat (F *ᵥ Ω) J (S J) δ) ∧
      ∀ J, (∀ Y ∈ 𝓛, J ⊆ Y ∨ Disjoint J Y) → reduced (F *ᵥ Ω) J ≤ reduced Ω J from this.imp fun _ => And.left
  induction 𝓛 using Finset.induction_on_min_value (ι := Finset α) Finset.card with
  | empty => exact ⟨1, ⟨gentle_one.mono (by simp), by simp⟩, fun J _ => by rw [one_mulVec]⟩
  | insert X 𝓛 new smallest ih =>
    obtain ⟨F, ⟨gentle, flat⟩, below⟩ := ih fun X hX Y hY => laminar X (mem_insert_of_mem hX) Y (mem_insert_of_mem hY)
    obtain ⟨P, hP⟩ := h.typical X
    have side (Y) (hY : Y ∈ 𝓛) : X ⊆ Y ∨ Disjoint X Y := by
      rcases laminar X (mem_insert_self X 𝓛) Y (mem_insert_of_mem hY) with sub | sup | apart
      exacts [.inl sub, .inl (eq_of_subset_of_card_le sup (smallest Y hY)).ge, .inr apart]
    refine ⟨P * F, ⟨(hP.gentle.mul gentle).mono (by rw [card_insert_of_notMem new]; push_cast; linarith), ?_⟩, fun J hJ => ?_⟩
    · rw [← mulVec_mulVec, forall_mem_insert]
      exact ⟨⟨hP.minEntropyGE (below X side), (hP.allows h.unit).maxEntropyLE hP.actsOn (gentle.norm_le_one h.unit)⟩,
        fun J hJ => (flat J hJ).mulVec hP.actsOn hP.gentle.small (side J hJ)⟩
    · rw [← mulVec_mulVec]
      rcases hJ X (mem_insert_self X 𝓛) with sub | apart
      · exact hP.reduced_le (below X side) sub
      · exact (hP.actsOn.reduced_mulVec_le hP.gentle.small apart.symm _).trans
          (below J fun Y hY => hJ Y (mem_insert_of_mem hY))

/-! ## Tying a system to a copy -/

/-- `F` ties the systems `x` and `y`: each has about `k` bits, and each value of either goes with at most 2^η values of
the other. These are the properties of the paper's F_{x,y}. -/
structure IsTie (Ω : Ket (Config d)) (x y : α) (F : Op (Config d)) (k η e : ℝ) : Prop where
  actsOn : ActsOn F ({x} ∪ {y})
  gentle : Gentle Ω F (3 * e)
  allows_left : Allows F {x} η
  allows_right : Allows F {y} η
  allows_both : Allows F ({x} ∪ {y}) (k + 3 * η)
  min_left : MinEntropyGE (F *ᵥ Ω) {x} (k - 2 * η)
  min_right : MinEntropyGE (F *ᵥ Ω) {y} (k - 2 * η)

theorem IsTie.symm {x y : α} {F : Op (Config d)} {η : ℝ} (h : IsTie Ω x y F k η e) : IsTie Ω y x F k η e :=
  ⟨union_comm {x} {y} ▸ h.actsOn, h.gentle, h.allows_right, h.allows_left, union_comm {x} {y} ▸ h.allows_both, h.min_right,
    h.min_left⟩

/-- The operator Π_Y Π_X Π_XY allows about 2^S(X|Y) values of X for each value of Y, and flattens Y. -/
private theorem tie_half {X Y : Finset α} {Px Py : Op (Config d)} {kx ky : ℝ} (apart : Disjoint X Y)
    (hx : IsTypical Ω X Px kx δ e) (hy : IsTypical Ω Y Py ky δ e) (h : IsTypical Ω (X ∪ Y) P k δ e) :
    Allows (Py * Px * P) X (k - ky + 2 * δ) ∧ MinEntropyGE ((Py * Px * P) *ᵥ Ω) Y (ky - δ) := by
  constructor
  · have inner : traceOut X (Px * (P * Pᴴ) * Pxᴴ) ≤ (2 ^ (k + δ) : ℝ) • reduced Ω Y := by
      rw [reduced_eq_traceOut (Y := X ∪ Y) subset_union_right, show (X ∪ Y) \ Y = X by sets, ← traceOut_smul]
      exact (hx.actsOn.traceOut_conj_le hx.gentle.small (posSemidef_self_mul_conjTranspose P)).trans (traceOut_mono h.lower)
    calc traceOut X (Py * Px * P * (Py * Px * P)ᴴ) = Py * traceOut X (Px * (P * Pᴴ) * Pxᴴ) * Pyᴴ := by
          rw [← (hy.actsOn.compl apart.symm).traceOut_conj]
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ ≤ Py * ((2 ^ (k + δ) : ℝ) • reduced Ω Y) * Pyᴴ := mul_mul_conjTranspose_le inner Py
      _ = (2 ^ (k + δ) : ℝ) • (Py * reduced Ω Y * Pyᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]
      _ ≤ (2 ^ (k + δ) : ℝ) • (2 ^ (-(ky - δ)) : ℝ) • 1 := smul_le_smul_of_nonneg_left hy.upper (two_rpow_pos _).le
      _ = (2 ^ (k - ky + 2 * δ) : ℝ) • 1 := by
          rw [smul_smul, two_rpow_mul, show k + δ + -(ky - δ) = k - ky + 2 * δ by ring]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hy.minEntropyGE ((hx.actsOn.reduced_mulVec_le hx.gentle.small apart _).trans (h.reduced_le le_rfl subset_union_right))

/-- **Lemma 4.4**, for single systems. Two systems with small conditional entropies can be tied. -/
theorem HasTypicalProjectors.exists_tie (h : HasTypicalProjectors Ω S δ e) {x y : α} (ne : x ≠ y) {η : ℝ}
    (given_y : S ({x} ∪ {y}) - S {y} + 2 * δ ≤ η) (given_x : S ({x} ∪ {y}) - S {x} + 2 * δ ≤ η)
    (both : S ({x} ∪ {y}) + δ ≤ k + 3 * η) (left : k - 2 * η ≤ S {x} - δ) (right : k - 2 * η ≤ S {y} - δ) :
    ∃ F, IsTie Ω x y F k η e := by
  obtain ⟨Px, hx⟩ := h.typical {x}
  obtain ⟨Py, hy⟩ := h.typical {y}
  obtain ⟨P, hP⟩ := h.typical ({x} ∪ {y})
  have apart : Disjoint ({x} : Finset α) {y} := disjoint_singleton.2 ne
  have first := tie_half apart hx hy hP
  have second := tie_half (k := S ({x} ∪ {y})) (P := P) apart.symm hy hx (by rwa [union_comm {y}])
  rw [hx.actsOn.commute hy.actsOn apart] at second
  have outer : ActsOn (Py * Px) ({x} ∪ {y}) := (hy.actsOn.mono subset_union_right).mul (hx.actsOn.mono subset_union_left)
  have gentle := hy.gentle.mul hx.gentle
  refine ⟨Py * Px * P, outer.mul hP.actsOn, (gentle.mul hP.gentle).mono (by linarith), first.1.mono given_y,
    second.1.mono given_x, le_trans ?_ ((hP.allows h.unit).mono both), second.2.mono left, first.2.mono right⟩
  simpa only [conjTranspose_mul, Matrix.mul_assoc] using
    outer.traceOut_conj_le gentle.small (posSemidef_self_mul_conjTranspose P)

/-! ## Several ties at once -/

variable {ι : Type} [DecidableEq ι]

/-- For each `i` in `D`, the operator `F i` ties `x i` to `y i`. All these systems are different. -/
structure Ties (Ω : Ket (Config d)) (D : Finset ι) (x y : ι → α) (F : ι → Op (Config d)) (k : ι → ℝ) (η e : ℝ) : Prop where
  tie : ∀ i ∈ D, IsTie Ω (x i) (y i) (F i) (k i) η e
  distinct : ∀ i ∈ D, ∀ j ∈ D, x i ≠ y j ∧ (x i = x j → i = j) ∧ (y i = y j → i = j)

namespace Ties
variable {D Q R : Finset ι} {x y : ι → α} {F : ι → Op (Config d)} {size : ι → ℝ} {η : ℝ}

theorem symm (h : Ties Ω D x y F size η e) : Ties Ω D y x F size η e :=
  ⟨fun i hi => (h.tie i hi).symm, fun i hi j hj => ⟨(h.distinct j hj i hi).1.symm, (h.distinct i hi j hj).2.symm⟩⟩

theorem subset (h : Ties Ω D x y F size η e) (sub : Q ⊆ D) : Ties Ω Q x y F size η e :=
  ⟨fun i hi => h.tie i (sub hi), fun i hi j hj => h.distinct i (sub hi) j (sub hj)⟩

theorem disjoint (h : Ties Ω D x y F size η e) (hQ : Q ⊆ D) (hR : R ⊆ D) : Disjoint (Q.image x) (R.image y) :=
  disjoint_iff_ne.2 (forall_mem_image.2 fun i hi => forall_mem_image.2 fun j hj => (h.distinct i (hQ hi) j (hR hj)).1)

theorem disjoint_of_disjoint (h : Ties Ω D x y F size η e) (hQ : Q ⊆ D) (hR : R ⊆ D) (apart : Disjoint Q R) :
    Disjoint (Q.image x ∪ Q.image y) (R.image x) :=
  disjoint_union_left.2 ⟨disjoint_iff_ne.2 (forall_mem_image.2 fun i hi => forall_mem_image.2 fun j hj same =>
    disjoint_iff_ne.1 apart i hi j hj ((h.distinct i (hQ hi) j (hR hj)).2.1 same)), h.symm.disjoint hQ hR⟩

theorem onDisjoint (h : Ties Ω D x y F size η e) : OnDisjoint D F fun i => {x i} ∪ {y i} := by
  refine ⟨fun i hi => (h.tie i hi).actsOn, fun i hi j hj ne => ?_⟩
  have := And.intro (h.distinct i hi j hj) (h.distinct j hj i hi)
  sets

theorem actsOn (h : Ties Ω D x y F size η e) : ActsOn (tensorOver D F) (D.image x ∪ D.image y) :=
  h.onDisjoint.actsOn.mono (by sets)

theorem gentle (h : Ties Ω D x y F size η e) : Gentle Ω (tensorOver D F) (D.card * (3 * e)) :=
  h.onDisjoint.gentle fun i hi => (h.tie i hi).gentle

/-- Equation (5.2). -/
theorem allows (h : Ties Ω D x y F size η e) : Allows (tensorOver D F) (D.image x) (D.card * η) := by
  refine h.onDisjoint.induction (fun Q G => Allows G (Q.image x) (Q.card * η)) (by simpa using allows_one) ?_
  intro i hi Q _ new G _ apart ih
  have away : Disjoint ({x i} ∪ {y i}) (Q.image x) :=
    apart.mono_right (image_subset_iff.2 fun j hj => mem_biUnion.2 ⟨j, hj, by simp⟩)
  rw [image_insert, insert_eq (x i), card_insert_of_notMem new]
  exact ((h.tie i hi).allows_left.mul ih ((h.tie i hi).actsOn.compl away) (away.mono_left subset_union_left)).mono
    (by push_cast; linarith)

/-- Joining one end of each tie to other systems `Z` costs at most η bits of min-entropy for each tie. -/
theorem minEntropyGE_union (h : Ties Ω D x y F size η e) {Z : Finset α} (outside : Disjoint (D.image x ∪ D.image y) Z)
    (flat : MinEntropyGE φ Z k) : MinEntropyGE (tensorOver D F *ᵥ φ) (D.image x ∪ Z) (k - D.card * η) :=
  h.allows.minEntropyGE h.actsOn (h.disjoint subset_rfl subset_rfl) outside flat

/-- Equation (5.3): any of the systems `x i` have, together, at least nearly the min-entropy of one. -/
theorem minEntropyGE (h : Ties Ω D x y F (fun _ => k) η e) (sub : Q ⊆ D) (some : Q.Nonempty) :
    MinEntropyGE (tensorOver D F *ᵥ Ω) (Q.image x) (k - (Q.card + 1) * η) := by
  obtain ⟨i, hi⟩ := some
  have others := h.subset (sdiff_subset (t := Q))
  have factors : tensorOver D F = tensorOver (D \ Q) F * (tensorOver (Q \ {i}) F * F i) := by
    rw [h.onDisjoint.split (sdiff_subset (t := Q)), show D \ (D \ Q) = Q by sets,
      (h.subset sub).onDisjoint.split (sdiff_subset (t := {i})), show Q \ (Q \ {i}) = {i} by sets, tensorOver_singleton]
  have rest : Q \ {i} ⊆ D := sdiff_subset.trans sub
  have joined := (h.subset rest).minEntropyGE_union (h.disjoint_of_disjoint rest (singleton_subset_iff.2 (sub hi)) sdiff_disjoint)
    (image_singleton x i ▸ (h.tie i (sub hi)).min_left)
  rw [← image_union, sdiff_union_of_subset (singleton_subset_iff.2 hi)] at joined
  rw [factors, ← mulVec_mulVec, ← mulVec_mulVec, ← card_sdiff_add_card_eq_card (singleton_subset_iff.2 hi), card_singleton]
  exact (joined.mulVec others.actsOn others.gentle.small (.inr (h.disjoint_of_disjoint sdiff_subset sub sdiff_disjoint))).mono
    (by push_cast; linarith)

end Ties
end QuantumEntropy
