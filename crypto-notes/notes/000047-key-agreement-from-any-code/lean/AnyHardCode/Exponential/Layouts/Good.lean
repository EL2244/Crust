import AnyHardCode.Exponential.FalseSymmetry.Definition
import AnyHardCode.Exponential.Layouts.Definition
import AnyHardCode.Exponential.Layouts.Exchange

/-! # Good layouts (Section 16.3)

A layout is good if it has guessed right about a false symmetry. Then the claims of its first line look true, and the claim
of its last line is visibly false. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

variable {F : Type} [Field F] [Fintype F] {n y ℓ d S cap : ℕ} [Coded F] {x : Code F n} {γ : ℝ} {Z : Finset (Fin n)}

/-- The circuits are large enough to notice a change in the codewords that lie within the fixed columns. -/
def SeesWords (x : Code F n) (S : ℕ) (γ : ℝ) : Prop :=
  ∀ Z g, LooksSymmetric x S γ Z g → ∀ w ∈ x, g.onWords w ∈ (wordsOn Z : Code F n) → g.onWords w ∈ x

namespace FalseSymmetry
variable (𝒟 : FalseSymmetry x ℓ d S γ)

/-- A set of `d` columns misses some domain. -/
theorem exists_unused (few : ℓ * d ≤ n) (card : #Z ≤ d) : ∃ v ∈ 𝒟.points, ∀ i ∈ 𝒟.domain v, i ∉ Z := by
  by_contra! meets
  have le : #𝒟.points ≤ #Z := card_le_card_of_forall_subsingleton (fun v i => i ∈ 𝒟.domain v)
    (fun v hv => (meets v hv).imp fun _ => And.symm) fun i _ u hu v hv =>
      by_contra fun ne => disjoint_left.1 (𝒟.disjoint u hu.1 v hv.1 ne) hu.2 hv.2
  exact 𝒟.many.not_ge (by grw [le, card, few])

/-- **Domains split off** (Lemma 16.6). Move the part of a word that lies in a domain to an unused domain, and subtract. -/
theorem splitsOff (sees : SeesWords x S γ) (few : ℓ * d ≤ n) (card : #Z + 3 * ℓ ≤ d) {u : Point F n} (hu : u ∈ 𝒟.points)
    (sub : 𝒟.domain u ⊆ Z) : SplitsOff ℓ x Z (𝒟.domain u) := by
  rintro w ⟨hw, P, hP, zero⟩
  have card₁ := card_union_le Z P
  obtain ⟨v, hv, unused⟩ := 𝒟.exists_unused few (Z := Z ∪ P) (by omega)
  have card₂ := card_union_le (Z ∪ P) (𝒟.domain v)
  have small := 𝒟.small v hv
  obtain ⟨v', hv', unused'⟩ := 𝒟.exists_unused few (Z := Z ∪ P ∪ 𝒟.domain v) (by omega)
  have card₃ := card_union_le (Z ∪ P ∪ 𝒟.domain v) (𝒟.domain v')
  have small' := 𝒟.small v' hv'
  simp only [mem_union, not_or] at unused unused'
  have own := 𝒟.mem_domain u hu
  obtain ⟨g, hg, -, ⟨-, second⟩, ⟨-, third⟩, looks⟩ := 𝒟.cycle u hu v hv v' hv'
    (fun eq => (unused u.1 (by rwa [← eq])).1 (sub own))
    (fun eq => (unused' v.1 (by rw [← eq]; exact 𝒟.mem_domain v hv)).2 (𝒟.mem_domain v hv))
    (fun eq => (unused' u.1 (by rwa [eq])).1.1 (sub own)) (Z ∪ P ∪ 𝒟.domain v ∪ 𝒟.domain v') (by omega)
  have moved (i) (hi : i ∉ 𝒟.domain v) : g.onWords w i = if i ∈ 𝒟.domain u then 0 else w i := by
    by_cases h : i ∈ 𝒟.domain u
    · have := (unused' _ ((third (g.perm.symm i)).1 (by simpa using h))).1
      rw [ite_eq_left h, Mask.onWords_apply, zero _ this.1 this.2, mul_zero]
    by_cases h' : i ∈ 𝒟.domain v'
    · have := unused _ ((second (g.perm.symm i)).1 (by simpa using h'))
      rw [ite_eq_right h, Mask.onWords_apply, zero _ this.1 this.2, mul_zero, zero i (unused' i h').1.1 (unused' i h').1.2]
    · rw [ite_eq_right h, Mask.onWords_outside hg w (by simp [h, hi, h'])]
  have codeword : g.onWords w ∈ x := sees _ g looks w hw <| mem_wordsOn.2 fun i hi => by
    simp only [mem_union, not_or] at hi
    simp [moved i hi.1.2, zero i hi.1.1.1 hi.1.1.2]
  refine ⟨w - g.onWords w, ⟨x.sub_mem hw codeword, 𝒟.domain v, small.le, fun i hZ hi => ?_⟩, fun i hi => ?_⟩
  · rw [Pi.sub_apply, moved i hi, ite_eq_right fun h => hZ (sub h), sub_self]
  · rw [Pi.sub_apply, moved i fun h => (unused i h).1 hi]
    split_ifs <;> simp

end FalseSymmetry

namespace Layout
variable (L : Layout F n y) (𝒟 : FalseSymmetry x ℓ d S γ)

/-- The point of column `i` is the chosen point of a domain whose other columns are all free. -/
def Suitable (i : Fin n) : Prop := L.point i ∈ 𝒟.points ∧ ∀ j ∈ 𝒟.domain (L.point i), j ≠ i → j ∈ L.free

/-- **Definition 16.1.** -/
structure Good : Prop where
  anchors : ∀ k, L.Suitable 𝒟 (L.anchor k)
  cells : ∀ j, ∃ i ∈ L.cell j, L.Suitable 𝒟 i
  small : #(L.named ∪ L.free) + 3 * ℓ < d

variable {L 𝒟} {a b c : Fin n}

omit [Fintype F] [Coded F] in
/-- A mask is determined on a column by the image of one point. -/
theorem smul_eq_of_point {g h : Mask F n} {u : Point F n} (eq : g • L.point u.1 = h • L.point u.1) : g • u = h • u := by
  have scale : g.scale u.1 = h.scale u.1 := mul_right_cancel (congrArg Prod.snd eq)
  exact Prod.ext (congrArg Prod.fst eq :) (by simp [scale])

/-- Three suitable columns seem to be cycled by a symmetry, if the free columns may follow them. -/
theorem looks_cycled (ha : L.Suitable 𝒟 a) (hb : L.Suitable 𝒟 b) (hc : L.Suitable 𝒟 c) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (card : #Z ≤ d) : ∃ r : Mask F n, r ∈ Mask.on L.free ∧ LooksSymmetric x S γ Z (r * L.cycle a b c) := by
  obtain ⟨g, hg, ⟨first, -⟩, ⟨second, -⟩, ⟨third, -⟩, looks⟩ := 𝒟.cycle _ ha.1 _ hb.1 _ hc.1
    (L.point_injective.ne hab) (L.point_injective.ne hbc) (L.point_injective.ne hac.symm) Z card
  refine ⟨g * (L.cycle a b c)⁻¹, Mask.mem_on.2 fun u hu => ?_, by rwa [inv_mul_cancel_right]⟩
  refine (smul_eq_of_point (L := L) (h := 1) ?_).trans (one_smul _ u)
  rw [mul_smul, one_smul, cycle, ← map_inv, lift_smul_point, Equiv.Perm.threeCycle_inv,
    Equiv.Perm.threeCycle_apply hbc.symm hac.symm hab.symm]
  split_ifs with h₁ h₂ h₃
  · rw [h₁, second]
  · rw [h₂, first]
  · rw [h₃, third]
  · refine Mask.mem_on.1 hg _ ?_
    simp only [mem_union, not_or]
    exact ⟨⟨fun h => hu (ha.2 _ h h₃), fun h => hu (hb.2 _ h h₂)⟩, fun h => hu (hc.2 _ h h₁)⟩

/-- **A good layout is active.** If Bob's test did not tell `τ • x` from `x`, the symmetry would not be false. -/
theorem Good.not_resembles (good : L.Good 𝒟) (valid : L.Valid cap) (sees : SeesWords x S γ) (few : ℓ * d ≤ n) :
    ¬Resembles ℓ L.free x (L.target • x) := by
  intro resembles
  have anchor (k) : L.anchor k ∈ L.named ∪ L.free := mem_union_left _ (L.mem_named.2 (.inl ⟨k, rfl⟩))
  have chosen (k) := (good.anchors k).1
  have ne₀₁ : L.anchor 0 ≠ L.anchor 1 := valid.anchor_injective.ne (by decide)
  have ne₁₂ : L.anchor 1 ≠ L.anchor 2 := valid.anchor_injective.ne (by decide)
  have ne₂₀ : L.anchor 2 ≠ L.anchor 0 := valid.anchor_injective.ne (by decide)
  have sub (k) : 𝒟.domain (L.point (L.anchor k)) ⊆ L.named ∪ L.free := fun i hi =>
    if eq : i = L.anchor k then eq ▸ anchor k else mem_union_right _ ((good.anchors k).2 i hi eq)
  have split (k) := 𝒟.splitsOff sees few good.small.le (chosen k) (sub k)
  have cycles := Equiv.Perm.threeCycle_apply ne₀₁ ne₂₀.symm ne₁₂
  have target : L.target ∈ Mask.on (L.named ∪ L.free) := Mask.mem_on.2 fun u hu => by
    have out (k) : u.1 ≠ L.anchor k := fun eq => hu (eq ▸ anchor k)
    exact (smul_eq_of_point (L := L) (h := 1) (by simp [target, cycle, cycles, out])).trans (one_smul _ u)
  -- Look through the window that is the domain of the second anchor.
  obtain ⟨r, hr, equal⟩ := resembles _ (𝒟.small _ (chosen 1)).le
  have sends : (r * L.target) • L.point (L.anchor 0) = L.point (L.anchor 1) := by
    rw [mul_smul, Layout.target, cycle, lift_smul_point, cycles, ite_eq_left rfl]
    exact Mask.mem_on.1 hr _ (valid.anchor_notMem_free 1)
  obtain ⟨k, support, symmetry, moves⟩ := exists_symmetry_of_match (u := L.point (L.anchor 0))
    (mul_mem (Mask.on_le_on subset_union_right hr) target) (by rw [mul_smul]; exact equal)
    (fun i hi => ⟨mem_union_right _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩) (split 0) (split 1) (sub 0)
    (𝒟.disjoint _ (chosen 0) _ (chosen 1) (L.point_injective.ne ne₀₁)) (𝒟.mem_domain _ (chosen 0))
    (by rw [← Mask.smul_fst, sends]; exact 𝒟.mem_domain _ (chosen 1))
  exact 𝒟.rigid _ (chosen 0) _ (chosen 1) _ (chosen 2) (L.point_injective.ne ne₀₁) (L.point_injective.ne ne₁₂)
    (L.point_injective.ne ne₂₀) k (Mask.on_le_on subset_union_left support) symmetry (moves.trans sends)

end Layout
end AnyHardCode
