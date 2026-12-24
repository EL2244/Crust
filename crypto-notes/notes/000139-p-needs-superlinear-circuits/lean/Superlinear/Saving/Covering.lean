import Superlinear.Saving.Plan
import Superlinear.Saving.Coloring

/-! # Some set of colors pairs up much of the energy (Step 4 of Proposition 11.2)

Take a wire at a copy of a node, and the wire to which that copy belongs. Suppose that neither is monochromatic. Then
both leave a random set of colors with probability at least 1/8, and the first one is then in a crossing pair.

Almost all wires at almost all copies are of this kind. So wherever the data put the energy, the crossing pairs of some
set of colors hold a good part of it. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations Network

/-- At least one set in eight contains the color `c` and misses two other colors. -/
theorem one_in_eight {C : Type} [Fintype C] [DecidableEq C] {c c₁ c₂ : C} (first : c₁ ≠ c) (second : c₂ ≠ c) :
    Fintype.card (C → Bool) ≤ 8 * #{S : C → Bool | S c = true ∧ S c₁ = false ∧ S c₂ = false} := by
  -- A set is determined by its three bits for these colors, and by what it becomes when they are corrected.
  let encode (S : C → Bool) :=
    ((S c, S c₁, S c₂), fun x => if x = c then true else if x = c₁ ∨ x = c₂ then false else S x)
  refine (card_le_card_of_injOn (s := univ)
    (t := univ ×ˢ univ.filter fun S : C → Bool => S c = true ∧ S c₁ = false ∧ S c₂ = false) encode
    (fun S _ => by simp [encode, first, second]) fun S _ S' _ same => funext fun x => ?_).trans (by simp)
  simp only [encode, Prod.mk.injEq] at same
  have := congrFun same.2 x
  grind

/-- If every member of `X` lies in at least one in `n` of the sets `cover S`, then one of these sets has at least one
part in `n` of the weight of `X`. -/
theorem exists_heavy_cover {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α] {n : ℕ} (X : Finset α)
    (cover : ι → Finset α) (weight : α → ℕ) (often : ∀ x ∈ X, Fintype.card ι ≤ n * #{S | x ∈ cover S}) :
    ∃ S, ∑ x ∈ X, weight x ≤ n * ∑ x ∈ cover S, weight x := by
  refine (exists_le_of_sum_le univ_nonempty (f := fun _ : ι => ∑ x ∈ X, weight x) ?_).imp fun _ h => h.2
  calc _ = ∑ x ∈ X, Fintype.card ι * weight x := by rw [sum_const, smul_eq_mul, mul_sum, card_univ]
    _ ≤ ∑ x, n * #{S | x ∈ cover S} * weight x :=
        (sum_le_sum fun x member => Nat.mul_le_mul_right _ (often x member)).trans
          (sum_le_sum_of_subset (subset_univ _))
    _ = n * ∑ x, ∑ S with x ∈ cover S, weight x := by
        simp only [mul_sum (s := (univ : Finset α)), sum_const, smul_eq_mul, Nat.mul_assoc]
    _ = _ := by
        rw [sum_comm' (t' := univ) (s' := cover) fun _ _ => by simp only [mem_filter, mem_univ, true_and, and_true],
          mul_sum]

variable {G H K Δ C : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup K] [Fintype K] [DecidableEq K] [Bits Δ] [Fintype C] [DecidableEq C]

/-- The energy at the wire end `x.1` of the copy `x.2` of its node, over all remaining sites. -/
def Network.energyAt (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (δ : Δ) (x : (N.Wire × Bool) × H) : ℕ :=
  ∑ b, N.load x.1.1 (A.act (N.offset x.1 + φ (x.2, b)) δ) ^ 2

/-- The wire ends count the energy twice. -/
theorem Network.sum_energyAt (N : Network G Δ) (A : Translations G Δ) (φ : H × K ≃+ G) (δ : Δ) :
    ∑ x, N.energyAt A φ δ x = 2 * N.energy A δ := by
  have oneEnd (i : N.Wire × Bool) : ∑ f, N.energyAt A φ δ (i, f) = ∑ a, N.load i.1 (A.act a δ) ^ 2 :=
    (Fintype.sum_prod_type' _).symm.trans
      (Equiv.sum_comp (φ.toEquiv.trans (Equiv.addLeft (N.offset i))) fun a => N.load i.1 (A.act a δ) ^ 2)
  rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => oneEnd i, Fintype.sum_prod_type, energy,
    sum_comm (s := (univ : Finset G)), mul_sum]
  simp

namespace Indexing
variable {N : Network G Δ} (I : Indexing N H) (A : Translations G Δ) (φ : H × K ≃+ G) (color : N.Node → C) {D : ℕ}

/-- The wire end `x.1` at the copy `x.2` of its node is eligible if this copy belongs to a wire, and neither of the two
wires is monochromatic. -/
abbrev Eligible (x : (N.Wire × Bool) × H) : Prop :=
  x.1.1 ∉ N.monochromatic color ∧ ∃ i, i.1 ∉ N.monochromatic color ∧ N.node i = N.node x.1 ∧ x.2 ∈ I.copiesOf i

/-- If few wires are monochromatic, and the copies are many compared with the degree, then few ends are ineligible. -/
theorem few_ineligible (degree : N.DegreeAtMost D) :
    #{x | ¬I.Eligible color x} ≤ 4 * ((N.monochromatic color).card * Fintype.card H + Fintype.card N.Wire * D) := by
  let badEnds : Finset (N.Wire × Bool) := N.monochromatic color ×ˢ univ
  -- The wire is monochromatic, or the copy belongs to a monochromatic wire, or the copy was left over.
  let badWire := badEnds ×ˢ (univ : Finset H)
  let badOwner := badEnds.biUnion fun i => N.ends (N.node i) ×ˢ I.copiesOf i
  let noOwner := univ.biUnion fun i => ({i} : Finset (N.Wire × Bool)) ×ˢ I.leftOver (N.node i)
  have reasons : (univ.filter fun x => ¬I.Eligible color x) ⊆ badWire ∪ (badOwner ∪ noOwner) := by
    intro x ineligible
    rw [mem_union, mem_union]
    by_cases mono : x.1.1 ∈ N.monochromatic color
    · exact .inl (by simp [badWire, badEnds, mono])
    by_cases owned : x.2 ∈ (N.ends (N.node x.1)).biUnion I.copiesOf
    · obtain ⟨i, here, belongs⟩ := mem_biUnion.1 owned
      have bad : i.1 ∈ N.monochromatic color :=
        by_contra fun good => (mem_filter.1 ineligible).2 ⟨mono, i, good, mem_ends.1 here, belongs⟩
      exact .inr (.inl (mem_biUnion.2 ⟨i, by simp [badEnds, bad], by simp [mem_ends.1 here, belongs]⟩))
    · exact .inr (.inr (mem_biUnion.2 ⟨x.1, mem_univ _, mem_product.2 ⟨mem_singleton_self _, mem_compl.2 owned⟩⟩))
  have first : badWire.card ≤ badEnds.card * Fintype.card H := (card_product _ _).le
  have second : badOwner.card ≤ badEnds.card * Fintype.card H := card_biUnion_le_card_mul _ _ _ fun i _ => by
    rw [card_product, card_copiesOf, Nat.mul_comm]
    exact N.share_le H _
  have third : noOwner.card ≤ Fintype.card (N.Wire × Bool) * (2 * D) := card_biUnion_le_card_mul _ _ _ fun i _ => by
    rw [card_product, card_singleton, Nat.one_mul]
    exact I.card_leftOver degree i
  have ends : badEnds.card = (N.monochromatic color).card * 2 := card_product _ _
  rw [ends] at first second
  rw [Fintype.card_prod, Fintype.card_bool] at third
  linarith [card_le_card reasons, card_union_le badWire (badOwner ∪ noOwner), card_union_le badOwner noOwner]

/-- The near ends of the crossing pairs for the set `S`, each with the copy of its node. -/
def nearEnds (S : N.Node → Bool) : Finset ((N.Wire × Bool) × H) :=
  univ.image fun x : N.CrossingPair H S × Bool => (x.1.start x.2, (I.crossingWire S x).2)

/-- The energy at these ends is on the paired wires. -/
theorem sum_nearEnds_le (S : N.Node → Bool) (δ : Δ) :
    ∑ x ∈ I.nearEnds S, N.energyAt A φ δ x ≤ (I.pairing A φ S).energy (A.restrict (remaining φ)) δ := by
  refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans (le_of_eq (sum_comm.trans ?_))
  refine sum_congr rfl fun b _ => (Fintype.sum_prod_type _).trans (sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_)
  show _ = N.load (p.start k).1 (A.act (N.offset ((p.start k).1, S (N.node ((p.start k).1, true))))
    (A.act (φ ((I.crossingWire S (p, k)).2, 0)) ((A.restrict (remaining φ)).act b δ))) ^ 2
  rw [act_copy, (p.outgoing k).side, act_act]

/-- An eligible end is the near end of a crossing pair for at least one set of colors in eight. -/
theorem often_paired {x : (N.Wire × Bool) × H} (eligible : I.Eligible color x) :
    Fintype.card (C → Bool) ≤ 8 * #{S : C → Bool | x ∈ I.nearEnds (S ∘ color)} := by
  have differ : ∀ i : N.Wire × Bool, i.1 ∉ N.monochromatic color → color (N.node (oppositeEnd i)) ≠ color (N.node i)
    | (_, false), good, same => good (mem_filter.2 ⟨mem_univ _, same⟩)
    | (_, true), good, same => good (mem_filter.2 ⟨mem_univ _, same.symm⟩)
  obtain ⟨good, owner, ownerGood, sameNode, belongs⟩ := eligible
  obtain ⟨⟨j, k⟩, valid, copy⟩ := I.mem_copiesOf.1 belongs
  rw [sameNode] at valid
  refine (one_in_eight (differ _ good) (sameNode ▸ differ owner ownerGood)).trans
    (Nat.mul_le_mul_left 8 (card_le_card fun S leaves => ?_))
  -- Both wires leave `S`, and the index `(j, k)` of the copy says which wire of which pair ours is.
  obtain ⟨inside, first, second⟩ := (mem_filter.1 leaves).2
  let start (k' : Bool) := if k' = k then x.1 else owner
  have crossing (k' : Bool) : N.Outgoing (S ∘ color) (start k') ∧ N.node (start (!k')) = N.node (start k') ∧
      j < N.share H (N.node (start k')) := by
    cases k <;> cases k' <;> simp [start, Outgoing, sameNode, inside, first, second, valid]
  let p : N.CrossingPair H (S ∘ color) :=
    ⟨start, j, fun k' => (crossing k').1, fun k' => (crossing k').2.1, fun k' => (crossing k').2.2⟩
  exact mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨(p, k), mem_univ _, by simp [p, start, crossingWire, copy]⟩⟩

/-- **Inequality (11.5).** Suppose that at most one wire in `32 Q` is monochromatic, and that a node has `32 Q` times as
many copies as wire ends. Suppose also that full loads `y` on all wires would have at most the energy `Q * E`. Then for
all data, some set of colors pairs up a quarter of the energy, apart from a small part of `E`. (The paper has an eighth,
because it tries only one end of each wire.) -/
theorem exists_good_colors {Q y : ℕ} {E : ℝ} (Q_pos : 0 < Q) (degree : N.DegreeAtMost D) (loads : ∀ e δ, N.load e δ ≤ y)
    (colored : 32 * Q * (N.monochromatic color).card ≤ Fintype.card N.Wire) (copies : 32 * Q * D ≤ Fintype.card H)
    (largeEnergy : (Fintype.card N.Wire * Fintype.card G * y ^ 2 : ℕ) ≤ Q * E) (δ : Δ) :
    ∃ S : C → Bool, N.energy A δ ≤ 4 * (I.pairing A φ (S ∘ color)).energy (A.restrict (remaining φ)) δ + E / 8 := by
  -- Some set of colors pairs up an eighth of the energy at the eligible ends.
  obtain ⟨S, heavy⟩ := exists_heavy_cover (univ.filter (I.Eligible color)) (fun S : C → Bool => I.nearEnds (S ∘ color))
    (N.energyAt A φ δ) fun x eligible => I.often_paired color (mem_filter.1 eligible).2
  have paired := heavy.trans (Nat.mul_le_mul_left 8 (I.sum_nearEnds_le A φ (S ∘ color) δ))
  have total := (sum_filter_add_sum_filter_not univ (I.Eligible color) _).trans (N.sum_energyAt A φ δ)
  -- The other ends have at most a quarter of `E`.
  have few : 4 * Q * #{x | ¬I.Eligible color x} ≤ Fintype.card N.Wire * Fintype.card H := by
    linarith [Nat.mul_le_mul_left Q (I.few_ineligible color degree), Nat.mul_le_mul_right (Fintype.card H) colored,
      Nat.mul_le_mul_left (Fintype.card N.Wire) copies]
  generalize univ.filter (fun x => ¬I.Eligible color x) = others at total few
  have each : ∑ x ∈ others, N.energyAt A φ δ x ≤ others.card * (Fintype.card K * y ^ 2) :=
    sum_le_card_nsmul _ _ _ fun _ _ => sum_le_card_nsmul _ _ _ fun _ _ => Nat.pow_le_pow_left (loads _ _) 2
  generalize ∑ x ∈ others, N.energyAt A φ δ x = lost at total each
  have little : Q * (4 * lost) ≤ Fintype.card N.Wire * Fintype.card G * y ^ 2 := by
    rw [← Fintype.card_congr φ.toEquiv, Fintype.card_prod]
    linarith [Nat.mul_le_mul_left Q each, Nat.mul_le_mul_right (Fintype.card K * y ^ 2) few]
  have little : 4 * (lost : ℝ) ≤ E :=
    le_of_mul_le_mul_left (le_trans (by exact_mod_cast little) largeEnergy) (Nat.cast_pos.2 Q_pos)
  refine ⟨S, ?_⟩
  generalize (I.pairing A φ (S ∘ color)).energy (A.restrict (remaining φ)) δ = onPairs at paired ⊢
  have all : (2 * N.energy A δ : ℝ) ≤ 8 * onPairs + lost := by
    exact_mod_cast total.ge.trans (Nat.add_le_add_right paired lost)
  linarith

end Indexing
end Superlinear
