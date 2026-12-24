import GroupDiameter.Subgroups
import Shared.LinearAlgebra.RankNormalForm

/-! # The affine group (Example 1.5)

Two tuples of points of `F₂^d` lie in the same orbit of the affine group if and only if they satisfy the same affine
relations, that is, if the same sets of evenly many entries sum to zero. Among at most five distinct points, either
there is no relation, or exactly one set of four sums to zero. So there are `1 + C(t, 4)` orbits on `t`-tuples. -/

open Equiv Finset Matrix MulAction

namespace GroupDiameter

variable {n d t : ℕ} (e : Fin n ≃ (Fin d → ZMod 2))

private theorem add_eq_zero_iff_eq {u v : Fin d → ZMod 2} : u + v = 0 ↔ u = v := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-- Two distinct points satisfy no relation. -/
theorem sum_ne_zero_of_card_two (x : Tuple n t) {s : Finset (Fin t)} (hs : #s = 2) : ∑ i ∈ s, e (x i) ≠ 0 := by
  obtain ⟨i, j, ne, rfl⟩ := card_eq_two.1 hs
  rw [sum_pair ne]
  exact fun h => ne (x.injective (e.injective (add_eq_zero_iff_eq.1 h)))

/-- Tuples that satisfy the same affine relations lie in the same orbit. -/
theorem exists_affine_of_same_relations {x y : Tuple n t}
    (same : ∀ s : Finset (Fin t), 2 ∣ #s → (∑ i ∈ s, e (x i) = 0 ↔ ∑ i ∈ s, e (y i) = 0)) :
    ∃ g ∈ affineGroup e, g • x = y := by
  obtain _ | t := t
  · exact ⟨1, one_mem _, Function.Embedding.ext (·.elim0)⟩
  -- A linear relation among the differences from the first entry is an affine relation among the entries.
  let differences (x : Tuple n (t + 1)) : Matrix (Fin d) (Fin (t + 1)) (ZMod 2) := of fun a i => e (x i) a - e (x 0) a
  have relation (c : Fin (t + 1) → ZMod 2) :
      ∃ s : Finset (Fin (t + 1)), 2 ∣ #s ∧ ∀ x, differences x *ᵥ c = ∑ i ∈ s, e (x i) := by
    let s : Finset (Fin (t + 1)) := {i | c i - (if i = 0 then ∑ j, c j else 0) = 1}
    have sum (f : Fin (t + 1) → ZMod 2) : ∑ i ∈ s, f i = ∑ i, (f i - f 0) * c i := by
      rw [sum_filter]
      simp only [(by decide : ∀ a b : ZMod 2, (if a = 1 then b else 0) = b * a)]
      simp [mul_sub, sub_mul, sum_sub_distrib, mul_sum]
    exact ⟨s, (ZMod.natCast_eq_zero_iff _ 2).1 (by simpa using sum fun _ => 1),
      fun x => funext fun a => by rw [Finset.sum_apply, sum]; rfl⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_linearEquiv_of_ker_eq (f := (differences x).mulVecLin)
    (g := (differences y).mulVecLin) <| Submodule.ext fun c => by
      obtain ⟨s, even, hs⟩ := relation c
      simpa [hs] using same s even
  have moved (i) : L (e (x i) - e (x 0)) = e (y i) - e (y 0) := by
    have := hL (Pi.single i 1)
    rwa [mulVecLin_apply, mulVecLin_apply, mulVec_single_one, mulVec_single_one] at this
  let A := AffineEquiv.ofLinearEquiv L (e (x 0)) (e (y 0))
  exact ⟨e.symm.permCongr A.toEquiv, ⟨A, by simp⟩, Function.Embedding.ext fun i => by
    simp [A, Function.Embedding.smul_apply, moved, -map_sub]⟩

/-! ## Tuples of at most five points -/

/-- The sets of four entries that sum to zero, and so form an affine plane. -/
def planes (x : Tuple n t) : Finset (Finset (Fin t)) := {s | #s = 4 ∧ ∑ i ∈ s, e (x i) = 0}

theorem mem_planes {x : Tuple n t} {s : Finset (Fin t)} : s ∈ planes e x ↔ #s = 4 ∧ ∑ i ∈ s, e (x i) = 0 := by
  simp [planes]

/-- The planes of a tuple tell its orbit. -/
theorem planes_eq_iff (ht : t ≤ 5) {x y : Tuple n t} : planes e x = planes e y ↔ ∃ g ∈ affineGroup e, g • x = y := by
  constructor
  · refine fun same => exists_affine_of_same_relations e fun s even => ?_
    obtain h | h | h : #s = 0 ∨ #s = 2 ∨ #s = 4 := by have := (card_le_univ s).trans_eq (Fintype.card_fin t); omega
    · simp [card_eq_zero.1 h]
    · exact iff_of_false (sum_ne_zero_of_card_two e x h) (sum_ne_zero_of_card_two e y h)
    · simpa only [mem_planes, h, true_and] using Finset.ext_iff.1 same s
  · rintro ⟨g, ⟨A, hg⟩, rfl⟩
    have affine (v) : A v = A.linear v + A 0 := congrFun A.toAffineMap.decomp v
    ext s
    simp only [mem_planes, Function.Embedding.smul_apply, Perm.smul_def, hg, affine (e _)]
    refine and_congr_right fun (four : #s = 2 * 2) => ?_
    rw [sum_add_distrib, sum_const, four, mul_smul, ZModModule.char_nsmul_eq_zero, add_zero, ← map_sum A.linear,
      A.linear.map_eq_zero_iff]

/-- Among five distinct points, at most one set of four sums to zero. -/
theorem planes_eq_singleton (ht : t ≤ 5) {x : Tuple n t} {s : Finset (Fin t)} (hs : s ∈ planes e x) :
    planes e x = {s} := by
  refine eq_singleton_iff_unique_mem.2 ⟨hs, fun s' hs' => ?_⟩
  rw [mem_planes] at hs hs'
  refine eq_of_subset_of_card_le (fun i hi => by_contra fun outside => ?_) (by omega)
  -- Otherwise the two sets differ in one entry each, and these two entries are equal.
  have := card_sdiff_add_card s' s
  have := (card_le_univ (s' ∪ s)).trans_eq (Fintype.card_fin t)
  have := card_pos.2 ⟨i, mem_sdiff.2 ⟨hi, outside⟩⟩
  have := card_sdiff_comm (hs.1.trans hs'.1.symm)
  refine sum_ne_zero_of_card_two e x (s := s' \ s ∪ s \ s')
    (by rw [card_union_of_disjoint disjoint_sdiff_sdiff]; omega) ?_
  rw [sum_union disjoint_sdiff_sdiff, add_eq_zero_iff_eq, sum_sdiff_eq_sum_sdiff_iff, hs.2, hs'.2]

/-- Zero and the standard basis vectors contain no plane. -/
theorem exists_planes_eq_empty (ht : t ≤ d + 1) : ∃ x : Tuple n t, planes e x = ∅ := by
  let v (i : Fin t) (a : Fin d) : ZMod 2 := if i.val = a + 1 then 1 else 0
  have independent {s : Finset (Fin t)} (sum : ∑ i ∈ s, v i = 0) : #s ≤ 1 := by
    have zero (i) (hi : i ∈ s) : i.val = 0 := by_contra fun pos => by
      have := congrFun sum ⟨i - 1, by omega⟩
      rw [Finset.sum_apply, sum_eq_single_of_mem i hi fun j _ ne => ite_eq_right (by simp only; omega)] at this
      exact one_ne_zero ((ite_eq_left (by simp only; omega)).symm.trans this)
    exact card_le_one.2 fun i hi j hj => Fin.ext ((zero i hi).trans (zero j hj).symm)
  have distinct : v.Injective := fun i j same => by_contra fun ne => by
    simpa [ne] using independent ((sum_pair ne).trans (add_eq_zero_iff_eq.2 same))
  refine ⟨⟨e.symm ∘ v, e.symm.injective.comp distinct⟩, eq_empty_of_forall_notMem fun s hs => ?_⟩
  rw [mem_planes] at hs
  have := independent (s := s) (by simpa using hs.2)
  omega

/-- Any four entries of a tuple become a plane when one of them is replaced by the sum of the other three. -/
theorem exists_mem_planes (x : Tuple n t) {s : Finset (Fin t)} (four : #s = 4) : ∃ y : Tuple n t, s ∈ planes e y := by
  obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #s)
  obtain ⟨p, hp⟩ := e.surjective (∑ j ∈ s.erase i, e (x j))
  have others (j) (hj : j ∈ s.erase i) : Equiv.swap (x i) p (x j) = x j := by
    refine swap_apply_of_ne_of_ne (x.injective.ne (ne_of_mem_erase hj)) fun same => ?_
    rw [← add_sum_erase _ _ hj, same, left_eq_add] at hp
    exact sum_ne_zero_of_card_two e x (by rw [card_erase_of_mem hj, card_erase_of_mem hi, four]) hp
  refine ⟨Equiv.swap (x i) p • x, (mem_planes e).2 ⟨four, ?_⟩⟩
  simp only [Function.Embedding.smul_apply, Perm.smul_def]
  rw [← add_sum_erase _ _ hi, add_eq_zero_iff_eq, swap_apply_left, hp]
  exact sum_congr rfl fun j hj => by rw [others j hj]

/-- The affine group has `1 + C(t, 4)` orbits on `t`-tuples, for `t ≤ 5`. -/
theorem collisions_affineGroup (hd : 4 ≤ d) (ht : t ≤ 5) :
    collisions t (unifSubgroup (affineGroup e)) = 1 + t.choose 4 := by
  have same_orbit (x y : Tuple n t) : planes e x = planes e y ↔ x ∈ orbit (affineGroup e) y :=
    eq_comm.trans ((planes_eq_iff e ht).trans ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => ⟨g, g.2, h⟩⟩)
  let invariant : orbitRel.Quotient (affineGroup e) (Tuple n t) → Finset (Finset (Fin t)) :=
    Quotient.lift (planes e) fun x y => (same_orbit x y).2
  have injective : invariant.Injective := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((same_orbit x y).1 h)
  obtain ⟨generic, no_plane⟩ := exists_planes_eq_empty e (t := t) (by omega)
  have values : Set.range invariant =
      (insert ∅ ((powersetCard 4 univ).image ({·})) : Finset (Finset (Finset (Fin t)))) := by
    ext F
    simp only [mem_coe, mem_insert, mem_image, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨⟨x⟩, rfl⟩
      exact (planes e x).eq_empty_or_nonempty.imp_right fun ⟨s, hs⟩ =>
        ⟨s, ((mem_planes e).1 hs).1, (planes_eq_singleton e ht hs).symm⟩
    · rintro (rfl | ⟨s, four, rfl⟩)
      · exact ⟨Quotient.mk _ generic, no_plane⟩
      · obtain ⟨x, hx⟩ := exists_mem_planes e generic four
        exact ⟨Quotient.mk _ x, planes_eq_singleton e ht hx⟩
  rw [collisions_count_orbits, Nat.card_congr (ofInjective _ injective), values, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_insert_of_notMem (by simp), card_image_of_injective _ singleton_injective]
  simp [add_comm]

/-- **Example 1.5.** -/
theorem affine_example : AffineExample := by
  intro d hd e
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [collisions_affineGroup e hd (by omega)]; norm_num [Nat.choose]
  · rw [collisions_affineGroup e hd (by omega)]; norm_num
  · rw [unifSubgroup_pow _ hr, collisions_affineGroup e hd le_rfl]; norm_num [Nat.choose]

/-- The affine group is not 5-transitive, so it does not contain the alternating group. -/
theorem threshold_is_needed : ThresholdIsNeeded := by
  intro d hd e
  have large : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right two_pos hd
  obtain ⟨-, four, five⟩ := affine_example d hd e
  refine ⟨fun t => Mixes.mono ⟨by omega, four.le⟩, fun r ε hε uniform => ?_⟩
  have := collisions_le_one_of_transitive
    (transitive_of_alternatingGroup_le (t := 5) (uniform.alternatingGroup_le hε) (by omega))
  rw [← pow_one (unifSubgroup _), five 1 le_rfl] at this
  norm_num at this

end GroupDiameter
