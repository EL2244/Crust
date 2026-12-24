import SymmetricActions.Classes.Blocks
import Shared.Algebra.Groups.Permutations

/-! # Three ways for the solver to make progress

It can name a few points and guess their images (Lemma 11.5(e)). It can mark a point for free if the class is truly
symmetric. And if a class has few blocks, it can mark one point in each of about half of the blocks, all with the same mark.
The last move is not in the paper, which hands such a class to the quantum algorithm as a two-level partition. -/

noncomputable section
namespace SymmetricActions.LocalSymmetries
open Equiv Finset

variable {Ω : Type} [DecidableEq Ω] {k t b d : ℕ} {L : LocalSymmetries Ω k} {C F H M R : Finset Ω}
  {marks : List (Finset Ω)} {K : Subgroup (Perm Ω)}

/-! ## Naming points -/

/-- A mark of its own for each point of `F`. -/
def pointMarks (F : Finset Ω) : List (Finset Ω) := F.toList.map ({·})

omit [DecidableEq Ω] in
theorem card_of_mem_pointMarks (h : M ∈ pointMarks F) : #M = 1 := by
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 h
  exact card_singleton p

theorem guesses_pointMarks_le {n : ℕ} (two : 2 ≤ n) (F : Finset (Fin n)) : guesses (pointMarks F) ≤ n ^ (5 * #F) := by
  have each : 2 * (n + 1) * n ^ 2 ≤ n ^ 5 :=
    (Nat.mul_le_mul_right _ (show 2 * (n + 1) ≤ n * (n * n) by nlinarith [Nat.mul_le_mul two two])).trans_eq (by ring)
  simpa [guesses, pointMarks, Function.comp_def, pow_mul] using Nat.pow_le_pow_left each #F

variable [Fintype Ω]

/-- Once the points of `F` are marked, each class lies in an old type over `F`. -/
theorem halves_pointMarks (small : #F < k) (special : ∀ p ∈ H, ¬L.Generic F p) : L.Halves (pointMarks F) H := by
  intro L' finer respects p hp
  refine (Nat.mul_le_mul_left 2 (card_le_card fun q hq => ?_)).trans (not_lt.1 (special p hp))
  obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 hq
  obtain ⟨τ, hτ, eq⟩ := hσ.extendTo (G := insert p F) (by simp) ((card_insert_le _ _).trans small)
  refine mem_typeOver.2 ⟨τ, finer _ _ hτ, fun a ha => ?_, eq p (mem_singleton_self p)⟩
  simpa using respects _ _ hτ {a} (List.mem_map_of_mem (mem_toList.2 ha)) a (mem_insert_of_mem ha)

/-! ## Free marks -/

/-- It is enough that small symmetries join generic pairs, since any two points have a common generic point. -/
theorem Resists.hasFreeMark (hC : L.Resists C t) (three : 3 ≤ t)
    (joined : ∀ u ∈ C, ∀ v ∈ C, L.Generic {u} v →
      ∃ g ∈ K, g u = v ∧ 2 * #g.support ≤ k ∧ ∀ M ∈ marks, ∀ p, g p ∈ M ↔ p ∈ M) : L.HasFreeMark K marks := by
  obtain ⟨u, hu⟩ := card_pos.1 (zero_lt_one.trans hC.one_lt)
  refine ⟨u, (hC.isClass u hu).symm ▸ hC.one_lt, (hC.isClass u hu).symm ▸ fun v hv => ?_⟩
  obtain ⟨w, hw, generic⟩ := hC.exists_generic {u, v} (card_le_two.trans_lt three)
  obtain ⟨g, hg, rfl, small, keeps⟩ := joined u hu w hw (generic.mono (by simp))
  obtain ⟨h, hh, eq, small', keeps'⟩ := joined v hv _ hw (generic.mono (by simp))
  refine ⟨h⁻¹ * g, K.mul_mem (K.inv_mem hh) hg, by simp [← eq], (Perm.card_support_mul_le _ _).trans ?_, fun M hM p => ?_⟩
  · rw [Perm.support_inv]; omega
  · simpa [keeps M hM] using (keeps' M hM (h⁻¹ (g p))).symm

/-! ## Marking half of the blocks -/

/-- The points of `C` whose domains meet `M`. -/
def touched (L : LocalSymmetries Ω k) (C M : Finset Ω) : Finset Ω := {u ∈ C | ∃ r ∈ M, r ∈ L.domain u}

namespace HasBlocks
variable (hC : L.HasBlocks C b d)
include hC

/-- Points from different blocks can be completed to a set with one point from every block. -/
theorem exists_transversal (sub : R ⊆ C) (apart : (R : Set Ω).PairwiseDisjoint L.domain) :
    ∃ T ⊆ C, R ⊆ T ∧ (T : Set Ω).PairwiseDisjoint L.domain ∧ ∀ u ∈ C, ∃ r ∈ T, r ∈ L.domain u ∧ u ∈ L.domain r := by
  obtain ⟨T, contains, ⟨sub, apart⟩, largest⟩ :=
    Finite.exists_le_maximal (p := fun T : Finset Ω => T ⊆ C ∧ (T : Set Ω).PairwiseDisjoint L.domain) ⟨sub, apart⟩
  refine ⟨T, sub, contains, apart, fun u hu => ?_⟩
  by_contra! missed
  have far (r : Ω) (hr : r ∈ T) : Disjoint (L.domain u) (L.domain r) := by
    by_cases h : r ∈ L.domain u
    exacts [hC.disjoint_domain hu (sub hr) (missed r hr h), (hC.disjoint_domain (sub hr) hu h).symm]
  have old : insert u T ⊆ T :=
    largest ⟨insert_subset hu sub, (coe_insert u T).symm ▸ apart.insert fun r hr _ => far r hr⟩ (subset_insert _ _)
  exact missed u (old (mem_insert_self _ _)) (hC.self_mem_domain hu) (hC.self_mem_domain hu)

/-- Once `M` is marked, the points whose domains meet it are told from the others. -/
theorem halves_touched (half : 2 * #(L.touched C M) ≤ #C) : L.Halves [M] (L.touched C M) := by
  intro L' finer respects u hu
  obtain ⟨hu, r, hr, tied⟩ := mem_filter.1 hu
  rw [hC.isClass u hu]
  refine (Nat.mul_le_mul_left 2 (card_le_card fun v hv => ?_)).trans half
  obtain ⟨σ, hσ, rfl⟩ := LocalSymmetries.mem_classOf.1 hv
  obtain ⟨τ, eq, hτ⟩ := L'.extend hσ (by have := hC.le; rw [card_singleton]; omega)
  rw [← eq u (mem_singleton_self u)]
  have old := finer _ _ (hτ r)
  exact mem_filter.2 ⟨hC.isClass u hu ▸ old.mem_classOf (by simp), τ r,
    (respects _ _ (hτ r) M (by simp) r (by simp)).2 hr, (old.mem_tied_iff (by simp) fun c => by simp; grind).2 tied⟩

/-- A single block is less than half of the class. -/
theorem card_touched_singleton (r : Ω) : 2 * #(L.touched C {r}) ≤ #C := by
  obtain ⟨u, hu, generic⟩ := hC.exists_generic {r} (by rw [card_singleton]; omega)
  have apart : Disjoint (L.typeOver {r} u) (L.touched C {r}) := disjoint_left.2 fun v hv => by
    simp [touched, mem_tied, generic.of_mem_typeOver hv]
  have : #(L.typeOver {r} u ∪ L.touched C {r}) ≤ #C :=
    card_le_card (union_subset (hC.isClass u hu ▸ typeOver_subset_classOf) (filter_subset _ _))
  rw [card_union_of_disjoint apart] at this
  rw [Generic, hC.isClass u hu] at generic
  omega

/-- **If the domains are large, then one small mark halves the classes of a quarter of the class.** -/
theorem exists_halving_mark {ζ : ℕ} (large : ∀ u ∈ C, ζ ≤ #(L.domain u)) :
    ∃ M : Finset Ω, #M * ζ ≤ Fintype.card Ω ∧ ∃ H ⊆ C, #C < 4 * #H ∧ L.Halves [M] H := by
  obtain ⟨T, sub, -, apart, all⟩ := hC.exists_transversal (empty_subset C) (by simp)
  -- Add the points of `T` one at a time, until more than a quarter of the class is touched.
  have grow (S : Finset Ω) : #C < 4 * #(L.touched C S) → ∃ M ⊆ S, #C < 4 * #(L.touched C M) ∧ 2 * #(L.touched C M) ≤ #C := by
    induction S using Finset.induction_on with
    | empty => simp [touched]
    | insert r S _ ih =>
      intro many
      by_cases enough : #C < 4 * #(L.touched C S)
      · exact (ih enough).imp fun M h => ⟨h.1.trans (subset_insert _ _), h.2⟩
      by_cases alone : #C < 4 * #(L.touched C {r})
      · exact ⟨{r}, by simp, alone, hC.card_touched_singleton r⟩
      have : #(L.touched C (insert r S)) ≤ #(L.touched C {r}) + #(L.touched C S) :=
        (card_le_card fun u => by simp [touched]; grind).trans (card_union_le _ _)
      exact ⟨_, Subset.refl _, many, by omega⟩
  have whole : L.touched C T = C := filter_true_of_mem fun u hu => (all u hu).imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨M, hM, many, half⟩ := grow T (by have := hC.one_lt; rw [whole]; omega)
  exact ⟨M, (Nat.mul_le_mul_right ζ (card_le_card hM)).trans
    (card_mul_le_of_disjoint apart (fun u hu => large u (sub hu)) fun _ _ => subset_univ _),
    _, filter_subset _ _, many, hC.halves_touched half⟩

end HasBlocks
end SymmetricActions.LocalSymmetries
