import ThreeXors.GeneralTheorem.ExplicitTree.TreeAndStatements
import ThreeXors.Pads.FewerFactors.ManyFactorsToFew
import ThreeXors.Pads.TwoPartDecomposition.HalvingTheDegree

/-! # Three ingredients of Proposition 18.25

A product of many blind factors reduces to products of few (`players`, Proposition 18.20). A number g is chosen for
which Theorem 18.17 handles those few. And if a pseudorandom array splits at every inner node, then the tree has pads
(`holdsK`, Lemma 18.12). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Finset Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Node Pke.Halving Pke.Halving.Bx

/-- This bounds the number of cylinder intersections that Q rounds produce from a product of T factors (Lemma 18.22). -/
theorem cylinder_count_le {T Q : ℕ} (h : Q ≤ T) :
    Q * (2 ^ T * (4 * (32 * (Q + 1) ^ 2)) ^ T) ≤ 2 ^ (256 * (T + 1) ^ 3) := by
  have a : Q + 1 ≤ 2 ^ T := Nat.lt_of_le_of_lt h T.lt_two_pow_self
  have b : 4 * (32 * (Q + 1) ^ 2) ≤ 2 ^ (7 + T * 2) := by
    have := pow_le_pow_mul a 2
    rw [pow_add]; omega
  refine (Nat.mul_le_mul (Q.le_succ.trans a) (Nat.mul_le_mul_left _ (pow_le_pow_mul b T))).trans ?_
  rw [← pow_add, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have : 256 * (T + 1) ^ 3 = T + (T + (7 + T * 2) * T) + (256 * T ^ 3 + 766 * T ^ 2 + 759 * T + 256) := by ring
  omega

/-- A form of Proposition 18.20. Up to leftovers, a product of T < 2^Q blind factors is a sum of 2^(256 (T + 1)³)
products of at most 32 (Q + 1)³ blind factors. This costs a factor 2^(256 (Q + 1)³) in the number of columns. -/
theorem players (L : Type) [Fintype L] (Q : ℕ) (hQ : Fintype.card L < 2 ^ Q) (le : Q ≤ Fintype.card L) :
    ∃ (Pl : Type) (_ : Fintype Pl) (_ : Nonempty Pl), Fintype.card Pl ≤ 32 * (Q + 1) ^ 3 ∧
      Players L Pl (2 ^ (256 * (Q + 1) ^ 3)) (256 * (Fintype.card L + 1) ^ 3) := by
  obtain ⟨n1, n2, n3⟩ := nums hQ
  have n4 := cylinder_count_le le
  have e : (Q + 1) * (32 * (Q + 1) ^ 2) = 32 * (Q + 1) ^ 3 := by ring
  have u0 : 0 < (Q + 1) ^ 2 := Nat.pow_pos Q.succ_pos
  generalize (Q + 1) ^ 2 = u at n1 n2 n3 n4 e u0
  -- The new factors are indexed by a round and an element of a set with 32 u elements. Each old factor l has a subset
  -- `R l` of this set, and these subsets overlap little.
  have : Nonempty (Fin (2 * u) × Fin 16) := ⟨⟨0, by omega⟩, 0⟩
  have hA : Fintype.card (Fin (2 * u) × Fin 16) = 32 * u := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨R, hR, hRR⟩ := exists_sets_inter_lt (L := L) (u := u) n1
  refine ⟨Fin (Q + 1) × Fin (2 * u) × Fin 16, inferInstance, inferInstance,
    by rw [Fintype.card_prod, hA, Fintype.card_fin, e], fun X _ _ G P c t col H hG hH hP hn => ?_⟩
  -- A rule D for which products of few translated factors are leftovers (Lemma 18.23).
  obtain ⟨D, hD, hM⟩ := exists_rule (t₀ := t) hG u0 hR hRR n2 col hP (by
    rw [hA]
    refine le_trans ?_ ((Nat.mul_le_mul_right _ n3).trans hn)
    rw [mul_assoc (2 ^ _)]
    refine Nat.mul_le_mul_left _ ?_
    have : deg (Fintype.card L) Q * (#G + Fintype.card L + 1) ≤
        deg (Fintype.card L) Q * (#G + Fintype.card L + t + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [add_mul (deg _ _), one_mul]
    omega)
  -- Up to such products, the product of all factors is a short sum of cylinder intersections (Lemma 18.22).
  refine ⟨D, hD, fun h hh => ?_⟩
  obtain ⟨B, hB, mem⟩ := exists_prodSum_add_mem_vals_pow startSt halveSt roundsSt hQ hG hH R h
  rw [hA] at hB
  obtain ⟨g, free, sum⟩ := (hB.mono n4).exists_fin
  rw [sum] at mem
  exact ⟨g, free, hM h hh _ mem⟩

/-- The number g of copies in the proof of Proposition 18.25. With h = 2, Theorem 18.17 handles g² ≥ 32 P factors, and
its costs in columns and in products are at most 2^(256 P). Compare (18.4). -/
theorem exists_number_of_copies {P : ℕ} (hP : 1 ≤ P) :
    ∃ g, 2 ≤ g ∧ 32 * P ≤ g ^ 2 ∧ 4 * g ^ ((g + 1) * 2 + 2) * g ≤ 2 ^ (256 * P) ∧ 3 * 2 ^ g ≤ 2 ^ (256 * P) := by
  have a : Nat.sqrt (32 * P) * Nat.sqrt (32 * P) ≤ 32 * P := Nat.sqrt_le _
  have b : 32 * P < (Nat.sqrt (32 * P) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have c : 5 ≤ Nat.sqrt (32 * P) := Nat.le_sqrt.2 (by omega)
  generalize Nat.sqrt (32 * P) = s at *
  have d : 5 * s ≤ s * s := Nat.mul_le_mul_right s c
  refine ⟨s + 1, by omega, b.le, ?_, ?_⟩
  · rw [mul_assoc, ← pow_succ]
    refine (Nat.mul_le_mul_left 4 (pow_le_pow_mul (show s + 1 ≤ 2 ^ s from s.lt_two_pow_self) _)).trans ?_
    refine (pow_add 2 2 _).ge.trans (Nat.pow_le_pow_right two_pos ?_)
    have : s * ((s + 1 + 1) * 2 + 2 + 1) = 2 * (s * s) + 7 * s := by ring
    omega
  · refine le_trans (by rw [pow_add 2 2]; omega) (Nat.pow_le_pow_right two_pos (show 2 + (s + 1) ≤ _ by omega))

open System in
/-- **Lemma 18.12.** Suppose that each inner node has a pseudorandom array that is a sum of products at the given cuts,
up to leftovers that are blind to the paths of nodes one step deeper. Then every truncated tree has pads. The mask
absorbs the deepest leftovers, and the tables of each depth absorb the leftovers of the depth above. -/
theorem holdsK {Nd : Type} {C : Codes} {X : Type} [Fintype Nd] [Fintype X] [DecidableEq X] {σ : System Nd C X}
    {J : Type} [Fintype J] {e idx s : ℕ} {ε : ℝ}
    (h : ∀ ν, σ.depth ν < σ.last → ∀ (D : Finset X) (S : J → Finset X),
      ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (f : Ω → V idx × V idx → Table X) (P Q : Ω → J → V idx → Table X),
        Pseudorandom s ε f ∧ (∀ k j a, P k j a ∈ Bl (D ∪ (σ.la ν \ S j))) ∧
        (∀ k j a, Q k j a ∈ Bl (D ∪ (σ.la ν ∩ S j))) ∧
        ∀ k i, (fun x => f k i (zeroOn (D ∪ σ.path ν) x)) + ∑ j, P k j i.1 * Q k j i.2 ∈
          ⨆ (ν' : Nd) (_ : σ.depth ν' = σ.depth ν + 1), Bl (D ∪ σ.path ν'))
    (he : e ≤ σ.last) : HoldsK (σ.padTree J e 0) idx s (Fintype.card (σ.Inner e) * ε) := by
  classical
  intro D S
  -- A key of the pad consists of one key for each inner node.
  choose Ω fin ne f P Q hf hP hQ rest using fun o : σ.Inner e => h o (o.2.trans_le he) D fun j => S (o, j)
  refine ⟨∀ o, Ω o, inferInstance, inferInstance, fun k y a => P y.1 (k y.1) y.2 a, fun k y b => Q y.1 (k y.1) y.2 b,
    fun k y a => hP y.1 _ y.2 _, fun k y b => hQ y.1 _ y.2 _, ?_⟩
  -- The leftovers of a node lie in the space of the masks and those of deeper nodes.
  let M := (σ.padTree J e 0).mask D
  have next (o : σ.Inner e) : (⨆ (ν : Nd) (_ : σ.depth ν = σ.depth o + 1), Bl (D ∪ σ.path ν)) ≤
      M ⊔ ⨆ (o' : σ.Inner e) (_ : σ.depth o < σ.depth o'), Bl (D ∪ σ.path o') := iSup₂_le fun ν hν => by
    by_cases hνe : σ.depth ν < e
    · exact le_sup_of_le_right (le_iSup₂_of_le ⟨ν, hνe⟩ (hν ▸ Nat.lt_succ_self _) le_rfl)
    · exact le_sup_of_le_left (le_iSup_of_le ⟨ν, by have := o.2; omega⟩ le_rfl)
  -- All these spaces together make up `Bl D`, since the root has the empty path.
  have all : (M ⊔ ⨆ o : σ.Inner e, Bl (D ∪ σ.path o)) = Bl D := by
    refine le_antisymm (sup_le (iSup_le fun _ => Bl_antitone Finset.subset_union_left)
      (iSup_le fun _ => Bl_antitone Finset.subset_union_left)) ?_
    have root : Bl D ≤ Bl (D ∪ σ.path σ.root) := by rw [σ.path_root, Finset.union_empty]
    rcases e.eq_zero_or_pos with rfl | pos
    · exact le_sup_of_le_left (le_iSup_of_le ⟨σ.root, σ.depth_root⟩ root)
    · exact le_sup_of_le_right (le_iSup_of_le ⟨σ.root, σ.depth_root.trans_lt pos⟩ root)
  -- A hybrid argument climbs the tree (Lemma 12.23).
  have main := indist_unifOn_of_triangular (M := .pi Set.univ fun _ : V idx × V idx => M)
    (fun o : σ.Inner e => σ.depth o) (R := fun o k i => ∑ j, P o k j i.1 * Q o k j i.2)
    (fun o => indist_unifOn_Bl (hf o) (D ∪ σ.path o)) fun o k => by
      simp only [← pi_iSup, ← pi_sup]
      exact fun i _ => next o (by simpa [CharTwo.sub_eq_add, add_comm] using rest o k i)
  rw [← pi_iSup, ← pi_sup, law_prod] at main
  simp only [all] at main
  rw [unifOn_pi, law_prod]
  convert main using 3 with k
  refine (law_comp_congr (unifOn_pi fun _ : V idx × V idx => M) fun u i => u i + ∑ y : σ.Inner e × J,
    P y.1 (k y.1) y.2 i.1 * Q y.1 (k y.1) y.2 i.2).trans (law_congr fun u => funext fun i => ?_)
  simp [Fintype.sum_prod_type]

end Pke.GeneralProof
