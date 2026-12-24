import ThreeXors.Pads.TwoPartDecomposition.ServedMaps

/-! Pairs of blocks are arranged in groups, and one block is chosen from each pair. Distinct choices give sets that
are far apart, and every small set lies in an even number of those obtained by varying one group
(`exists_pairs_of_blocks`). This gives one step of the descent for the bilinear mask (`Served.exists_step`). -/

open scoped Classical

noncomputable section

namespace Pke.NormalForm

open Finset

/-- The set `O` consists of `m` groups, each of `o` pairs of blocks, each block of `o` places. A vector `χ`
selects one block from every pair, and `P χ` is the union of the blocks not selected. -/
theorem exists_pairs_of_blocks {σ : Type} [DecidableEq σ] {m o : ℕ} (O : Finset σ) (hO : O.card = m * o * 2 * o) :
    ∃ P : (Fin m × Fin o → Bool) → Finset σ, (∀ χ, P χ ⊆ O) ∧ (∀ χ χ', χ ≠ χ' → o ≤ (P χ \ P χ').card) ∧
      ∀ (g : Fin m) (T : Finset σ), T.card < o →
        ∑ χ with (∀ x : Fin m × Fin o, x.1 ≠ g → χ x = false), (if T ⊆ P χ then (1 : F2) else 0) = 0 := by
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := (Fin m × Fin o) × Bool × Fin o) (s := O)
    (by simp [hO, mul_assoc])
  let P (χ : Fin m × Fin o → Bool) : Finset σ := Finset.map e {y | y.2.1 ≠ χ y.1}
  have hP (χ y) : e y ∈ P χ ↔ y.2.1 ≠ χ y.1 := by simp [P]
  refine ⟨P, fun χ j hj => ?_, fun χ χ' h => ?_, fun g T hT => ?_⟩
  · obtain ⟨y, -, rfl⟩ := mem_map.1 hj
    exact he ⟨y, rfl⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    refine le_trans (by simp) (card_le_card_of_injOn (s := univ) (fun j : Fin o => e (x, χ' x, j))
      (fun j _ => ?_) fun j _ j' _ hj => by simpa using hj)
    simpa [hP] using hx.symm
  · -- the group has a pair disjoint from `T`; swapping the blocks of that pair is a fixed-point-free involution
    obtain ⟨c, hc⟩ : ∃ c : Fin o, ∀ y, e ((g, c), y) ∉ T := by
      by_contra hc
      push Not at hc
      choose y hy using hc
      have h := card_le_card_of_injOn (s := univ) (fun c => e ((g, c), y c)) (fun c _ => hy c)
        fun c _ c' _ h => by simpa using congrArg (·.1.2) (e.injective h)
      simp only [card_univ, Fintype.card_fin] at h
      omega
    let flip (χ : Fin m × Fin o → Bool) := Function.update χ (g, c) (!χ (g, c))
    have hflip (χ) : flip (flip χ) = χ := by simp [flip]
    have hsub (χ) (h : T ⊆ P χ) : T ⊆ P (flip χ) := fun j hj => by
      obtain ⟨y, hy, rfl⟩ := mem_map.1 (h hj)
      have hne : y.1 ≠ (g, c) := fun hy => hc y.2 (hy ▸ hj)
      simpa [hP, flip, hne] using hy
    refine sum_involution (fun χ _ => flip χ) (fun χ _ => ?_) (fun χ _ _ h => ?_) (fun χ hχ => ?_)
      fun χ _ => hflip χ
    · rw [if_congr (⟨fun h => hflip χ ▸ hsub _ h, hsub χ⟩ : T ⊆ P (flip χ) ↔ T ⊆ P χ) rfl rfl, ZModModule.add_self]
    · simpa [flip] using congrFun h (g, c)
    · simp only [mem_filter, mem_univ, true_and] at hχ ⊢
      intro x hx
      have hne : x ≠ (g, c) := fun h => hx (h ▸ rfl)
      simp [flip, hne, hχ x hx]

variable {J T W R : Type} [Finite J] [CommRing R] [Algebra F2 R] [Add W] {B : T → (J → F2) → W}

/-- The determinant step for sums over the vectors with support in a single group. The products
`A P * Γ P'` are served when the two sets are far apart, and `A P * Γ P` is a sum of terms indexed by
subsets of `P`, where the terms of the large subsets are served. -/
theorem Served.exists_step {σ D : Type} [DecidableEq σ] {n o G : ℕ} (O : Finset σ)
    (hO : O.card = (2 * 2 ^ n - 2) * o * 2 * o)
    (e : (J → F2) → R) (he : DegLE e 1) (ρ : J → R →ₗ[F2] R)
    (hρ : ∀ p μ u, ρ p (μ ^ 2 ^ n * e u) = μ * algebraMap F2 R (u p))
    (A : Finset σ → (J → F2) → R) (hA : ∀ P, DegLE (A P) 1) (Γ : Finset σ → T → R)
    (s : Finset D) (supp : D → Finset σ) (M : D → T → (J → F2) → R)
    (h₁ : ∀ P ⊆ O, ∀ P' ⊆ O, o ≤ (P \ P').card → Served B G fun t u => A P u * Γ P' t)
    (h₂ : ∀ P ⊆ O, ∀ t u, A P u * Γ P t = ∑ d ∈ s with supp d ⊆ P, M d t u)
    (h₂' : ∀ d ∈ s, o ≤ (supp d).card → Served B G (M d))
    (h₃ : ∀ P ⊆ O, Served B G fun t u => e u * Γ P t) :
    ∃ P ⊆ O, Served B (2 * 2 ^ n * G + 1) fun t u => A P u * Γ P t := by
  obtain ⟨P, hPO, hPP, hP⟩ := exists_pairs_of_blocks O hO
  -- the vectors with support in group `g`, together with the disjoint sets `Ξ r`
  let Z (g : Fin (2 * 2 ^ n - 2)) : Finset (Fin (2 * 2 ^ n - 2) × Fin o → Bool) := {χ | ∀ x, x.1 ≠ g → χ x = false}
  let Ξ (r : Option (Fin (2 * 2 ^ n - 2))) := r.elim {fun _ => false} fun g => (Z g).erase fun _ => false
  have hΞ : ∀ r r' χ, χ ∈ Ξ r → χ ∈ Ξ r' → r = r' := by
    rintro (_ | g) (_ | g') χ h h'
    · rfl
    · exact absurd (mem_singleton.1 h) (ne_of_mem_erase h')
    · exact absurd (mem_singleton.1 h') (ne_of_mem_erase h)
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 (ne_of_mem_erase h)
      have hg {g} (h : χ ∈ Ξ (some g)) : x.1 = g :=
        by_contra fun hg => hx ((mem_filter.1 (mem_of_mem_erase h)).2 x hg)
      rw [← hg h, ← hg h']
  -- products for two distinct vectors, and the squares summed over one group
  have hoff (X Y : Finset (Fin (2 * 2 ^ n - 2) × Fin o → Bool)) :
      Served B G fun t u => ∑ χ ∈ X, ∑ χ' ∈ Y.erase χ, A (P χ) u * Γ (P χ') t :=
    Served.sum _ fun χ _ => Served.sum _ fun χ' h =>
      h₁ _ (hPO χ) _ (hPO χ') (hPP _ _ (ne_of_mem_erase h).symm)
  have hdiag (g) : Served B G fun t u => ∑ χ ∈ Z g, A (P χ) u * Γ (P χ) t := by
    have h (t u) : ∑ χ ∈ Z g, A (P χ) u * Γ (P χ) t =
        ∑ d ∈ s, (∑ χ ∈ Z g, if supp d ⊆ P χ then (1 : F2) else 0) • M d t u := by
      simp only [h₂ _ (hPO _), sum_filter, sum_smul, ite_smul, one_smul, zero_smul]
      exact sum_comm
    simp only [h]
    refine Served.sum _ fun d hd => ?_
    rcases le_or_gt o (supp d).card with hlarge | hsmall
    · exact (h₂' d hd hlarge).map (LinearMap.lsmul F2 R _)
    · simpa only [Z, hP g _ hsmall, zero_smul] using Served.zero G
  refine ⟨P fun _ => false, hPO _, Served.step (ι := Option (Fin (2 * 2 ^ n - 2))) ?_ e he ρ hρ
    (fun r u => ∑ χ ∈ Ξ r, A (P χ) u) (fun r => .sum _ fun χ _ => hA _)
    (fun r t => ∑ χ ∈ Ξ r, Γ (P χ) t) _ (fun r r' => ?_) fun r => ?_⟩
  · have := Nat.one_le_two_pow (n := n)
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  · simp only [sum_mul_sum]
    by_cases hr : r = r'
    · subst hr
      simp only [ite_true]
      rcases r with _ | g
      · simpa [Ξ, ZModModule.add_self] using Served.zero G
      · convert (hoff (Ξ (some g)) (Ξ (some g))).add (hdiag g) using 3 with t u
        have h0 : (fun _ => false) ∈ Z g := by simp [Z]
        rw [← sum_erase_add _ _ h0, ← add_assoc]
        exact congrArg (· + _) ((sum_congr rfl fun χ hχ => (sum_erase_add _ _ hχ).symm).trans sum_add_distrib)
    · simp only [ite_eq_right hr, add_zero]
      convert hoff (Ξ r) (Ξ r') using 3 with t u
      exact sum_congr rfl fun χ hχ => by rw [erase_eq_of_notMem fun h => hr (hΞ _ _ χ hχ h)]
  · simp only [mul_sum]
    exact Served.sum _ fun χ _ => h₃ _ (hPO χ)

end Pke.NormalForm
