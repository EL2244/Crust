import Vrf.Lattice.Proof.Correct.Plan
/-! The end of the walk. -/
namespace Vrf.Lattice.Coding
variable {P : Params}

theorem moved_fst (S : Secrets P) (γ : Fin P.T → ℤ) (y : State P) : (moved S γ y).1 = y.1 + γ := by
  funext j
  simp [moved, move, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
theorem moved_update (S : Secrets P) {γ : Fin P.T → ℤ} {j : Fin P.T} (h : γ j = 0) (ε : ℤ) (y : State P) :
    moved S (Function.update γ j ε) (y : State P) = moved S γ (y + ε • move S j) := by
  have : Function.update γ j ε = γ + Pi.single j ε := by
    funext i; by_cases e : i = j
    · subst e; simp [h]
    · simp [e]
  simp only [moved, this, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  abel
theorem walkEnd : WalkEnd := fun P rule S ch u y y' h => by
  suffices ∃ γ, y' = moved S γ y ∧ ∀ j, |γ j| ≤ 1 ∧ (γ j ≠ 0 ↔ j ∈ List.finRange P.T ∧ ch j ≠ 0) by
    obtain ⟨γ, rfl, k⟩ := this
    exact ⟨γ, rfl, moved_fst .., by simpa using k⟩
  unfold walk at h
  have hn := List.nodup_finRange P.T
  generalize List.finRange P.T = l at h hn
  induction l generalizing y with
  | nil => exact ⟨0, by simpa [moved] using h.symm, by simp⟩
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    rw [List.foldlM_cons] at h
    obtain ⟨y₁, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨γ, rfl, hγ⟩ := ih y₁ h2 hn
    have h0 : γ j = 0 := by by_contra e; exact hj ((hγ j).2.1 e).1
    by_cases hc : ch j = 0
    · rw [if_pos hc] at h1; cases h1
      refine ⟨γ, rfl, fun i => ⟨(hγ i).1, (hγ i).2.trans ?_⟩⟩
      by_cases e : i = j <;> simp [e, hc]
    · obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℤ, |ε| = 1 ∧ y₁ = y + ε • move S j := by
        rw [if_neg hc] at h1
        dsimp only at h1
        split at h1 <;> cases h1
        · exact ⟨_, by split_ifs <;> rfl, rfl⟩
        · exact ⟨-if 0 ≤ inner y (move S j) then 1 else -1, by split_ifs <;> rfl, by rw [neg_smul, sub_eq_add_neg]⟩
      refine ⟨_, (moved_update S h0 ε y).symm, fun i => ?_⟩
      by_cases e : i = j
      · subst e; simp [hε, hc]; rintro rfl; simp at hε
      · simpa [e] using hγ i
end Vrf.Lattice.Coding
