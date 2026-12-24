import NumberPartitioning.WorstCase.Hashing

/-!
# Step 3: any `r` combined elements are likely to have a small relation

They have `D ^ r` combinations with coefficients in `[0, D)`. All of these are still small in two ways, and there are fewer
than `D ^ r` such residues, so two of them are equal.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset

variable {q r D K : ℕ}

/-- What lattice reduction provides: if there is a relation with coefficients up to `D`, it finds one with coefficients up to
`K`. -/
def FindsRelations (D : ℕ) (find : (Fin r → ZMod q) → Fin r → Coeff K) : Prop :=
  ∀ (y : Fin r → ZMod q) (z : Fin r → Coeff D), IsRelation y z → IsRelation y (find y)

theorem exists_relation_of_small [NeZero q] {ℓ : AddGroupSeminorm (ZMod q)} (few : #(unitBall ℓ) < D ^ r)
    {y : Fin r → ZMod q} (small : ∀ i, ℓ (y i) ≤ 1 / (r * D)) : ∃ z : Fin r → Coeff D, IsRelation y z := by
  let value (c : Fin r → Fin D) : ZMod q := combination (fun i => (⟨(c i).val, by omega⟩ : Coeff D)) y
  have inside (c : Fin r → Fin D) : value c ∈ unitBall ℓ :=
    (mem_unitBall ℓ).2 <| (seminorm_combination_le ℓ _ small).trans <| by
    rw [Fintype.card_fin, ← mul_assoc, mul_one_div]
    exact div_self_le_one _
  obtain ⟨c, -, c', -, ne, same⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s := univ) (f := value) (by simpa using few) fun c _ => mem_coe.2 (inside c)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨fun i => ⟨(c i).val - (c' i).val, by omega⟩, ⟨i, by dsimp only; omega⟩, ?_⟩
  simpa only [value, combination, Int.cast_sub, sub_mul, sum_sub_distrib] using sub_eq_zero.2 same

/-- **Step 3.** With probability `1 / 2`, lattice reduction finds a relation among `r` confined elements. -/
theorem small_relation_is_found [Fact q.Prime] {μ : Law (ZMod q)} {find : (Fin r → ZMod q) → Fin r → Coeff K}
    (confined : IsConfined μ D r) (finds : FindsRelations D find) :
    1 / 2 ≤ (μ.iid (Fin r)).pr fun y => IsRelation y (find y) := by
  obtain ⟨ℓ, few, rarely⟩ := confined
  have fails : ((μ.iid (Fin r)).pr fun y => ¬IsRelation y (find y)) ≤ 1 / 2 :=
    calc _ ≤ (μ.iid (Fin r)).pr fun y => ∃ i, 1 / (r * D) < ℓ (y i) := Law.pr_mono _ fun y missed => by
          by_contra! small
          obtain ⟨z, hz⟩ := exists_relation_of_small few small
          exact missed (finds y z hz)
      _ ≤ Fintype.card (Fin r) * (1 / (2 * r)) :=
          Law.pr_exists_le_card_mul_const _ fun i =>
            (Law.pr_pi_apply (fun _ : Fin r => μ) i fun y => 1 / (r * D) < ℓ y).trans_le rarely
      _ = r / r / 2 := by rw [Fintype.card_fin]; ring
      _ ≤ 1 / 2 := by linarith [div_self_le_one (r : ℝ)]
  rw [Law.pr_not] at fails
  linarith

end NumberPartitioning.WorstCase
