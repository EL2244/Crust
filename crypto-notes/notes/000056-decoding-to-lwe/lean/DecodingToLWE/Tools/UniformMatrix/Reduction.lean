import DecodingToLWE.Tools.UniformMatrix.Hybrids

/-! # Making a matrix uniform: the reduction (Lemma 7.8)

The three maps of the file `Hybrids` are efficient, so neighbouring hybrids are indistinguishable. -/

noncomputable section
namespace DecodingToLWE
open Classical ColumnHybrids
local prefix:max "#" => Fintype.card
variable (B : Prims) (C G K I J : Type) [Layout C] [AddCommGroup G] [Finite G] [Layout G] [AddCommGroup K] [Finite K] [Layout K]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (𝒞 : Law C)

omit [Nonempty I] in
/-- The subset sum is independent of the side information, so a reduction can draw that itself. -/
theorem ColumnHybrids.plainSum_of_subsetSum : Tight B (subsetSumIn K I J).adv (plainSum K I J 𝒞).adv (cells C) := by
  refine .of_maps (f := fun v => 𝒞 >>= fun x => pure (x, v)) (by wire; cost) ?_ ?_ <;>
  · rw [bind_comm]
    refine ext_ex fun T => ?_
    simp only [knapsack, vsUniform, oneFromEach, plainSum, givenColumns, ex_bind, ex_map, ex_pure, sum_pick_smul, ex_unif_pair]

/-- **Lemma 7.8.** If the noisy codewords are pseudorandom and sparse subset sum is hard in the group `K` of their secrets,
then sparse subset sum is hard in `G` once a copy of the errors is added for each list. The noisy codewords are used twice for
each column, and the subset sum once. -/
theorem uniform_columns (Θ : C → K →+ G) (φ : I → C → Law G) (c : ℕ) (hG : Adds G B c) (hK : Adds K B c)
    (hΘ : Fn B (fun p : C × K => Θ p.1 p.2) c) (hφ : ∀ i, Prog B (φ i) c) (hC : cells C ≤ c) :
    ReducesFrom B (andOneMore (fun i => ⟨(noisyCodeword 𝒞 Θ (φ i)).adv⟩) ⟨(subsetSumIn K I J).adv⟩) (noisySum 𝒞 J φ).adv
      (100 * (#I * #J + 1) * (#I + 1) * (c + #J + 1)) fun ε => 2 * #J * ∑ i, ε (some i) + ε none := by
  let P := andOneMore (fun i => ⟨(noisyCodeword 𝒞 Θ (φ i)).adv⟩) ⟨(subsetSumIn K I J).adv⟩
  -- Every step costs at most `b`.
  obtain ⟨b, hb⟩ : ∃ b, b = 10 * (#J + 1) * (#I + 1) * (c + cells G + cells K + #J + 1) := ⟨_, rfl⟩
  have total : b + b ≤ 100 * (#I * #J + 1) * (#I + 1) * (c + #J + 1) := by
    have lists : #J ≤ #I * #J := Nat.le_mul_of_pos_left _ Fintype.card_pos
    have : b ≤ 10 * (#I * #J + 1) * (#I + 1) * (5 * (c + #J + 1)) :=
      hb ▸ Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by have := hG.size; have := hK.size; omega)
    exact (Nat.add_le_add this this).trans (le_of_eq (by ring))
  have shifting : Prog B (shiftLists (I := I) (J := J) Θ) (#I * #J * (c + 1) + #I * (c + cells G) + 3 * c) := by
    unfold shiftLists; wire [hG.add, hG.sub, hG.total I, hΘ]; cost
  -- A whole matrix of noisy codewords looks uniform, by one step for each column.
  have columns := (ReducesFrom.pis (B := B) (P := P) (𝒜 := 𝒞) (μ := fun p : I × J => codeword Θ φ p.1) (ν := fun _ _ => unif G)
    (c := 0) (d := 3 * c + cells K + cells G) (l := fun p ε => ε (some p.1))
    (fun p => by unfold codeword; wire [hG.add, hΘ, hφ]; omega) (fun _ => (Prog.draw _).le (by omega))
    fun p => by rw [← noisyCodeword_eq]; exact .self (P := P) (some p.1)).cost (d := b) (by rw [hb]; cost)
  have sum : ReducesFrom B P (Decision.mk (plainSum K I J 𝒞).real (plainSum K I J 𝒞).random).adv b (· none) :=
    (ReducesFrom.of_reduces (P := P) none (plainSum_of_subsetSum B C K I J 𝒞)).cost (hC.trans (by rw [hb]; cost))
  have h₀₁ := columns.symm.laws (d := b) (plant Θ φ) (by
      have selected (j : J) : Fn B (fun k : J => decide (j = k)) (#J + 2) := Fn.tableCell _
      unfold plant joint; wire [shifting, hG.sub, hK.total I, hΘ, hφ, selected]; rw [hb]; cost)
    (plant_uniform 𝒞 Θ φ) rfl
  have h₁₂ := sum.laws (d := b) (fromSubsetSum Θ φ) (by unfold fromSubsetSum; wire [shifting, hG.sub, hΘ, hφ]; rw [hb]; cost)
    (fromSubsetSum_real 𝒞 Θ φ) (fromSubsetSum_random 𝒞 Θ φ)
  have h₂₃ := columns.laws (d := b) (blank Θ) (by unfold blank; wire [shifting]; rw [hb]; cost) rfl (blank_uniform 𝒞 Θ φ)
  refine ((h₀₁.tri h₁₂).tri h₂₃).le total fun ε => le_of_eq ?_
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end DecodingToLWE
