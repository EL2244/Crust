import ThreeXors.Background.Probability.ChernoffForUnequalProbabilities
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Pads.TwoPartDecomposition.ParityCheckMatrices

/-! # Sample sets

A form of Lemma 17.9 (`tileSt`). For l and W large enough and |P| ≥ 4^l, there are 128 l W sample sets in P × [W], each
the graph of a map from P to [W]. Every subset Z of density at least 2^-(l+1) meets all but an eighth of them in at
least |Z| / (32 W) elements. -/

open scoped Classical

noncomputable section
namespace Pke.Halving
open Finset Pke.LookupMatrices

/-- Choose the maps at random. For a dense set and more than an eighth of the sample sets, the Chernoff bound makes it
unlikely that they meet in few points in all. A union bound over these choices finishes the proof. -/
theorem tileSt : SampleSetsExist := by
  intro P _ _ l W hl hP hW
  classical
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have e4 : 4 ^ l = 2 ^ (2 * l) := by rw [pow_mul]; rfl
  have ll : l < 2 ^ l := Nat.lt_two_pow_self
  have : Nonempty (Fin W) := ⟨⟨0, by omega⟩⟩
  have cM : Fintype.card (P × Fin W) = Fintype.card P * W := by rw [Fintype.card_prod, Fintype.card_fin]
  have W1 : 4 ^ l * W ≤ Fintype.card P * W := Nat.mul_le_mul_right _ hP
  generalize Fintype.card P * W = M at *
  generalize hN : 128 * l * W = N
  -- A dense set has at least y points, and y is large.
  obtain ⟨y, hy⟩ : ∃ y, y = M / 2 ^ (l + 1) := ⟨_, rfl⟩
  have y1 : 2 ^ (l + 1) * y ≤ M := hy ▸ Nat.mul_div_le _ _
  have y2 : M < 2 ^ (l + 1) * (y + 1) := hy ▸ Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)
  have y3 : 2 ^ (l + 2) ≤ y := hy ▸ (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by
    rw [← pow_add, show l + 2 + (l + 1) = 2 * l + 3 by omega, pow_add, ← e4]
    exact (Nat.mul_le_mul_left _ (show 2 ^ 3 ≤ W from hW)).trans W1)
  have y4 : M + 1 ≤ 2 ^ y := by
    have b := y3
    rw [pow_add] at b
    obtain ⟨r, rfl⟩ : ∃ r, y = l + 1 + (r + 1) := ⟨y - (l + 2), by omega⟩
    have : r < 2 ^ r := Nat.lt_two_pow_self
    rw [pow_add 2 (l + 1)]
    exact le_trans y2 (Nat.mul_le_mul_left _ (by rw [pow_succ]; omega))
  -- The bad event: some dense set Z and some n > N / 8 sample sets meet in few points in all.
  let hit (Z : Finset (P × Fin W)) (A : Finset (Fin N)) (p : Fin N × P) (w : Fin W) : Prop := p.1 ∈ A ∧ (p.2, w) ∈ Z
  obtain ⟨n, hn⟩ : ∃ n, n = N / 8 + 1 := ⟨_, rfl⟩
  have rare : Rare 1 fun ω : Fin N × P → Fin W => ∃ s ∈ (range (M + 1)).filter fun s => M ≤ 2 ^ (l + 1) * s,
      ∃ Z ∈ univ.filter fun Z : Finset (P × Fin W) => #Z = s, ∃ A ∈ univ.filter fun A : Finset (Fin N) => #A = n,
        #(univ.filter fun p => hit Z A p (ω p)) ≤ n * s / (32 * W) := by
    -- A union bound over the size of Z, over Z and over the sample sets A.
    refine Rare.exists_mem (k := y) _ ((card_filter_le _ _).trans (by rwa [card_range])) fun s hs => ?_
    have hs := (mem_filter.1 hs).2
    have ys : y ≤ s := Nat.le_of_mul_le_mul_left (y1.trans hs) (Nat.two_pow_pos _)
    refine Rare.exists_mem (k := s * (l + 1 + 2)) _
      (le_trans (card_le_card fun Z hZ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hZ).2.le⟩)
      (ballSt (P × Fin W) (l + 1) s (cM.trans_le hs))) fun Z hZ => ?_
    refine Rare.exists_mem (k := N) _ ((card_le_univ _).trans (by simp)) fun A hA => chern (hit Z A) ?_
    have hZ := (mem_filter.1 hZ).2
    have hA := (mem_filter.1 hA).2
    -- The expected number of common points is n #Z / W, enough for the Chernoff bound.
    obtain ⟨z, hz⟩ : ∃ z, z = #(univ.filter fun q : P × Fin W => q ∈ Z) := ⟨_, rfl⟩
    have tot : ∑ p, #(univ.filter (hit Z A p)) = n * z := by
      rw [← hA, hz, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, ← smul_eq_mul, ← sum_const,
        ← Fintype.sum_ite_mem A]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [ite_eq_left hi]
        exact sum_congr rfl fun j _ => by rw [card_filter]; simp only [hit, hi, true_and]
      · rw [ite_eq_right hi]
        exact sum_eq_zero fun j _ => by rw [card_filter]; simp only [hit, hi, false_and, ite_false, sum_const_zero]
    have zz : s ≤ 2 * z := by
      have : #Z ≤ z := hz ▸ card_le_card fun q hq => mem_filter.2 ⟨mem_univ _, hq⟩
      omega
    rw [tot, Fintype.card_fin]
    refine tile_num hl (le_trans (Nat.two_pow_pos _) (y3.trans ys)) ys (by omega) hN.le ?_ ?_ zz
    · refine Nat.le_of_mul_le_mul_left (le_trans ?_ (W1.trans hs)) (Nat.two_pow_pos (l + 1))
      rw [← mul_assoc, e4, show 512 = 2 ^ 9 by norm_num, ← pow_add]
      exact Nat.mul_le_mul_right _ (pw (by omega))
    · exact le_trans (le_of_eq (by ring)) (Nat.div_mul_le_self (n * s) (32 * W))
  -- Outside the bad event, no n sample sets can all fall short.
  obtain ⟨ω, hω⟩ := exists_not_of_rare rare
  refine ⟨fun i p => ω (i, p), fun Z hZ => ?_⟩
  by_contra many
  beta_reduce at many
  obtain ⟨A, sub, hA⟩ := exists_subset_card_eq (n := n) (s := univ.filter fun i : Fin N =>
    #(univ.filter fun p => (p, ω (i, p)) ∈ Z) * (32 * W) < #Z) (by omega)
  refine hω ⟨#Z, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le ((card_le_univ _).trans_eq cM)), hZ⟩, Z,
    mem_filter.2 ⟨mem_univ _, rfl⟩, A, mem_filter.2 ⟨mem_univ _, hA⟩, (Nat.le_div_iff_mul_le (by omega)).2 ?_⟩
  rw [card_filter, Fintype.sum_prod_type, sum_mul, ← hA, ← smul_eq_mul #A, ← sum_const, ← Fintype.sum_ite_mem A]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [ite_eq_left hi, ← card_filter]
    exact le_trans (Nat.mul_le_mul_right _ (card_le_card fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩))
      (mem_filter.1 (sub hi)).2.le
  · rw [ite_eq_right hi, sum_eq_zero fun j _ => ite_eq_right fun q => hi q.1, zero_mul]

end Pke.Halving
