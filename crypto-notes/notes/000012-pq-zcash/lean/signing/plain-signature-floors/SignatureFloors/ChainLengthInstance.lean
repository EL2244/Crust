import SignatureFloors.PolynomialCost
import SignatureFloors.AdaptiveLengthStatement
import SignatureFloors.AdaptiveLengthInstance
import RedrawFloors.ChainInstance
/-! # The chain tree matches the bound on length for adaptive verifiers -/
open scoped Classical
noncomputable section
namespace PlainSigFloors
open Chain

/-- At every level n ≥ 4^13, the chain tree of cost n^3 meets the hypotheses of PolyAdaptive and those of
AdaptiveLengthFloor on the scheme, with v ≤ n^(5/2) and l = O(n^3 / log^2 n). -/
def PolyChain : Prop := ∀ n ≥ 4 ^ 13, (∃ enc : EncA n, Anti enc) ∧
  ∀ enc : EncA n, Anti enc → ∀ (M : Type) [Fintype M] [Nonempty M], 2 ^ (2 * n) ≤ Fintype.card M →
    ∃ Q0 v l : ℕ, PolyRange 3 1 n Q0 (n ^ 3) (2 ^ n) M ∧ (chainAt n enc M).Joint Q0 (n ^ 3) v ∧
      (chainAt n enc M).Ans (n ^ 3) ∧ (chainAt n enc M).alpha = 1 ∧ HasLevel (chainAt n enc M).euf n (2 ^ n) ∧
      (∀ (A : _ → Early _ _ _ _) (N T : ℕ), N ≤ 2 ^ n → 1 ≤ T → (∀ k, (A k).Plain ∧ (A k).Calls N T) →
        (chainAt n enc M).adv A ≤ (N + T) / 2 ^ (n : ℝ)) ∧
      Fintype.card (Sig (mOf n + 1) (tOf n) (3 * tOf n) (Fin (2 * mOf n + 3)) (Fin (2 * mOf n)) (Val n)) ≤ 2 ^ l ∧
      v ^ 2 ≤ n ^ 5 ∧ l * Real.logb 2 n ^ 2 ≤ 30 * (n : ℝ) ^ 3

theorem polyChain : PolyChain := by
  intro n hn
  refine ⟨(chain_instance n hn).1, fun enc hA M _ _ hM => ?_⟩
  obtain ⟨Q0, qS, v, l, a, b, c1, -, c2, c3, -⟩ := (chain_instance n hn).2 enc hA (n ^ 3) 3 M le_rfl le_rfl hM
  have p := par hn
  refine ⟨Q0, v, l, ⟨by exact_mod_cast a.gen, a.poly, by simp, le_trans ?_ a.msgs⟩,
    a.bounds.joint le_rfl a.run le_rfl, ans_of_card _ ?_, a.complete, fun B T hT hB => ?_,
    fun A N T hN hT hA => ?_, c2, c1, c3⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right two_pos ?_
    have := p.m2; have := p.ts; have := p.n1; have := p.t1
    have a1 : tOf n ≤ n := by nlinarith
    have a2 : 100 * n ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul (show 10 ≤ n by omega) (show 10 ≤ n by omega)]
    nlinarith
  · rw [← Scheme.adv_early, div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    exact (b _ le_rfl).2.2 _ T hT fun k => ((B k).early_ok _ _ _ (hB k) le_rfl).2
  · rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    exact ((b N hN).2.2 A T hT fun k => (hA k).2).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

example (H : PolyAdaptive) : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n ≥ n0, ∃ v l : ℕ, v ^ 2 ≤ n ^ 5 ∧
    c * n ^ 3 / Real.logb 2 n ^ 2 ≤ l + v * Real.logb 2 n ∧ l * Real.logb 2 n ^ 2 ≤ 30 * (n : ℝ) ^ 3 := by
  obtain ⟨c, l0, c0, H⟩ := H 3 1 one_pos
  refine ⟨c, c0, ⌈l0⌉₊ + 4 ^ 13, fun n hn => ?_⟩
  obtain ⟨⟨enc, hA⟩, h⟩ := polyChain n (by omega)
  obtain ⟨Q0, v, l, a1, a2, a3, a4, a5, -, a6, a7, a8⟩ := h enc hA (Fin (2 ^ (2 * n))) (by simp)
  exact ⟨v, l, a7, H _ _ _ _ _ _ _ _ _ Finset.univ _ _ _ _ l n (Nat.ceil_le.1 (by omega)) a1 a2 a3
    (by rw [a4]; norm_num) a5 (fun _ _ _ _ => Finset.mem_univ _)
    (a6.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _))), a8⟩
end PlainSigFloors
#print axioms PlainSigFloors.polyChain
