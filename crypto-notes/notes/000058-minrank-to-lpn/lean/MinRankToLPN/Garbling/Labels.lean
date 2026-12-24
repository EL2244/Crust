import MinRankToLPN.Garbling.Labels.Commitment
import MinRankToLPN.Garbling.Labels.Quadratic

/-!
# The labels (Section 12.2)

Each quadratic map doubles the degree, and almost doubles the logarithm of the length. So the number of monomials in the secret input
stays polynomial in the length of the labels, with an absolute exponent.
-/

noncomputable section
namespace MinRankToLPN
open Cryptography PlainMinRank Labels

variable {l l' : Filter Scale} [Regime l] [Regime l'] [Robust l']

/-- A generator of degree `2 ^ j`, made of `j` quadratic maps. -/
theorem Labels.exists_generator (root : SquareRoot l l') (hard : SupportLearningIsHard l) (j : ℕ) :
    ∀ᶠ s in l', ∀ k ≤ s.q ^ (2 ^ j + 4) + s.q ^ (2 ^ j + 4),
      ∃ G : Law (Str (s.q ^ 5 + s.q ^ 5) → Str k), IsGenerator s.tests s.ε (2 ^ j) G := by
  induction j with
  | zero => exact (Regime.pos l').mono fun s pos k hk => ⟨_, isGenerator_prefix hk pos.le⟩
  | succ j ih =>
    refine Regime.absorb 1 ?_
    filter_upwards [Robust.afterDegree 2 ih, quadratic_generator root hard (2 ^ j + 1), Regime.large (l := l') 2, Regime.pos l']
      with s ih quadratic large pos k hk
    obtain ⟨G, inner⟩ := ih _ le_rfl
    have composed := (quadratic (Fin k) (by
      rw [Fintype.card_fin, show 2 * (2 ^ j + 1) + 3 = 2 ^ (j + 1) + 4 + 1 by ring, pow_succ]
      exact hk.trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ large)))).comp inner
    rw [← pow_succ'] at composed
    refine ⟨_, composed.degree, composed.near.mono ?_⟩
    rw [pow_one, ← two_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast large) pos.le

/-- **The labels.** With fewer than `q ^ 10` inputs, a circuit of degree `2 ^ (j + 1)` decrypts `q ^ 2 ^ j` bits for each literal. -/
theorem hasLabels (root : SquareRoot l l') (hard : SupportLearningIsHard l) (j : ℕ) :
    ∀ᶠ s in l', ∃ M, 0 < M ∧ M < s.q ^ 10 ∧ ∀ k ≤ s.q ^ 2 ^ j, HasLabels s.tests s.ε (2 ^ (j + 1)) M k := by
  refine Regime.absorb 10 ?_
  filter_upwards [Robust.afterDegree (2 ^ j) (quadratic_generator root hard 6), exists_generator root hard j,
    Regime.large (l := l') 9, Regime.pos l']
  rintro ⟨𝒟, q, ε⟩ quadratic generator large pos
  dsimp only at *
  have spare (a : ℕ) : 0 < q ^ a ∧ q ^ a * 9 ≤ q ^ (a + 1) := ⟨Nat.pow_pos (by omega), Nat.mul_le_mul_left _ large⟩
  have inputs : 0 < q ^ 9 ∧ q ^ 9 * 9 ≤ q ^ 10 := spare 9
  refine ⟨q ^ 9 + q ^ 9, by omega, by omega, fun k hk => ?_⟩
  obtain ⟨G, hG⟩ := generator k (hk.trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 4)).trans (Nat.le_add_right _ _)))
  refine hasLabels_of_generators (M := q ^ 9 + q ^ 9) (quadratic _ ?_) hG (Nat.two_pow_pos j) (by omega) quadratic_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) pos.le)
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  linarith [(spare 14).1, (spare 14).2]

end MinRankToLPN
