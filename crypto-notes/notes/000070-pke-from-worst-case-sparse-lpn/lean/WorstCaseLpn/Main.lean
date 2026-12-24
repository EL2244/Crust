import WorstCaseLpn.Circular
import WorstCaseLpn.HardMatrix.Ordinary
import WorstCaseLpn.Statements
import Shared.Cryptography.Exponential

/-! # The theorems (Section 10.3)

By the minimax theorem, worst-case hardness gives a hard distribution of matrices (`HardMatrix`). Three XORs needs two things from
it. One is a pseudorandom string in which each bit depends on few secret bits, and the noisy right sides will do. The other is
circular security (`Circular`). -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter

theorem hard_distribution : HardDistribution := fun _ _ => exists_hard_distribution

/-- Lemma 5.6 supplies the matrices that Proposition 10.2 requires. -/
theorem hardMatrices_of_hard {P : SparseLPN} {β : ℝ} (stretch : 1 < P.σ) (bias : P.HasBias β) :
    ∃ d > 0, ∃ c, ∀ level : ℕ → ℕ, (∀ᶠ u in atTop, P.Hard (2 ^ u) (2 ^ (level u + c * u))) → HardMatrices P.k d β level := by
  obtain ⟨d, small⟩ := exists_nat_one_div_lt (sub_pos.2 stretch)
  obtain ⟨c, minimax⟩ := exists_hard_distribution (P := P) (σ' := 1 + 1 / (d + 1)) (by positivity) (by linarith)
  refine ⟨d + 1, d.succ_pos, c, fun level hard => ?_⟩
  filter_upwards [minimax, hard, tendsto_two_pow.eventually bias.rate_le] with u minimax hard rate
  obtain ⟨𝒜, hard⟩ := minimax _ hard
  refine (hard.more_noise rate (by linarith [bias.pos])).rows ?_
  rw [Fintype.card_fin, Fintype.card_fin, ← Nat.cast_le (α := ℝ), Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans (Nat.le_ceil _)
  rw [Nat.cast_add]
  exact (add_le_add le_rfl Nat.cast_div_le).trans_eq (by push_cast; ring)

theorem all_conclusions : AllConclusions := fun P cases => by
  obtain ⟨stretch, β, bias⟩ := stretch_and_bias cases
  obtain ⟨d, hd, c, matrices⟩ := hardMatrices_of_hard stretch bias
  have hint := hint_problem_is_hard P cases
  refine ⟨fun hard => ?_, fun hard => ?_⟩
  · exact encryption_of_hint hd bias.pos (fun q => matrices _ (by simpa only [add_mul] using hard (q + c))) (hint.1 hard)
  · obtain ⟨r, hr, hint⟩ := hint.2 hard
    obtain ⟨s, hs, hard⟩ := hard.with_room
    exact obfuscation_of_hint hd bias.pos hs hr (matrices _ ((hard (c + 1)).mono fun u hard =>
      hard.mono (Nat.pow_le_pow_right two_pos (by rw [add_one_mul, mul_add]; omega)))) hint

theorem exact_theorem : ExactTheorem := fun P cases =>
  have ⟨polynomial, subexponential⟩ := all_conclusions P cases
  ⟨fun hard => (polynomial hard).1, fun hard => ⟨(subexponential hard).1, almostPerfect_of_conclusions (subexponential hard)⟩⟩

theorem main_theorem : MainTheorem := fun P cases => by
  obtain ⟨encryption, obfuscation⟩ := exact_theorem P cases
  refine ⟨fun hard => encryption fun q => ?_,
    fun δ pos hard => (obfuscation_of_almostPerfect (obfuscation ⟨δ, pos, ?_⟩).2).of_exponential⟩
  · simpa only [← pow_mul'] using tendsto_two_pow.eventually (hard q)
  · refine (tendsto_two_pow.eventually hard).mono fun u hard => ?_
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm] at hard

theorem main_theorem_on_matrices : MainTheoremOnMatrices := fun P cases =>
  have ⟨encryption, obfuscation⟩ := main_theorem P cases
  ⟨fun hard => encryption (polynomial_of_worst_matrix hard),
    fun _ pos hard => obfuscation _ (half_pos pos) (subexponential_of_worst_matrix pos hard)⟩

theorem headline : Headline := by
  have golden : Real.goldenRatio < 1.62 := by nlinarith [Real.goldenRatio_sq]
  have encryption := (main_theorem ⟨4, 1.62, fun _ => 1 / 10⟩ (.inl ⟨golden, 1 / 10, by norm_num, .of_forall fun _ => le_rfl⟩)).1
  exact or_iff_not_imp_right.2 fun unsolved => encryption fun q => not_frequently.1 fun solved => unsolved ⟨q, solved⟩

theorem any_distribution : AnyDistribution := fun P cases m μ 𝒜 shape hard => (exact_theorem P cases).1 fun q => by
  obtain ⟨-, β, bias⟩ := stretch_and_bias cases
  filter_upwards [shape, hard q, tendsto_two_pow.eventually bias.rate_le] with u ⟨rows, quieter⟩ ⟨ε, small, hard⟩ rate
  exact hard_of_distribution rows quieter (by linarith [bias.pos]) small hard

theorem ordinary_matrices : OrdinaryMatrices := fun P cases m 𝒜 shape hard => (main_theorem P cases).1 fun q => by
  obtain ⟨-, β, bias⟩ := stretch_and_bias cases
  filter_upwards [shape, hard (P.k + 2 + q), bias.rate_le, eventually_ge_atTop (4 * (3 * P.k + 1))]
    with N ⟨rows, sparse⟩ ⟨ε, small, hard⟩ rate large
  exact hard_of_matrices large (Nat.pow_pos (by omega)) rows (by linarith [bias.pos]) small sparse (pow_add N _ q ▸ hard)

/-- **Definition 7 of Ragavan, Vafa and Vaikuntanathan, over `F2`.** A distribution of matrices with `t` ones in each row is a mixture,
and its good part is hard. Neither the sampler nor the size of the weight matters here. -/
theorem encryption_of_good_part {t : ℕ} {δ ε : ℝ} (δ0 : 0 < δ) (ε0 : 0 < ε) {weight : ℕ → ℝ}
    {all good bad : ∀ n : ℕ, Law (Matrix (Fin ⌊(n : ℝ) ^ (1 + ε)⌋₊) (Fin n) F2)}
    (sparse : ∀ᶠ n in atTop, ∀ A ∈ (all n).support, ∀ i, hammingNorm (A i) = t)
    (mixture : ∀ᶠ n in atTop, 0 < weight n ∧ weight n ≤ 1 ∧ all n = (coin (weight n)).bind fun b => if b then good n else bad n)
    (hard : Indistinguishable (fun n => NoisyEquations.sample ⟨good n, unif _, bernoulliBits _ ((n : ℝ) ^ (-δ))⟩)
      fun n => (good n).prod (unif _)) : CCAEncryptionExists Polynomially := by
  refine ordinary_matrices ⟨t, 1 + ε, fun n => (n : ℝ) ^ (-δ)⟩ (.inr ⟨lt_add_of_pos_right 1 ε0, δ, δ0, .of_forall fun _ => le_rfl⟩)
    _ good ?_ fun q => ?_
  · filter_upwards [sparse, mixture] with n sparse ⟨pos, le, mixture⟩
    refine ⟨le_rfl, fun A possible => sparse A (mixture ▸ Law.mem_support_bind.2 ⟨true, ?_, possible⟩)⟩
    exact Law.mem_support_iff_pos.2 (pos.trans_eq (mass_coin pos.le le true).symm)
  · filter_upwards [hard (q + 1), eventually_ge_atTop 3] with n hard large
    refine ⟨_, one_div_lt_one_div_of_lt two_pos ?_, Indist.mono hard (Nat.pow_le_pow_right (by omega) q.le_succ) le_rfl⟩
    exact_mod_cast (show 2 < n by omega).trans_le (Nat.le_self_pow q.succ_ne_zero n)

end WorstCaseLpn
