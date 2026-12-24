import BlockCiphers.AnyShallowCipher.FromNaturalProperty.Learner
import BlockCiphers.Scheme
import BlockCiphers.SchemeSecurity.Background.Arithmetic.LogarithmicSlack
import BlockCiphers.Statements.AnyShallowCipher

/-! # Any shallow cipher above the square root

A shallow keyed function can be learned if natural properties against NC¹ exist. It can also be learned if short
witnesses are easy, because a key is a short witness: it certifies that given values were produced by the function, and
a shallow formula checks this. So a function that is hard to learn meets both hypotheses of part (c) of the theorem on
the scheme. The threshold 1/2 comes from that theorem; the two arguments here work at every positive exponent. -/

noncomputable section
namespace BlockCiphers.AnyShallowCipher
open ThreeXors ThreeXors.Bridge ThreeXors.Split ThreeXors.Nat' Filter Pke Pke.Keys Pke.Natural Pke.Asymp Classical

/-! ## The first requirement: pseudorandom formulas -/

/-- **Learning from a natural property.** Let F have lengths polynomial in μ and depth O(log μ). A natural property on μ
bits against a depth that is larger by a constant factor gives a learner of size 2^O(μ).

The Nisan-Wigderson generator, applied to an XOR of copies of F, outputs the table of a shallow function. The property
tells this table from a uniform one, and a hybrid argument gives a weak learner (`WeakLearner.lean`). Where the paper
uses the XOR lemma and the minimax theorem, the formal proof lowers the error by boosting (`Boosting.lean`). -/
theorem learning_from_natural_property (d : ℕ) : ∃ C N, ∀ μ ≥ N, ∀ (v p Q : ℕ) (F : KeyedFormula v p),
    v ≤ μ ^ d → p ≤ μ ^ d → Q ≤ μ ^ d → 0 < Q → F.depth ≤ d * (μ.log2 + 1) →
    NaturalProperties.ExistsAt μ ((4 * d + 7) * μ.log2 + (4 * d + 7)) (2 ^ μ) → HasLearner F Q (2 ^ (C * μ)) := by
  obtain ⟨C, size⟩ := (poly_size d).ev_le
  obtain ⟨N, size⟩ := ev_iff.1 size
  exact ⟨C, N + 1, fun μ hμ v p Q F hv hp hQ Q_pos shallow natural =>
    (learn_of_natural (by omega) hv hp hQ Q_pos F shallow natural).mono (size μ (by omega))⟩

/-- Hardness of learning at any positive exponent excludes natural properties against NC¹. -/
theorem no_natural_properties {g h : ℕ} (g_pos : 0 < g) (hard : HardToLearn g h) : ¬NaturalProperties.ExistAgainstNC1 := by
  intro natural
  obtain ⟨c, N, hard⟩ := hard
  obtain ⟨C, N', learn⟩ := learning_from_natural_property ((2 * h + 1) * (c + 1))
  -- Take a natural property on μ bits, and the hard function with v = μ^(2h + 1) key bits.
  obtain ⟨μ, hμ, natural⟩ := natural (4 * ((2 * h + 1) * (c + 1)) + 7) (N + N' + C + 1)
  have μ_pos : 1 ≤ μ := by omega
  obtain ⟨p, hp, F, shallow, noLearner⟩ := hard (μ ^ (2 * h + 1)) (le_trans (by omega) (Nat.le_self_pow (by omega) μ))
  -- Its lengths are polynomial in μ and its depth is O(log μ), so it has a learner of size 2^(Cμ).
  have v_pos : 0 < μ ^ (2 * h + 1) := Nat.pow_pos μ_pos
  have lengths : (μ ^ (2 * h + 1)) ^ c ≤ μ ^ ((2 * h + 1) * (c + 1)) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right μ_pos (Nat.mul_le_mul_left _ (by omega))
  have log_v := (Nat.log2_lt v_pos.ne').2
    ((pow_le_two_pow_log μ (2 * h + 1)).trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)))
  have depth : F.depth ≤ (2 * h + 1) * (c + 1) * (μ.log2 + 1) := shallow.trans <|
    (Nat.mul_le_mul (Nat.le_succ c) (Nat.lt_succ_iff.1 log_v)).trans (le_of_eq (by simp only [Nat.succ_eq_add_one]; ring))
  have learner := learn μ (by omega) _ _ _ F (Nat.pow_le_pow_right μ_pos (Nat.le_mul_of_pos_right _ (by omega)))
    (hp.trans lengths) lengths (Nat.pow_pos v_pos) depth natural
  -- But Cμ ≤ μ² ≤ v^σ.
  refine noLearner (μ ^ 2) ?_ (learner.mono (Nat.pow_le_pow_right two_pos ?_))
  · rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right μ_pos (by nlinarith)
  · rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)

/-! ## In place of the second requirement: short witnesses -/

/-- **Learning from witnesses.** A shallow F has a shallow verifier whose witnesses are its keys, such that a circuit that
decides whether a witness exists gives a learner of about the same size. The learner finds a key that agrees with the
true one on fixed inputs, and by Occam's razor this key predicts well. -/
theorem learning_from_witnesses {v p c : ℕ} (large : 12 ≤ v) (hp : p ≤ v ^ c) (F : KeyedFormula v p)
    (shallow : F.depth ≤ c * v.log2) :
    ∃ verifier : Formula (Fin (v ^ (3 * c + 4)) ⊕ Fin v), verifier.depth ≤ (3 * c + 4) * v.log2 ∧ ∀ k,
      HasCircuit (fun y (_ : Unit) => if ∃ key : ThreeXors.Bits (Fin v), verifier.val (Sum.elim y key) = 1 then 1 else 0)
        (2 ^ k) →
      HasLearner F (v ^ c) (2 ^ (k + (c + 1) * (v.log2 + 1) + 2)) :=
  let ⟨ψ, depth, learn⟩ := learner_of_verifier large hp F shallow
  ⟨ψ, depth, fun k decides => learn k (circ_iff.1 decides)⟩

/-- If learning is hard at the exponent g/h, then short witnesses are hard at every smaller exponent g'/h'. -/
theorem short_witnesses_are_hard {g h g' h' : ℕ} (h_pos : 0 < h) (h'_pos : 0 < h') (g'_pos : 0 < g')
    (smaller : g' * h < g * h') (hard : HardToLearn g h) : ThreeXors.ShortWitnessesAreHard g' h' := by
  obtain ⟨c, N, hard⟩ := hard
  -- The gap between the exponents absorbs the polynomial factor in the size of the learner.
  have hR : (0 : ℝ) < h := Nat.cast_pos.2 h_pos
  have hR' : (0 : ℝ) < h' := Nat.cast_pos.2 h'_pos
  have pos : (0 : ℝ) < (g' : ℝ) / h' := div_pos (Nat.cast_pos.2 g'_pos) hR'
  have gap : (g' : ℝ) / h' < (g : ℝ) / h := by rw [div_lt_div_iff₀ hR' hR]; exact_mod_cast smaller
  obtain ⟨N', absorbs⟩ := eventually_atTop.1 <|
    (((upExp_floor_rpow pos.le).add ((log_is_small (c + 1)).mono pos.le)).add_const pos.le 2).eventually_le
      (lowExp_floor_rpow (pos.trans gap).le) gap
  -- The hard verifier is that of the hard function.
  refine ⟨3 * c + 4, N + N' + 12, fun v hv => ?_⟩
  have fits := absorbs v (by omega)
  obtain ⟨p, hp, F, shallow, noLearner⟩ := hard v (by omega)
  obtain ⟨ψ, depth, learn⟩ := learning_from_witnesses (by omega) hp F shallow
  refine ⟨ψ, depth, fun k hk decides => ?_⟩
  have small : k ≤ ⌊(v : ℝ) ^ ((g' : ℝ) / h')⌋₊ := le_floor_rpow h'_pos hk
  have size : k + (c + 1) * (v.log2 + 1) + 2 ≤ ⌊(v : ℝ) ^ ((g : ℝ) / h)⌋₊ := by omega
  exact noLearner _ (floor_pow v g h_pos) ((learn k (by convert decides)).mono (Nat.pow_le_pow_right two_pos size))

/-! ## The theorem -/

/-- Hardness of learning at an exponent σ > 1/2 gives PKE(β) for all β < 2σ. -/
theorem encryption_from_hardness_of_learning : Statements.EncryptionFromHardnessOfLearning := by
  intro g h a b h_pos b_pos half_lt_σ β_lt hard
  -- Choose σ' = g'/h' < σ that is still above 1/2 and β/2.
  obtain ⟨g', h', h'_pos, half_lt_σ', smaller, β_lt'⟩ := SizeModel.Implications.between h_pos half_lt_σ β_lt
  have formulas : ¬NaturalProperties.ExistAgainstNC1 := no_natural_properties (by omega) hard
  have witnesses : ThreeXors.ShortWitnessesAreHard g' h' := short_witnesses_are_hard h_pos h'_pos (by omega) smaller hard
  exact scheme_from_short_witnesses formulas g' h' a b h'_pos b_pos half_lt_σ' β_lt' witnesses

end BlockCiphers.AnyShallowCipher
