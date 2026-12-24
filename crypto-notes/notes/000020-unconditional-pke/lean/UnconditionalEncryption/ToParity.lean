import UnconditionalEncryption.Degree
import UnconditionalEncryption.ToParity.Behavior
import UnconditionalEncryption.ToParity.OneParity
import UnconditionalEncryption.ToParity.ManyExecutions

/-!
# From an adversary to a parity of the tables (Section 14.2)

    which message was encrypted  ⟹  a parity of `3ℓ` key bits  ⟹  a parity of a constant fraction of the cells

The first step uses the code `G` and the second uses the puzzles. Nothing about the map `F` is used.
-/

noncomputable section
namespace UnconditionalEncryption
open Complexity Finset Matrix
set_option synthInstance.maxSize 2048

variable {ℓ h : ℕ} {D : Design ℓ}

/-- The messages of all executions, on the tables `b`. -/
def Design.transcripts (D : Design ℓ) (b : D.Cells → F2) (ω : Fin D.k → D.protocol.Coins) (i : Fin D.k) :
    D.protocol.Transcript :=
  D.protocol.transcript (fun c => b (i, c)) (ω i)

/-- The parity `ζ` of their keys. -/
def Design.keyParity (D : Design ℓ) (ζ : Str D.k) (b : D.Cells → F2) (ω : Fin D.k → D.protocol.Coins) : F2 :=
  ζ ⬝ᵥ fun i => D.protocol.key (fun c => b (i, c)) (ω i)

/-- The adversary with a fixed pad, as a function of the description, the offsets and the messages. -/
def Behavior.listen (E : Behavior D) (β : F2) (r : Str ℓ) (x : D.Description) (o : D.Cells → F2)
    (τ : Fin D.k → D.protocol.Transcript) : ℝ :=
  E.guess β r (x, o, fun i => (τ i).1) fun i => (τ i).2

/-- Step 1, inequality (14.2): an adversary is correlated with a parity `Gᵀ a` of the key bits. -/
theorem Behavior.exists_key_parity (E : Behavior D) {δ : ℝ} (pos : 0 < δ) (breaks : δ ≤ E.correlation) :
    ∃ a ≠ 0, ∃ β r, δ / 2 ^ ℓ ≤ |keyCorrelation D.F D.transcripts (D.keyParity (a ᵥ* D.G)) (E.listen β r)| := by
  let μ := (unif D.Description).prod ((unif (D.Cells → F2)).prod (unif (Fin D.k → D.protocol.Coins)))
  obtain ⟨a, nonzero, β, r, correlated⟩ := exists_parity_of_pad μ
    (fun p => D.G *ᵥ fun i => D.protocol.key (D.table p.1 p.2.1 i) (p.2.2 i))
    (fun β r p => E.listen β r p.1 p.2.1 (D.transcripts (p.2.1 + D.F p.1) p.2.2))
    (fun p => (E.ex_guess 0 _ _).trans (E.ex_guess 1 _ _).symm) pos (breaks.trans_eq <| by
      rw [correlation, ex_unif_pair]
      refine Law.ex_congr _ fun β => ?_
      rw [ex_unif_pair, ex_unif_pair, Law.ex_prod]
      refine Law.ex_congr _ fun x => ?_
      rw [ex_unif_pair, Law.ex_prod]
      refine Law.ex_congr _ fun o => ?_
      rw [← ex_unif_equiv (Equiv.arrowProdEquivProdArrow (Fin D.k) _ _).symm, ex_unif_pair]
      rfl)
  refine ⟨a, nonzero, β, r, ?_⟩
  simp only [dotProduct_mulVec] at correlated
  exact correlated

/-- Steps 2 and 3: a parity of `3ℓ` keys needs `ℓ` times the degree of one key, up to an exponentially small error. -/
theorem Design.keyParity_needs_high_degree (std : D.protocol.IsStandard h) {ζ : Str D.k} (many : 3 * ℓ ≤ hammingNorm ζ) :
    NeedsDegree (keyBias D.transcripts (D.keyParity ζ)) ((1 / 16) ^ ℓ) (ℓ * (D.protocol.N / 256)) := by
  rw [show keyBias D.transcripts (D.keyParity ζ) = _ from keyBias_parity D.protocol.transcript D.protocol.key ζ]
  refine needsDegree_product (by positivity) many (fun i => familyNorm_keyBias_le _ _) fun i involved => ?_
  simp only [F2.eq_one_of_ne_zero (mem_filter.1 involved).2, one_mul]
  exact key_needs_high_degree std

/-- **Lemma 14.5.** Take an adversary with advantage `2⁻ˡ`. After all of her input but the description `x` is fixed, she is
correlated with a parity `ξ` of `F(x)` that involves a constant fraction of the cells. -/
theorem adversary_to_parity (pos : 0 < ℓ) (std : D.protocol.IsStandard h)
    (resilient : ∀ a : Str ℓ, a ≠ 0 → 3 * ℓ ≤ hammingNorm (a ᵥ* D.G))
    (E : Behavior D) (breaks : 2 / 2 ^ ℓ ≤ E.correlation) :
    ∃ (β : F2) (r : Str ℓ) (o : D.Cells → F2) (y : Fin D.k → D.protocol.AliceMessage)
      (z : Fin D.k → D.protocol.BobMessage) (ξ : D.Cells → F2), ℓ * D.protocol.N ≤ 256 * hammingNorm ξ ∧
      1 / 2 ^ (2 * (D.k * D.protocol.N)) ≤
        |(unif D.Description).ex fun x => E.guess β r (x, o, y) z * bitSign (ξ ⬝ᵥ D.F x)| := by
  obtain ⟨a, nonzero, β, r, guesses⟩ := E.exists_key_parity (by positivity) breaks
  have degree := D.keyParity_needs_high_degree std (resilient a nonzero)
  have margin : (1 / 16 : ℝ) ^ ℓ + 1 / 2 ^ (2 * ℓ) ≤ 2 / 2 ^ ℓ / 2 ^ ℓ :=
    calc (1 / 16 : ℝ) ^ ℓ + 1 / 2 ^ (2 * ℓ) ≤ (1 / 2 ^ 2) ^ ℓ + 1 / 2 ^ (2 * ℓ) := by gcongr ?_ ^ ℓ + _; norm_num
      _ = 2 / 2 ^ ℓ / 2 ^ ℓ := by rw [_root_.one_div_pow, ← pow_mul, ← add_div, div_div, ← pow_add, two_mul, one_add_one_eq_two]
  -- Step 4: one Fourier coefficient.
  obtain ⟨o, τ, ξ, high, correlated⟩ := exists_correlated_parity degree (pow_lt_one₀ (by norm_num) (by norm_num) pos.ne')
    (by positivity) (fun _ _ _ => E.abs_guess_le _ _ _ _) (margin.trans guesses)
  refine ⟨β, r, o, fun i => (τ i).1, fun i => (τ i).2, ξ, ?_, le_trans ?_ correlated⟩
  · rw [← mul_div_assoc, div_le_iff₀' (by norm_num)] at high
    exact_mod_cast high
  · have cells : 3 * ℓ ≤ D.k * D.protocol.N :=
      calc 3 * ℓ ≤ D.k := (resilient a nonzero).trans (hammingNorm_le_card_fintype.trans_eq (Fintype.card_fin _))
        _ ≤ D.k * D.protocol.N := Nat.le_mul_of_pos_right _ ((Nat.two_pow_pos _).trans_eq std.N_eq.symm)
    rw [Fintype.card_prod, Fintype.card_fin, D.protocol.card_cell, div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

end UnconditionalEncryption
