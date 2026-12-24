import LinearLength.Attacks.Tests
import LinearLength.Lists
import LinearLength.Sanity.Advice
import LinearLength.Sanity.NoNoise
import LinearLength.Sanity.SmallCircuits
import Shared.Cryptography.Basic

/-!
# Tests of the definitions

Nothing else depends on this file. It answers some questions that a reader of `Definitions.lean` may have.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter

variable {K : Type} [Field K] [Finite K] [Bits K] {η : ℝ} {n : ℕ}

/-! ## No trivial attacker refutes the assumption

That there is a choice of directions at every noise rate is `Directions.nonempty`. -/

/-- On the scheme's lists, circuits of size `N ^ Ω(1)` have no advantage at all. -/
theorem small_circuits_fail (θ : Directions η) : ∃ δ > (0 : ℝ), ∀ H ∈ schemeLists θ, ∀ᶠ m in atTop,
    ∀ s : ℕ, 2 * s + 1 ≤ ((H m).N : ℝ) ^ δ → LooksRandom (H m) (nonzero K) η s 0 := by
  obtain ⟨δ, pos, expanders⟩ := lists_expand η θ
  refine ⟨δ, pos, fun H mem => ?_⟩
  filter_upwards [(expanders H mem).expand] with m expander s small
  exact looksRandom_of_expands expander.2 small η

/-! ## Hard and easy

That an easy problem is not hard is `Easy.not_hard`. That the problem is not hard without noise, given twice as many
equations as unknowns, is `not_hard_at_rate_zero`. -/

/-- If every equation is corrupted, the problem is hard. -/
theorem hard_at_rate_one (H : ℕ → Triples) (κ : Law K) : Hard H κ 1 := fun _ =>
  .of_forall fun m => (Indist.of_eq (noisyEquations_one (H m) κ)).mono le_rfl (by norm_num)

/-- If every equation is corrupted, the problem is not easy, even on lists of bounded length. -/
theorem not_easy_at_rate_one (H : ℕ → Triples) (κ : Law K) : ¬Easy H κ 1 := by
  rintro ⟨c, a, pos, easy⟩
  obtain ⟨m, easy⟩ := easy.exists
  refine easy ((Indist.of_eq (noisyEquations_one (H m) κ)).mono le_rfl ?_)
  rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- So the hypotheses of Corollary 1.4 and Remark 4.4 hold if every equation is corrupted. That there are expanders for
them to speak of is `lists_expand` and `exists_linear_expanders`. -/
theorem hardOnExpanders_at_rate_one (R : ℝ → ℝ → ℝ) : HardOnExpanders 1 R :=
  fun _ _ _ => .of_forall fun _ H _ => hard_at_rate_one H _

/-! ## Remark 4.4 assumes less than Corollary 1.4, and concludes less

That its conclusion still needs a hard problem is `NonUniformEncryptionExists.far_but_indistinguishable`. -/

/-- Expansion on sets of linear size implies expansion on sets of size `√N`, so fewer lists are assumed to be hard. -/
theorem HardOnExpanders.linear (hard : HardOnExpanders η fun δ N => N ^ δ) : HardOnExpanders η fun δ N => δ * N := by
  refine fun D δ pos => (hard D (1 / 2) one_half_pos).mono fun n hard H ⟨grow, expand⟩ => hard H ⟨grow, ?_⟩
  obtain ⟨N₀, smaller⟩ := eventually_atTop.1 (show ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 / 2 : ℝ) ≤ δ * N by growth)
  filter_upwards [expand, grow.eventually_gt_atTop (D * N₀)] with m ⟨degree, expands⟩ long
  have many : N₀ < (H m).N := Nat.lt_of_mul_lt_mul_left (a := D) (by linarith [degree.mul_M_le])
  exact ⟨degree, expands.mono le_rfl (smaller _ many.le)⟩

/-- A scheme in the standard sense is a non-uniform scheme in ours. -/
theorem nonUniform_of_uniform (uniform : EncryptionExists Polynomially) : NonUniformEncryptionExists := by
  obtain ⟨p, s, c, E, efficient, secure⟩ := uniform
  -- The lengths of the keys and the ciphertext are found by running the algorithms.
  obtain ⟨keys, computed, -⟩ := (samplable_iff.1 efficient.gen).exists_ptime
  have public_key : PTime Coded.enc p := (PSample.pure computed.fst).length
  have secret_key : PTime Coded.enc s := (PSample.pure computed.snd).length
  have ciphertext : PTime Coded.enc c := (efficient.enc.call₂ .self computed.fst (.const 0)).length
  obtain ⟨S₁, bound₁, gen⟩ := PPT.hasRandomCirc (f := fun n (_ : Unit) => (E n).gen) (by efficient [efficient.gen.call])
  obtain ⟨S₂, bound₂, enc⟩ := efficient.enc.hasRandomCirc
  obtain ⟨S₃, bound₃, dec⟩ := efficient.dec.polySize
  obtain ⟨d, total⟩ := Shared.polyBounded_iff_le_pow.1 <| ((bound₁.add bound₂).add bound₃).add <|
    polyBounded_of_pbound ((public_key.pbound.add secret_key.pbound).add ciphertext.pbound)
  refine ⟨p, s, c, E, ⟨d, fun n => ?_⟩, secure⟩
  specialize total n
  exact ⟨(gen n).mono (by omega), (enc n).mono (by omega), (dec n).mono (by omega), by simp; omega⟩

/-- If the secret key is always the same, then an attacker has it wired in and runs the circuit for decryption. -/
theorem le_advantage_of_fixed_secret {PK SK C : Type} [Bits PK] [Bits SK] [Bits C] {E : Encryption PK SK F2 C} {T : ℕ}
    {δ ε : ℝ} (size : E.HasSize T) {sk : SK} (fixed : ∀ keys ∈ E.gen.support, keys.2 = sk) (correct : E.Correct δ)
    (hides : E.Hides T ε) : 1 - 2 * δ ≤ ε := by
  let guess (seen : PK × C) : F2 := (E.dec sk seen.2).getD 0
  have value : IsProj fun o : Option F2 => o.getD 0 := fun _ => .inl ⟨.inr (), funext fun o => by cases o <;> rfl⟩
  have circuit : HasCirc guess T := value.comp_circ (size.dec.comp_proj ((IsProj.const sk).prodMk IsProj.id.snd))
  have wrong (m : F2) : (E.view fun _ => m).pr (¬guess · = m) ≤ δ := by
    refine le_trans (E.gen.ex_mono_support fun keys drawn => ?_) (correct m)
    refine (E.enc keys.1 m).pr_mono fun c (differs : ¬guess (keys.1, c) = m) same => ?_
    exact differs (by simp only [guess, ← fixed keys drawn, same, Option.getD_some])
  have zero : (E.view fun _ => 0).pr (guess · = 1) ≤ δ :=
    le_trans (Law.pr_mono _ fun _ one zero => one_ne_zero (one.symm.trans zero)) (wrong 0)
  have one := wrong 1
  rw [Law.pr_not] at one
  linarith [le_of_abs_le (hides 1 0 guess circuit)]

/-- **Advice cannot hold the secret key.** A non-uniform scheme whose secret keys are fixed in advance is not secure. -/
theorem not_secure_of_fixed_secret {p s c : ℕ → ℕ} (E : ∀ k, Encryption (Str (p k)) (Str (s k)) F2 (Str (c k))) {d : ℕ}
    (size : ∀ k, (E k).HasSize ((k + 2) ^ d)) {sk : ∀ k, Str (s k)}
    (fixed : ∀ k, ∀ keys ∈ (E k).gen.support, keys.2 = sk k) :
    ¬Polynomially fun k S ε => (E k).Correct ε ∧ (E k).Hides S ε := fun secure => by
  have large : ∀ᶠ k : ℕ in atTop, (k + 2) ^ d ≤ k ^ (d + 1) ∧ 4 ≤ k ^ (d + 1) := by growth
  obtain ⟨k, ⟨correct, hides⟩, room, four⟩ := ((secure (d + 1)).and large).exists
  have small : (1 / (k ^ (d + 1) : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (by exact_mod_cast four)
  linarith [le_advantage_of_fixed_secret (size k) (fixed k) correct (hides.mono room le_rfl)]

/-! ## Lengths -/

/-- The public key has `18 n` bits for each block. -/
theorem len_publicKey (H : Hypergraph 15) (pos : n ≠ 0) : len (H.Edge → Fin 6 → KeyEntry (GF n)) = 18 * n * H.M := by
  simp only [len_fun, len_prod, GF.len_eq pos, Fintype.card_fin, Hypergraph.M]
  ring

/-- The ciphertext has `9 n` bits for each block. -/
theorem len_ciphertext (H : Hypergraph 15) (pos : n ≠ 0) : len (H.Edge → Line → GF n) = 9 * n * H.M := by
  simp only [len_fun, GF.len_eq pos, Fintype.card_sum, Fintype.card_fin, Hypergraph.M]
  ring

end LinearLength
