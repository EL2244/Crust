import ShallowCiphers.Oracle.Cipher.Construction
import ShallowCiphers.Oracle.Cipher.Unpredictable
import ShallowCiphers.Oracle.Programs
import ShallowCiphers.Oracle.RandomOracles

/-! # Relative to a random oracle, a shallow cipher is hard to predict

This is as much of Proposition 12.4(a) as the theorem needs. The cipher has three Feistel rounds (`Construction`). Under
one key, the ciphertexts of a few plaintexts are almost independent, so a fixed predictor succeeds for only a tiny fraction
of all oracles (`Unpredictable`). This fraction is small enough for a union bound over all circuits of size 2^(n/32). -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

/-- `PredictedInSize`, relative to O. -/
def Oracle.PredictedInSize (O : Oracle) {l n : ℕ} (E : Str l → Str n → Str n) (Z : ℕ) : Prop :=
  ∃ A : (Str n → Str n) × Str n → Str n, O.HasCirc A Z ∧ ∀ k, 99 / 100 ≤ (unif (Str n)).pr fun x => A (E k, x) = E k x

variable {n Z σ : ℕ}

/-- One program predicts the cipher with probability at most 2^-σ. Fix all answers that the cipher does not use; the
program is then a predictor that reads Z rows. -/
theorem one_program_rarely_predicts (H : Oracle) (even : 2 ∣ n) (long : 4 * n < Z)
    (many_keys : 10 * (Z + σ * (1 + Z)) ≤ 2 ^ n) (birthday : 20 * (Z * (Z + 2) + n + 1) ^ 2 ≤ 2 ^ (n / 2))
    (C : Program ((Str n → Str n) × Str n) (Str n) Z) :
    (unif (Short Z → F2)).pr (fun R => ∀ k, 99 / 100 ≤ (unif (Str n)).pr fun x =>
      C.run ((Oracle.join (.extend R) H).below Z) (feistelBlock even (roundFunctions (.extend R) k), x) =
        feistelBlock even (roundFunctions (.extend R) k) x) ≤ 1 / 2 ^ σ := by
  -- The rows are stored at different places in the oracle.
  let Row := Fin 3 → Str (n / 2) → Str (n / 2)
  have fits (j : Fin (n / 2)) : n + 3 + n / 2 + n / 2 < Z := by have := j.2; omega
  let place (p : Str n × Fin 3 × Str (n / 2) × Fin (n / 2)) : Short Z :=
    ⟨⟨_, fits p.2.2.2⟩, roundQuery p.1 p.2.1 p.2.2.1 p.2.2.2⟩
  have apart : Injective place := fun _ _ same => roundQuery_injective (eq_of_heq (Sigma.mk.inj same).2)
  refine (isPart_extend apart).pr_le fun others => ?_
  let flat (rows : Str n → Row) (p : Str n × Fin 3 × Str (n / 2) × Fin (n / 2)) := rows p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [← law_bijective (e := flat)
    (bijective_iff_has_inverse.2 ⟨fun g k r v j => g (k, r, v, j), fun _ => rfl, fun _ => rfl⟩), pr_law]
  have row (rows : Str n → Row) (k : Str n) : roundFunctions (.extend (extend place (flat rows) others)) k = rows k := by
    funext r v j
    exact (dite_eq_left (fits j)).trans (apart.extend_apply (flat rows) others (k, r, v, j))
  have one_row (q : Short Z) : HasQueries (fun rows => extend place (flat rows) others q) 1 := by
    by_cases used : ∃ p, place p = q
    · obtain ⟨p, rfl⟩ := used
      simp only [apart.extend_apply]
      exact (HasQueries.query p.1).map fun row : Row => row p.2.1 p.2.2.1 p.2.2.2
    · simp only [extend_apply' _ _ _ used]
      exact .const _
  -- The program as a predictor.
  obtain ⟨used, few, only_used⟩ := C.exists_inputs
  let A : QueryPredictor (Str n) Row (Str n) Z (Z * (Z + 2) + n) :=
    { guess rows codebook x := C.run ((Oracle.join (.extend (extend place (flat rows) others)) H).below Z) (codebook, x)
      reads codebook x := (((C.hasQueries (codebook, x)).comp (C := fun R => (Oracle.join (.extend R) H).below Z)
        fun _ => Oracle.hasQueries_join ..).comp one_row).mono (by omega)
      chosen := used.image (Sum.elim (·.1) 0)
      few := Finset.card_image_le.trans (by simpa using few)
      only_chosen _ x codebook codebook' same := only_used _ _ _ fun
        | .inl ⟨y, j⟩, mem => congrArg (bit j) (same y (Finset.mem_image.2 ⟨_, mem, rfl⟩))
        | .inr _, _ => rfl }
  simp only [row]
  have half : 2 ^ (n / 2) ≤ Fintype.card (Str n) := by simpa using Nat.pow_le_pow_right two_pos (n.div_le_self 2)
  exact A.almost_never_predicts (feistelBlock_looks_random even birthday) (by simpa using many_keys)
    (by linarith [Nat.le_self_pow two_ne_zero (Z * (Z + 2) + n + 1), Nat.zero_le ((Z * (Z + 2) + n + 1) ^ 2)])

/-- **The cipher is hard to predict.** Whatever the helper is, with probability 1 - 2^-n no circuit of size 2^(n/32)
predicts the cipher, not even one that depends on the oracle. -/
theorem cipher_is_rarely_predicted (H : Oracle) : ∀ᶠ n in atTop, Oracle.Rare
    (fun R => 2 ∣ n ∧ (Oracle.join R H).PredictedInSize ((feistelCipher R).encrypt n) (2 ^ (n / 32))) (1 / 2 ^ n) := by
  -- A program of size Z is described by s bits.
  have numbers : ∀ᶠ n : ℕ in atTop, let Z := 2 ^ (n / 32); let s := 2 * n * ((2 * Z + 8) * Z + n)
      4 * n < Z ∧ 2 ^ n * n + n + 2 + Z ≤ 2 ^ (2 * n) ∧ 10 * (Z + (s + n) * (1 + Z)) ≤ 2 ^ n ∧
        20 * (Z * (Z + 2) + n + 1) ^ 2 ≤ 2 ^ (n / 2) := by
    dsimp only
    growth
  filter_upwards [numbers] with n ⟨long, registers, many_keys, birthday⟩
  generalize 2 ^ (n / 32) = Z at long registers many_keys birthday
  by_cases even : 2 ∣ n
  swap
  · simp [Oracle.Rare, even]
  have count : Fintype.card (Program ((Str n → Str n) × Str n) (Str n) Z) ≤ 2 ^ (2 * n * ((2 * Z + 8) * Z + n)) :=
    Program.card_le.trans (by simpa using pow_le_pow_mul registers ((2 * Z + 8) * Z + n))
  refine (Oracle.Rare.of_below
    (Law.pr_exists_le_card_mul_const _ (one_program_rarely_predicts H even long many_keys birthday))).mono ?_ ?_
  · -- Neither the cipher nor the predictor asks a long query.
    rintro R ⟨-, A, size, predicts⟩
    obtain ⟨C, rfl⟩ := size.exists_program
    have short : (Oracle.join (.extend (R.below Z)) H).below Z = (Oracle.join R H).below Z :=
      funext fun q => Oracle.join_congr R.extend_below (fun _ _ _ => rfl) q.1 q.1.2 q.2
    refine ⟨C, fun k => ?_⟩
    rw [short, roundFunctions_congr fun l le => R.extend_below l (le.trans_lt long), ← feistelCipher_encrypt]
    exact predicts k
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    exact_mod_cast Nat.mul_le_mul_right _ count

/-- Exponential hardness is hardness at every exponent below 1. -/
theorem hardToPredict_of_exponential {O : Oracle} {E : CipherFamily} {s : ℝ}
    (hard : ∀ᶠ n in atTop, n ∈ E.lengths → ¬O.PredictedInSize (E.encrypt n) (2 ^ (n / 32))) (s_lt : s < 1) :
    O.HardToPredict E s := by
  filter_upwards [hard, show ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ s⌋₊ ≤ n / 32 by growth] with n hard small mem ⟨A, size, predicts⟩
  exact hard mem ⟨A, size.mono (Nat.pow_le_pow_right two_pos small), predicts⟩

end ShallowCiphers
