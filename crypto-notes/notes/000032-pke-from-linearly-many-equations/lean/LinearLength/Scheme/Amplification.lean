import LinearLength.Scheme.Feasible
import Shared.Complexity.Circuit.PPoly
import Shared.Cryptography.PublicKey.WeakSchemes

/-!
# From a weak scheme to a secure one (Section 4.3)

In a weak scheme, a circuit of polynomial size guesses an encrypted bit with probability at most `7 / 8`. Encrypt many
random bits, each under its own key. By Yao's XOR lemma, the advantage in guessing their XOR is negligible, so it can
mask the message.

The paper ignores the errors caused by sampling with random bits, and we check here that they do no harm. Throughout,
`k` is the security parameter.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography Filter Shared

/-! ## One scheme -/

section
variable {PK SK C : Type} {E E' : Encryption PK SK F2 C} {S : ℕ} {ε δ : ℝ}

/-- Encrypt `N` random bits under independent keys, and add their XOR to the message. -/
def amplify (E : Encryption PK SK F2 C) (N : ℕ) : Encryption (Fin N → PK) (Fin N → SK) F2 ((Fin N → C) × F2) :=
  (E.toKEM.xor N).toEncryption

theorem correct_amplify (correct : E.Correct ε) (N : ℕ) : (amplify E N).Correct (N * ε) :=
  (KEM.correct_toEncryption _).mono <|
    (KEM.error_xor N _).trans (mul_le_mul_of_nonneg_left correct.toKEM N.cast_nonneg)

/-- The scheme `E'` is `E` with sampling errors of at most `δ`. -/
structure Approximates (δ : ℝ) (E' E : Encryption PK SK F2 C) : Prop where
  gen : Close δ E'.gen E.gen
  enc : ∀ pk m, Close δ (E'.enc pk m) (E.enc pk m)
  dec : E'.dec = E.dec

/-- Whatever is computed from the keys and one ciphertext has nearly the same law in both schemes. -/
theorem Approximates.close {X : Type} (near : Approximates δ E' E) (m : F2) (f : PK × SK → C → X) :
    Close (δ + δ) (E'.gen.bind fun keys => (E'.enc keys.1 m).map (f keys))
      (E.gen.bind fun keys => (E.enc keys.1 m).map (f keys)) :=
  near.gen.bind_bind fun keys => (near.enc keys.1 m).map _

theorem Approximates.correct (near : Approximates δ E' E) (correct : E.Correct ε) : E'.Correct (ε + (δ + δ)) := by
  intro m
  simp only [Encryption.error, near.dec]
  exact ((near.close m fun keys => E.dec keys.2).pr_le (· ≠ some m)).trans (add_le_add (correct m) le_rfl)

variable [Bits PK] [Bits C]

theorem Approximates.hides (near : Approximates δ E' E) (hides : E.Hides S ε) : E'.Hides S (δ + δ + ε + (δ + δ)) :=
  have view (m : F2) : (E'.view fun _ => m) ≈[S, δ + δ] E.view fun _ => m := (near.close m _).indist
  fun m m' => ((view m).trans (hides m m')).trans (view m').symm

/-- A circuit with advantage `ε` guesses a random encrypted bit with probability at most `(1 + ε) / 2`. -/
theorem unpredictable_of_hides (hides : E.Hides S ε) : Unpredictable E.toKEM.session S ((1 + ε) / 2) := by
  intro guess circuit
  have session : E.toKEM.session = (unif F2).bind fun m => (E.view fun _ => m).map (·, m) :=
    E.gen.bind_comm (unif F2) fun keys m => (E.enc keys.1 m).map fun c => ((keys.1, c), m)
  have zero (b : F2) : b = 0 ↔ ¬b = 1 := by decide +revert
  have advantage := le_of_abs_le (hides 1 0 guess circuit)
  simp only [session, Law.pr_bind, Law.pr_map, ex_unif_F2, zero, Law.pr_not]
  linarith

end

/-! ## The XOR lemma -/

variable {PK SK C : ℕ → Type} [∀ k, Bits (PK k)] [∀ k, Bits (C k)] {E : ∀ k, Encryption (PK k) (SK k) F2 (C k)}

/-- The decryption error is negligible, and circuits of polynomial size have advantage at most `3 / 4`. -/
structure IsWeaklySecure (E : ∀ k, Encryption (PK k) (SK k) F2 (C k)) : Prop where
  correct : Polynomially fun k _ ε => (E k).Correct ε
  hides : WithAdvantage (fun _ => 3 / 4) fun k => (E k).Hides

/-- The decryption error is negligible, and so is the advantage of circuits of polynomial size. -/
abbrev IsSecure (E : ∀ k, Encryption (PK k) (SK k) F2 (C k)) : Prop :=
  Polynomially fun k S ε => (E k).Correct ε ∧ (E k).Hides S ε

theorem IsWeaklySecure.amplify (weak : IsWeaklySecure E) : IsSecure fun k => amplify (E k) (k * 8) := by
  have each_bit : Polynomially fun k S _ => Unpredictable (E k).toKEM.session S (1 - 1 / (8 : ℕ)) := fun c =>
    (weak.hides c).mono fun k hides => (unpredictable_of_hides hides).mono le_rfl (by norm_num)
  have their_xor := pseudorandomGiven_xor_of_weak (.const 8) (.of_forall fun _ => by omega) each_bit
  refine .and (weak.correct.of_reduces ?_) (their_xor.of_reduces ?_)
  · exact .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.mul .id (.const 8)) <|
      .of_forall fun k _ _ _ correct => correct_amplify correct _
  · exact .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 2) <|
      .of_forall fun k _ _ _ random => (KEM.cpa_xor _ random).toEncryption.mono (by omega) (by push_cast; linarith)

variable [∀ k, Coded (PK k)] [∀ k, Coded (Idx (PK k))] [∀ k, Coded (SK k)] [∀ k, Coded (C k)] [∀ k, Coded (Idx (C k))]
  {e : ℕ → Tree}

theorem Feasible.amplify (feasible : Feasible e E) {N : ℕ → ℕ} (copies : PTime e N) :
    Feasible e fun k => amplify (E k) (N k) := by
  obtain ⟨gen, enc, dec, keys, ciphertexts⟩ := feasible
  have sub (a b : F2) : a - b = a + b := by decide +revert
  refine ⟨?_, ?_, ?_, by ptime, by ptime⟩ <;>
    simp only [LinearLength.amplify, KEM.toEncryption, KEM.xor, Encryption.toKEM, sub] <;> ptime

/-! ## Fair coins -/

/-- A secure scheme stays secure if it samples with fair coins, to within `2 ^ (-k)`. -/
theorem Feasible.exists_fair_coins (feasible : Feasible e E) (parameter : PTime e fun k => k) (secure : IsSecure E) :
    ∃ (gen : ∀ k, Law (PK k × SK k)) (enc : ∀ k, PK k → F2 → Law (C k)),
      PSample e gen ∧ PSample (ext e fun k => PK k × F2) (fun p => enc p.1 p.2.1 p.2.2) ∧
        IsSecure fun k => ⟨gen k, enc k, (E k).dec⟩ := by
  obtain ⟨gen, draws_keys, keys_close⟩ := feasible.gen.exists_sample parameter
  obtain ⟨enc, encrypts, ciphertexts_close⟩ := feasible.enc.exists_sample parameter.weaken
  have near (k : ℕ) : Approximates (1 / 2 ^ k) ⟨gen k, fun pk m => enc ⟨k, pk, m⟩, (E k).dec⟩ (E k) :=
    ⟨keys_close k, fun pk m => ciphertexts_close ⟨k, pk, m⟩, rfl⟩
  refine ⟨gen, fun k pk m => enc ⟨k, pk, m⟩, draws_keys, encrypts,
    (secure.and Negligible.inv_two_pow.polynomially).of_reduces ?_⟩
  refine .linear (by monotonic) (by monotonic) (.const 1) (.const 0) (.const 5) (.of_forall ?_)
  rintro k S ε pos ⟨⟨correct, hides⟩, small⟩
  exact ⟨((near k).correct correct).mono (by push_cast; linarith),
    ((near k).hides hides).mono (by omega) (by push_cast; linarith)⟩

/-- **A weakly secure scheme that runs in polynomial time gives public-key encryption.** -/
theorem IsWeaklySecure.encryptionExists (weak : IsWeaklySecure E) (feasible : Feasible enc E) :
    EncryptionExists Polynomially := by
  replace feasible := feasible.amplify (N := (· * 8)) (by ptime)
  obtain ⟨_, _, gen, enc, secure⟩ := feasible.exists_fair_coins .self weak.amplify
  exact .of_scheme ⟨samplable_iff.2 gen, ppt_iff.2 enc, efficient_iff.2 feasible.dec⟩ secure
    feasible.keys feasible.ciphertexts feasible.keys.toBounded

end LinearLength
