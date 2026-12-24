import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorFromCompression
import ThreeXors.PublicKeys.CompressingObfuscator.PolynomialTimeErrorRemoval
import ThreeXors.PublicKeys.Encryption.EncryptionFromCompressingObfuscator
import ThreeXors.PublicKeys.Encryption.PublishingRandomString

/-! # Encryption from a compression scheme

This is a form of Theorem 14.2, in which the common random string is drawn with the key. A compression scheme with
enough margin and a pseudorandom generator give an encryption scheme that is secure against chosen ciphertexts. The
proof builds the compressing obfuscator (Proposition 14.6), removes its error by a random string of shifts (Lemma 14.7),
derives encryption from it, and publishes the shifts. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Unif

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c Z₁ D z : α → ℕ} {Ω K K' A R T : α → Type} [∀ a, Bits (Ω a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)] [∀ a, Finite (Ω a)]
  [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)] [∀ a, LinearBits (K a)]
  [∀ a, Finite (K a)] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))] [∀ a, AddCommGroup (K' a)]
  [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)] [∀ a, Bits (A a)] [∀ a, Coded (A a)] [∀ a, Coded (Idx (A a))]
  [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)] [∀ a, LinearBits (R a)]
  [∀ a, Finite (R a)] [∀ a, Bits (T a)] [∀ a, Coded (T a)] [∀ a, Coded (Idx (T a))] [∀ a, AddCommGroup (T a)]
  [∀ a, LinearBits (T a)] {G : ∀ a, V (n a) → V (n a) × F2}
  {X : ∀ a, SeededTexts (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

/-- A generator whose branching programs are written in polynomial time is computable in polynomial time. -/
theorem UStep.ptime (h : UStep e G c) : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2 :=
  have := h.seed
  (h.progs.pull _ ptree_ext).ptime (by ptime) (by ptime) .var

/-- **Encryption from a compression scheme** `X` and a generator `G` with seeds of `n` bits. The two conditions on `Y`
are the margin of Definition 14.1: the error `ν` is small, and `2^m` tables that share a seed are compressed with far
fewer gates than they have entries. The numbers `D` and `z` are the paper's Δ and J, and `Z` is the loss in security. -/
theorem exists_encryption_of_compression (le : PTree e small) (texts : UTexts e X Z₁) (rows : PTime small n₁)
    (cols : PTime small n₂) (step : UStep small G c) (hD : PTime small D) (hz : PTime small z) :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m : α → ℕ}, PTime small m → (PBound e fun a => 2 ^ m a) →
      ∃ Y Z, PBound small Y ∧ PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E => ∀ ν, 0 < D a → (X a).Correct (D a) ν →
        Y a * ν ≤ 1 → Y a * (Z₀ a + 2 ^ m a * Z₁ a + 1) ≤ 2 ^ (m a + (n₁ a + n₂ a)) →
        ∀ S S' ε, (X a).Secure S ε → Pseudorandom S ε (G a) → (S' + 1) * Z a ≤ S →
          E.Correct (1 / 2 ^ n a + 1 / 2 ^ z a) ∧ E.Secure S' ((S' + 1) * Z a * (ε + 1 / 2 ^ n a) + 1 / 2 ^ z a) := by
  obtain ⟨Z₀, hZ₀, obf⟩ := exists_ptime_compressing_obfuscator le texts rows cols step
  refine ⟨Z₀, hZ₀, fun {m} hm contexts => ?_⟩
  have hl : PTime small fun a => m a + (n₁ a + n₂ a) := by ptime
  have table : PBound e fun a => 2 ^ (m a + (n₁ a + n₂ a)) := (contexts.mul texts.points).of_le fun a => (pow_add ..).le
  -- Encryption needs an obfuscator for circuits of size `s > g` that saves the factor `g`.
  obtain ⟨g, hg, cca⟩ := exists_encryption_of_obfuscator hl step.seed step.ptime
  obtain ⟨s, hs, gates⟩ := (hg.add (.const 1)).exists_ptime
  -- The obfuscator `O` has errors. For most strings of `L` shifts, `O'` has none.
  obtain ⟨r, b, Y₁, O, hY₁, hO, good⟩ := obf hm hs hD contexts
  obtain ⟨L, b', Y₂, O', hL, hY₂, hO', perfect⟩ := hO.exists_perfect le hl hs step.seed hz step.ptime
    fun a => (Nat.succ_pos _).trans_le (gates a)
  -- `E` is the scheme for a given string of shifts, and `E'` draws the string with its key.
  obtain ⟨Z₃, hZ₃, ω, k, ρ, ct, E, hE, system⟩ :=
    cca Sigma.fst (le.pull _ ptree_ext) (table.pull _ ptree_ext) hO'
  obtain ⟨Z₃', hZ₃', bound⟩ := hZ₃.exists_forall_le (PSpace.cube hL).bounded
  obtain ⟨Z₄, hZ₄, ω', k', ρ', ct', E', hE', drawn⟩ := hE.exists_draw (.cube hL)
  refine ⟨fun a => (g a + 1) * ((Y₂ a + 1) * Y₁ a), fun a => (2 ^ (m a + (n₁ a + n₂ a)) + Z₃' a + Z₄ a + 2) ^ 8,
    by ptime, by ptime, ω', k', ρ', ct', E', hE', fun a ν pos correct rare saving S S' ε secure safe room => ?_⟩
  beta_reduce at rare saving room ⊢
  have nonneg := safe.nonneg
  obtain ⟨errs, hides⟩ := good a ν pos correct
  obtain ⟨few, hides'⟩ := perfect a
  replace system (y) := system ⟨a, y⟩
  dsimp only at system
  -- `W` bounds every size and every loss.
  have hB : 0 < Z₀ a + 2 ^ m a * Z₁ a + 1 := Nat.succ_pos _
  generalize Z₀ a + 2 ^ m a * Z₁ a + 1 = B at *
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (m a + (n₁ a + n₂ a)) + Z₃' a + Z₄ a + 2 := ⟨_, rfl⟩
  rw [← hW] at room ⊢
  have first : (Y₂ a + 1) * (Y₁ a * B) ≤ 2 ^ (m a + (n₁ a + n₂ a)) :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) saving
  have factor : Y₁ a ≤ Y₁ a * B := Nat.le_mul_of_pos_right _ hB
  rw [add_mul, one_mul] at first
  obtain ⟨two, h₀, h₁, h₂, h₃, h₄, h₅⟩ : 2 ≤ W ∧ 2 ^ (m a + (n₁ a + n₂ a)) ≤ W ∧ Y₁ a * B ≤ W ∧ Y₂ a * (Y₁ a * B) ≤ W ∧
    Z₃' a ≤ W ∧ Z₄ a ≤ W ∧ Y₁ a ≤ W := by omega
  have size : ((S' + 1) * W + 1) * W + W + W ≤ S := le_trans (by rw [mul_comm _ (W ^ 8)]; monomial_bound two) room
  have weaker {j : ℕ} : ε ≤ (W ^ j : ℕ) * ε :=
    le_mul_of_one_le_left nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
  -- The obfuscator with errors loses a factor W² in advantage, and removing the errors loses another W.
  have hidden : (O a).Hides (((S' + 1) * W + 1) * W + W) ((W ^ 2 : ℕ) * ε) := fun x x' same =>
    (hides S _ ε secure safe (by omega) x x' same).mono le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast show Y₁ a * 2 ^ (m a + (n₁ a + n₂ a)) ≤ W ^ 2 by monomial_bound two) nonneg)
  have hidden' (y) : (O' ⟨a, y⟩).Hides (((S' + 1) * W + 1) * W) ((W ^ 3 : ℕ) * ε) := fun x x' same =>
    (hides' _ _ _ (safe.mono (by omega) weaker) hidden (by omega) y x x' same).mono le_rfl (by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ nonneg
      generalize Y₁ a * B = B' at h₂
      exact_mod_cast show Y₂ a * B' * W ^ 2 ≤ W ^ 3 by generalize Y₂ a * B' = B'' at h₂; monomial_bound two)
  -- It remains to treat the shifts that remove all errors. Few do not, by the margin for the error.
  refine drawn a ((S' + 1) * W) S' _ _ _ (by positivity) (by positivity) (le_trans (Law.pr_mono _ fun y bad exact => ?_)
    (few (errs (le_trans (mul_le_mul_of_nonneg_right ?_ (correct.nonneg pos)) rare)))) (by gcongr)
  · -- By the margin for the size, the obfuscator compresses enough to give encryption.
    obtain ⟨right, safe'⟩ := system y (by have := gates a; omega)
      (le_trans ((Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))).trans_eq
        (by ring)) saving)
      exact
    refine bad ⟨right, fun σ _ A₁ A₂ q₁ q₂ => (safe' _ _ _ (safe.mono (by omega) weaker) (hidden' y)
      (Nat.mul_le_mul_left _ ((bound _).trans h₃)) σ A₁ A₂ q₁ q₂).trans ?_⟩
    have := (bound ⟨a, y⟩).trans h₃
    have loss : ((S' + 1) * W + 1) * Z₃ ⟨a, y⟩ * W ^ 3 ≤ W ^ 8 * (S' + 1) := by monomial_bound two
    exact_mod_cast loss_le nonneg (by positivity) (by positivity) (loss.trans_eq (mul_comm ..))
  · exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Pke.IndependentFactors
