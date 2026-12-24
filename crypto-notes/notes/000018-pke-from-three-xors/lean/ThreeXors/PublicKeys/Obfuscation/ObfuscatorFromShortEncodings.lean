import ThreeXors.Compression.Decoding.WeakeningCorrectness
import ThreeXors.PublicKeys.Obfuscation.FromCompressingObfuscator

/-! # Obfuscation from a compression scheme

A form of Theorem 14.3. A compression scheme (`SeededTexts`) and a pseudorandom generator, both computable in polynomial
time, give a polynomial-time obfuscator with a common random string (`obfuscation_of_compression_scheme`). The proof
builds a compressing obfuscator, removes its error with a random shift that becomes the common string, and then passes
to any number of inputs. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Pke.Keys Pke.IndependentFactors Unif

variable {α : Type} {e small : α → Unif.Tree} {n₁ n₂ n c Z₁ D z l' s' : α → ℕ} {Ω K K' A R T : α → Type}
  [∀ a, Bits (Ω a)] [∀ a, Coded (Ω a)] [∀ a, Coded (Idx (Ω a))] [∀ a, AddCommGroup (Ω a)] [∀ a, LinearBits (Ω a)]
  [∀ a, Finite (Ω a)] [∀ a, Bits (K a)] [∀ a, Coded (K a)] [∀ a, Coded (Idx (K a))] [∀ a, AddCommGroup (K a)]
  [∀ a, LinearBits (K a)] [∀ a, Finite (K a)] [∀ a, Bits (K' a)] [∀ a, Coded (K' a)] [∀ a, Coded (Idx (K' a))]
  [∀ a, AddCommGroup (K' a)] [∀ a, LinearBits (K' a)] [∀ a, Finite (K' a)] [∀ a, Bits (A a)] [∀ a, Coded (A a)]
  [∀ a, Coded (Idx (A a))] [∀ a, Bits (R a)] [∀ a, Coded (R a)] [∀ a, Coded (Idx (R a))] [∀ a, AddCommGroup (R a)]
  [∀ a, LinearBits (R a)] [∀ a, Finite (R a)] [∀ a, Bits (T a)] [∀ a, Coded (T a)] [∀ a, Coded (Idx (T a))]
  [∀ a, AddCommGroup (T a)] [∀ a, LinearBits (T a)] {G : ∀ a, V (n a) → V (n a) × F2}
  {X : ∀ a, SeededTexts (V (n₁ a)) (V (n₂ a)) (Ω a) (K a) (K' a) (A a) (R a) (T a)}

/-- **Obfuscation from compression** (a form of Theorem 14.3). The two conditions with `Y` are the margin (14.1): the
decoding error is small, and the compression saves more than the overhead. Then all strings but a fraction 2^-z give a
perfectly correct obfuscator for `l'` inputs and `s'` gates, with a loss of 2^l' times a polynomial `Z`. -/
theorem obfuscation_of_compression_scheme (le : PTree e small) (texts : UTexts e X Z₁) (rows : PTime small n₁)
    (cols : PTime small n₂) (step : UStep small G c) (hD : PTime small D) (hz : PTime small z)
    (hl' : PTime small l') (hs' : PTime small s') :
    ∃ Z₀, PBound e Z₀ ∧ ∀ {m : α → ℕ}, PTime small m → (PBound e fun a => 2 ^ m a) →
      ∃ Y Z, PBound small Y ∧ PBound e Z ∧ ExistsUPub e l' s' fun a _ _ _ O =>
        ∀ ν, 0 < D a → (X a).Correct (D a) ν →
        Y a * ν ≤ 1 → Y a * (Z₀ a + 2 ^ m a * Z₁ a + 1) ≤ 2 ^ (m a + (n₁ a + n₂ a)) →
        ∀ S S' ε, (X a).Secure S ε → Pseudorandom S ε (G a) → (S' + 1) * Z a ≤ S →
          Good O S' (2 ^ l' a * (Z a * ε)) (1 / 2 ^ z a) := by
  -- The work `Z₀` on the seeds is fixed first, and then the number of slices.
  obtain ⟨Z₀, hZ₀, obf⟩ := exists_ptime_compressing_obfuscator le texts rows cols step
  refine ⟨Z₀, hZ₀, fun {m} hm contexts => ?_⟩
  have hl : PTime small fun a => m a + (n₁ a + n₂ a) := hm.addNat (rows.addNat cols)
  have table : PBound e fun a => 2 ^ (m a + (n₁ a + n₂ a)) := (contexts.mul texts.points).of_le fun a => (pow_add ..).le
  -- The last step says how many gates `s` the compressing obfuscator has to handle.
  obtain ⟨g, hg, allInputs⟩ := obfuscation_of_compressing_obfuscator hl step.seed step.ptime hl' hs'
  obtain ⟨s, hs, gates⟩ := (hg.add (.const 1)).exists_ptime
  -- `O` is compressing (Proposition 14.6), `O'` also has no error (Lemma 14.7), and `E` takes `l'` inputs.
  obtain ⟨r, b, Y₁, O, hY₁, hO, good⟩ := obf hm hs hD contexts
  obtain ⟨L, b', Y₂, O', hL, hY₂, hO', perfect⟩ := hO.exists_perfect le hl hs step.seed hz step.ptime
    fun a => (Nat.succ_pos _).trans_le (gates a)
  obtain ⟨Z₃, hZ₃, ω, ρ, ct, E, hE, system⟩ :=
    allInputs Sigma.fst (le.pull _ ptree_ext) (table.pull _ ptree_ext) hO'
  obtain ⟨Z₃', hZ₃', bound⟩ := hZ₃.exists_forall_le (PSpace.cube hL).bounded
  -- Publish the shift, and choose the overhead and the loss.
  obtain ⟨ω', ρ', ct', E', hE', drawn⟩ := hE.exists_draw (.cube hL) (hl'.pull id le) (hs'.pull id le)
  refine ⟨fun a => (g a + 1) * ((Y₂ a + 1) * Y₁ a), fun a => (2 ^ (m a + (n₁ a + n₂ a)) + Z₃' a + 2) ^ 8,
    (hg.add (.const 1)).mul ((hY₂.add (.const 1)).mul hY₁), ((table.add hZ₃').add (.const 2)).pow 8,
    ω', ρ', ct', E', hE', fun a ν pos correct rare saving S S' ε secure safe room => ?_⟩
  beta_reduce at rare saving room ⊢
  have nonneg := safe.nonneg
  obtain ⟨errs, hides⟩ := good a ν pos correct
  obtain ⟨few, hides'⟩ := perfect a
  replace system (y) := system ⟨a, y⟩
  dsimp only at system
  have hB : 0 < Z₀ a + 2 ^ m a * Z₁ a + 1 := Nat.succ_pos _
  generalize Z₀ a + 2 ^ m a * Z₁ a + 1 = B at *
  -- By the margin both compressing obfuscators are smaller than the truth table, so `W` bounds all sizes and losses.
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (m a + (n₁ a + n₂ a)) + Z₃' a + 2 := ⟨_, rfl⟩
  rw [← hW] at room ⊢
  have first : (Y₂ a + 1) * (Y₁ a * B) ≤ 2 ^ (m a + (n₁ a + n₂ a)) :=
    le_trans (by rw [mul_assoc, mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) saving
  have factor : Y₁ a ≤ Y₁ a * B := Nat.le_mul_of_pos_right _ hB
  rw [add_mul, one_mul] at first
  obtain ⟨two, h₀, h₁, h₂, h₃, h₅⟩ : 2 ≤ W ∧ 2 ^ (m a + (n₁ a + n₂ a)) ≤ W ∧ Y₁ a * B ≤ W ∧ Y₂ a * (Y₁ a * B) ≤ W ∧
    Z₃' a ≤ W ∧ Y₁ a ≤ W := by omega
  have size : (S' + 1) * W + W + W ≤ S := le_trans (by rw [mul_comm _ (W ^ 8)]; monomial_bound two) room
  have weaker {j : ℕ} : ε ≤ (W ^ j : ℕ) * ε :=
    le_mul_of_one_le_left nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
  -- `O` is secure, and so is `O'` for every shift.
  have hidden : (O a).Hides ((S' + 1) * W + W) ((W ^ 2 : ℕ) * ε) := fun x x' same =>
    (hides S _ ε secure safe (by omega) x x' same).mono le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast show Y₁ a * 2 ^ (m a + (n₁ a + n₂ a)) ≤ W ^ 2 by monomial_bound two) nonneg)
  have hidden' (y) : (O' ⟨a, y⟩).Hides ((S' + 1) * W) ((W ^ 3 : ℕ) * ε) := fun x x' same =>
    (hides' _ _ _ (safe.mono (by omega) weaker) hidden (by omega) y x x' same).mono le_rfl (by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ nonneg
      generalize Y₁ a * B = B' at h₂
      exact_mod_cast show Y₂ a * B' * W ^ 2 ≤ W ^ 3 by generalize Y₂ a * B' = B'' at h₂; monomial_bound two)
  -- Few shifts leave an error. For every other shift `y`, the obfuscator `E` is perfectly correct and secure.
  refine (drawn a S' _ 0 _ le_rfl (le_trans (Law.pr_mono _ fun y bad exact => ?_)
    (few (errs (le_trans (mul_le_mul_of_nonneg_right ?_ (correct.nonneg pos)) rare))))).mono le_rfl le_rfl
    (zero_add _).le
  · have fine := system y (by have := gates a; omega)
      (le_trans ((Nat.mul_le_mul (Nat.le_add_right _ 1) (Nat.mul_le_mul_right _ (Nat.le_add_right _ 1))).trans_eq
        (by ring)) saving)
      exact _ S' _ (safe.mono (by omega) weaker) (hidden' y) (Nat.mul_le_mul_left _ ((bound _).trans h₃))
    refine bad (fine.mono le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    have := (bound ⟨a, y⟩).trans h₃
    have loss : Z₃ ⟨a, y⟩ * W ^ 3 ≤ W ^ 8 := by monomial_bound two
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast loss) nonneg
  · exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end Pke.Schemes
