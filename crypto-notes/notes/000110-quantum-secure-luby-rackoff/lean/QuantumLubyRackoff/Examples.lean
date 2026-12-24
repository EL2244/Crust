import QuantumLubyRackoff.Statements
import Shared.Cryptography.Definitions.Feistel
import Shared.Probability.Basic
import Shared.Probability.Independence
import QuantumLubyRackoff.Method.Measurement

/-! # Checks on the definitions

The ciphers are those of the paper, the hypotheses of the theorems can be met and can fail, and the five-round bound has the
values that the paper quotes. The check on the attacker is in `Attacks.lean`: in the same games, it breaks each cipher with
one round fewer. -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv
variable {n : ℕ}

theorem evenMansour_one (P : Perm (Word n)) (k₀ k₁ x : Word n) : evenMansour ![P] ![k₀, k₁] x = P (x + k₀) + k₁ := rfl

theorem evenMansour_two (P₁ P₂ : Perm (Word n)) (k₀ k₁ k₂ x : Word n) :
    evenMansour ![P₁, P₂] ![k₀, k₁, k₂] x = P₂ (P₁ (x + k₀) + k₁) + k₂ := rfl

/-- Equation (1.1). -/
theorem feistel_words (f₁ f₂ f₃ f₄ f₅ : Word n → Word n) (ℓ r : Word n) :
    let a := ℓ + f₁ r
    let b := r + f₂ a
    let c := a + f₃ b
    let d := b + f₄ c
    let u := c + f₅ d
    feistel ![f₁, f₂, f₃, f₄] (ℓ, r) = (c, d) ∧ feistel ![f₁, f₂, f₃, f₄, f₅] (ℓ, r) = (u, d) := ⟨rfl, rfl⟩

/-- The textbook network, which swaps the halves in every round, differs only by a last swap when the number of rounds is odd. -/
theorem feistel_textbook {r : ℕ} (f : Fin r → Word n → Word n) (x : Block n) :
    Cryptography.feistel f x = if r % 2 = 0 then feistel f x else (feistel f x).swap := by
  have lastRound (r : ℕ) (f : Fin (r + 1) → Word n → Word n) (x : Block n) :
      Cryptography.feistel f x = Cryptography.feistelRound (f (.last r)) (Cryptography.feistel (Fin.init f) x) := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih => exact ih (fun i => f i.succ) _
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [lastRound, ih, feistel]
    split_ifs <;> first | omega | rfl

/-- Theorem 1.1 covers three independent keys. -/
theorem independent_keys (i : Fin 3) : (unif (Fin 3 → Word n)).map (· i) = unif (Word n) := by
  rw [unif_pi fun _ : Fin 3 => Word n, Law.pi_map_apply]

/-- It also covers one key that is used three times. -/
theorem equal_keys (i : Fin 3) : ((unif (Word n)).map fun k (_ : Fin 3) => k).map (· i) = unif (Word n) := rfl

open Matrix Shared.Quantum in
/-- The revealed key matters. Let the oracle hold one uniform bit, which in the real world is the key. The two worlds are then
the same, but an attacker who reads the bit and is told the key has the advantage 1/2. -/
theorem revealed_key_helps : ∃ (A : Attacker Unit (ZMod 2)) (M : ZMod 2 → _), (∀ k, IsEffect (M k)) ∧
    advantageGivenKey A M (unif _) (fun k => .pure fun _ => k) (law fun k _ => k) = 1 / 2 := by
  let A : Attacker Unit (ZMod 2) :=
    { Work := Unit, queries := 1, start := ket (((), 0), ()), start_isState := isState_ket _, step := fun _ => 1
      step_isUnitary := fun _ => isUnitary_one, output := fun _ => true }
  have reads (b k : ZMod 2) : acceptsWith A (proj (·.1.2 = k)) (.pure fun _ => b) = if b = k then 1 else 0 := by
    have state : A.state (standardOracle fun _ => b) A.queries = ket (((), b), ()) := by
      ext ⟨⟨_, y⟩, _⟩
      simp [A, QueryAlgorithm.state, evolve, mulVec_ket, standardOracle, basisMap, ket_apply]
    simp only [acceptsWith, Law.ex_pure, state, expectation_proj_ketbra, outcomeProb_ket]
  refine ⟨A, fun k => proj (·.1.2 = k), fun _ => isEffect_proj _, ?_⟩
  have ideal (k : ZMod 2) : acceptsWith A (proj (·.1.2 = k)) (law fun k _ => k) = 1 / 2 :=
    ((unif _).ex_congr (reads · k)).trans (by simp [ex_unif])
  simp only [advantageGivenKey, reads, ideal, ite_true, Law.ex_const]
  norm_num

theorem xorUniversal_random {G : Type} [AddCommGroup G] [Finite G] : XorUniversal (random : Law (G → G)) := by
  classical
  refine fun w w' ne => Law.ext' fun φ => ?_
  rw [random, unif_pi fun _ : G => G, Law.ex_map, Law.ex_pi_update _ w]
  simp only [Function.update_self, Function.update_of_ne ne.symm, ex_unif_comp (law_add_right _), Law.ex_const]

/-- Multiplication by a uniform element of a field with 2ⁿ elements is XOR-universal. -/
theorem xorUniversal_mul {F : Type} [Field F] [Finite F] (e : F ≃+ Word n) :
    XorUniversal ((unif F).map fun s w => e (s * e.symm w)) := fun w w' ne => by
  have nonzero : e.symm (w + w') ≠ 0 := by rwa [e.symm.map_ne_zero_iff, ← ZModModule.sub_eq_add, sub_ne_zero]
  simp only [Law.map_map, ← map_add, ← mul_add]
  exact law_bijective (e.bijective.comp (mulRight_bijective₀ _ nonzero))

/-- So is a pairwise independent function. Hence Corollary 13.2 covers five 2q-wise independent rounds. -/
theorem xorUniversal_of_kWiseUniform {F : Law (Word n → Word n)} {k : ℕ} (h : F.KWiseUniform k) (two : 2 ≤ k) :
    XorUniversal F := fun w w' ne => by
  have pair := (h {w, w'} (Finset.card_le_two.trans two)).trans (Law.kWiseUniform_unif 2 {w, w'} Finset.card_le_two).symm
  exact (congrArg (·.map fun g => g ⟨w, by simp⟩ + g ⟨w', by simp⟩) pair).trans (xorUniversal_random w w' ne)

/-- A fixed function is not XOR-universal. -/
theorem not_xorUniversal_pure (pos : 1 ≤ n) (f : Word n → Word n) : ¬XorUniversal (.pure f) := fun h => by
  have ne : (0 : Word n) ≠ 1 := fun e => by simpa using congrFun e ⟨0, pos⟩
  have never := congrArg (·.pr (· = f 0 + f 1 + 1)) (h 0 1 ne)
  simp only [Law.map_pure, Law.pr_pure, pr_unif_eq] at never
  rw [ite_eq_right (by simpa using ne.symm)] at never
  exact absurd never (by positivity)

/-- Section 5: on a block of 128 bits, the five-round bound reaches 1/2 at about 2¹⁹ queries. -/
theorem bound_for_128_bits : fiveRoundBound 64 (2 ^ 18) < 1 / 2 ∧ 1 / 2 < fiveRoundBound 64 (2 ^ 19) := by
  have root : √((2 : ℝ) ^ 64) = 2 ^ 32 := by rw [pow_mul 2 32 2, Real.sqrt_sq (by positivity)]
  have below : √(((2 ^ 18 : ℕ) : ℝ) ^ 3) ≤ 2 ^ 27 := Real.sqrt_le_iff.2 (by norm_num)
  have above : 1.4 * 2 ^ 28 ≤ √(((2 ^ 19 : ℕ) : ℝ) ^ 3) := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [fiveRoundBound, root, Nat.cast_pow, Nat.cast_ofNat] at below above ⊢
  constructor <;> linarith

/-- On a block of 1600 bits, it is still below 2⁻²⁰⁰ after 2¹²⁸ queries. -/
theorem bound_for_1600_bits : fiveRoundBound 800 (2 ^ 128) < 1 / 2 ^ 200 := by
  have root (k : ℕ) : √((2 : ℝ) ^ (k * 2)) = 2 ^ k := by rw [pow_mul, Real.sqrt_sq (by positivity)]
  rw [fiveRoundBound, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, root 192, root 400, pow_add 2 200 200]
  norm_num

end QuantumLubyRackoff
