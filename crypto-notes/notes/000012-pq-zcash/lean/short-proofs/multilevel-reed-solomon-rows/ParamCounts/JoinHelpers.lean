import ParamCounts.SeedTheorem
import ParamCounts.PaddedLength
import ParamCounts.ParameterNumbers
import PolyMultipliers.PolynomialCommitment
import PolyMultipliers.CompilerFacts
import PolyMultipliers.NamedLevelList
/-! Helpers for the joins and the built shapes. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B}

lemma gen_of_prime (hp : (finrank B F).Prime) {ζ : F}
    (h : ζ ∉ Set.range (algebraMap B F)) : IsGenerator B ζ :=
  have := IntermediateField.isSimpleOrder_of_finrank_prime B F hp
  (eq_bot_or_eq_top _).resolve_left fun e =>
    h (IntermediateField.mem_bot.1 (e ▸ IntermediateField.mem_adjoin_simple_self B ζ))

lemma card_outside [Fintype B] [Fintype F] (hB : Fintype.card B = 2 ^ 64) (hF : finrank B F = 3) :
    #{ζ : F | ζ ∉ Set.range (algebraMap B F)} = 2 ^ 192 - 2 ^ 64 := by
  have e : ({ζ : F | ζ ∉ Set.range (algebraMap B F)} : Finset F) = univ \ univ.image (algebraMap B F) := by
    ext; simp
  rw [e, card_univ_sdiff, card_image_of_injective _ (algebraMap B F).injective, card_univ,
    Module.card_eq_pow_finrank (K := B), hB, hF, ← pow_mul]

lemma pack_johnson {n a b L : ℕ} (hn : #Dom = n) (h0 : 1 ≤ b) (hb : b ≤ a) (h1 : n * (b - 1) < a ^ 2)
    (h : n * (a - b + 1) < (L + 1) * (a ^ 2 - n * (b - 1))) : pack Dom a b ≤ L := by
  have h1' : (n : ℝ) * (b - 1) < a ^ 2 := by exact_mod_cast h1
  have h' : (n : ℝ) * (a - b + 1) < (L + 1) * (a ^ 2 - n * (b - 1)) := by
    have := (Nat.cast_lt (α := ℝ)).2 h
    push_cast [Nat.cast_sub h1.le, Nat.cast_sub hb, Nat.cast_sub h0] at this
    exact this
  have := pack_le (Dom := Dom) (j := 0) (a := a) h0 hb (by simpa [hn] using h1')
  simp only [hn, Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero] at this
  have := this.trans_lt ((div_lt_iff₀ (by linarith)).2 h')
  exact Nat.le_of_lt_succ (by exact_mod_cast this)

lemma powers_indep (ρ : ℕ) {c : ℕ} (hc : 0 < c) :
    LinearIndependent B fun j : Fin ρ => (X ^ (c * j) : B[X]) := by
  have := (basisMonomials B).linearIndependent.comp (fun j : Fin ρ => c * j)
    fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_left hc h)
  convert this using 2
  simp [monomial_one_right_eq_X_pow]

lemma split_any (B I : Type) [Field B] [Fintype I] {μ : ℕ} (h : Fintype.card I = μ) (hμ : 0 < μ) :
    Nonempty (Split B B I μ) :=
  let ⟨σ, _⟩ := split_monomial B hμ
  ⟨{ σ with b := σ.b.reindex (Fintype.equivFinOfCardEq h).symm }⟩

lemma fields_exist : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B)
    (_ : Fintype F), Fintype.card B = 2 ^ 64 ∧ finrank B F = 3 :=
  ⟨GaloisField 2 64, FiniteField.Extension (GaloisField 2 64) 2 3, inferInstance, inferInstance,
    inferInstance, Fintype.ofFinite _, Fintype.ofFinite _,
    (@Nat.card_eq_fintype_card _ (_)).symm.trans (GaloisField.card 2 64 (by norm_num)),
    FiniteField.finrank_extension _ _ _⟩

end SeedParamCount
