import BlockCiphers.SchemeSecurity.Encryption.Ingredients
import BlockCiphers.Statements.SchemeSecurity
import BlockCiphers.SumsOfProducts.Outline

/-! # Encryption from pseudorandom formulas

The general construction of the companion paper (note 000018) has three hypotheses: pads, a shallow weak pseudorandom function, and a
hard hint problem. It works with tables of 2^n bits in time 2^O(n), so tables that look random to circuits of size
2^(n^δ) give a polynomial-time scheme with quasi-polynomial security. If natural properties against NC¹ do not exist,
then there are such tables, and they are short sums of products. These give the first two hypotheses.

The paper first obtains a pseudorandom formula and then writes it as a sum of products. The formal proof applies the
minimax argument to the sums of products directly, and it makes the weak pseudorandom function from them as well. It
goes through the construction once more for these tables, and it does not quote the general theorem of the companion
paper.

Here `UpExp w α` says that w(n) ≤ n^(α + o(1)), and the arguments `p 1` stand for the exponent p/1. -/

open scoped Classical

namespace BlockCiphers.SchemeSecurity
open Pke Filter
open NaturalProperties (ExistAgainstNC1)
open Pke.WeakPrfs (HardAt TableAt' DecAt)
open ThreeXors (Encryption NoPropertyAgainstFormulas NoPropertyAgainstSums HintingPRG ProjectionKDM)

/-! ## Pseudorandom tables from the absence of natural properties -/

/-- A property on few variables is also one on more variables. So if there is none of size 2^μ, then there is none of size
2^(μ^p) against a depth that is larger by a constant factor. -/
theorem no_larger_properties (formulas : ¬ExistAgainstNC1) (p : ℕ) : NoPropertyAgainstFormulas p 1 :=
  PropertySize.delta_free (NaturalProperties.noNatural formulas) p 1 one_pos

/-- Nor is there a property of size 2^(μ^p) that rejects all short sums of products. -/
theorem no_property_against_sums (formulas : ¬ExistAgainstNC1) (p : ℕ) : NoPropertyAgainstSums p 1 := by
  obtain ⟨d, N, noTest⟩ := no_larger_properties formulas p
  obtain ⟨q, c, N', sums⟩ := SumsOfProducts.shallow_functions_are_sums d
  refine ⟨q, c, N + N', fun μ large => ?_⟩
  obtain ⟨Λ, short, isSum⟩ := sums μ (by omega)
  -- Such a property would also reject all shallow functions.
  exact ⟨Λ, short, fun k size test => noTest μ (by omega) k size (ThreeXors.Nat'.natural_mono test le_rfl isSum)⟩

/-- **Minimax.** For every δ > 1 some random family of 2^n tables on n variables looks uniform to circuits of size
2^(n^δ), although each of its tables is a sum of 2^w(n) products with w(n) ≤ n^(α + o(1)) and α < 1. This is the meaning
of `TableAt' δ w`. -/
theorem pseudorandom_tables (formulas : ¬ExistAgainstNC1) {δ : ℝ} (one_lt_δ : 1 < δ) :
    ∃ w : ℕ → ℕ, (∃ α < 1, UpExp w α) ∧ TableAt' δ w :=
  let ⟨p, δ_lt⟩ := exists_nat_gt δ
  Pke.WeakPrfs.tableAt'_of_noNatural (a := p) (b := 1) one_pos one_lt_δ (by rwa [Nat.cast_one, div_one])
    (no_property_against_sums formulas p)

/-! ## The general construction at quasi-polynomial security levels -/

/-- Such tables give a generalized weak pseudorandom function with the same security, of multiplicative depth (log n)^i
and of size 2^w'(n). This is the meaning of `DecAt`. -/
theorem shallow_weak_function {δ α : ℝ} {w : ℕ → ℕ} (tables : TableAt' δ w) (few : UpExp w α) (α_lt : α < 1)
    (one_lt_δ : 1 < δ) :
    ∃ (w' : ℕ → ℕ) (α' : ℝ) (i : ℕ), α' < 1 ∧ UpExp w' α' ∧ (∀ n, w n ≤ w' n) ∧ DecAt δ w' fun n => n.log2 ^ i :=
  Pke.WeakPrfs.decAt_of_tableAt tables few α_lt one_lt_δ

/-- The tables, which supply the pads, the weak pseudorandom function and the hint problem together give PKE(β) for all
β < min(γ, δ). -/
theorem general_construction {α β γ δ : ℝ} {w : ℕ → ℕ} {i : ℕ} (tables : TableAt' δ w)
    (weakFunction : DecAt δ w fun n => n.log2 ^ i) (hints : HardAt γ) (few : UpExp w α) (α_lt : α < 1)
    (one_lt_γ : 1 < γ) (β_lt_γ : β < γ) (one_lt_δ : 1 < δ) (β_lt_δ : β < δ) :
    Notions.EncryptionAtLevel Notions.PolyTime β :=
  Pke.WeakPrfs.encryption_of_dec tables weakFunction few α_lt hints one_lt_γ β_lt_γ one_lt_δ β_lt_δ

/-- **Encryption from pseudorandom formulas and the hint problem.** -/
theorem encryption_of_hard_hints {γ : ℝ} {a b : ℕ} (b_pos : 0 < b) (one_lt_γ : 1 < γ) (β_lt_γ : (a : ℝ) / b < γ)
    (formulas : ¬ExistAgainstNC1) (hints : HardAt γ) : Encryption a b := by
  obtain ⟨w, ⟨α, α_lt, few⟩, tables⟩ := pseudorandom_tables formulas one_lt_γ
  obtain ⟨w', α', i, α'_lt, few', w_le, weakFunction⟩ := shallow_weak_function tables few α_lt one_lt_γ
  exact ThreeXors.Bridge.encryption b_pos <|
    general_construction (tables.mono w_le) weakFunction hints few' α'_lt one_lt_γ β_lt_γ one_lt_γ β_lt_γ

/-- The same from the hint problem with L hidden bits and maps of size L³, at a real exponent. -/
theorem encryption_of_standard_hints {γ : ℝ} {a b : ℕ} (b_pos : 0 < b) (one_lt_γ : 1 < γ) (β_lt_γ : (a : ℝ) / b < γ)
    (formulas : ¬ExistAgainstNC1) (hints : Pke.IndependentFactors.HintsHard γ) : Encryption a b :=
  let ⟨_, above, below⟩ := exists_between (max_lt β_lt_γ one_lt_γ)
  encryption_of_hard_hints b_pos (max_lt_iff.1 above).2 (max_lt_iff.1 above).1 formulas
    (Pke.WeakPrfs.hardAt_of_hintsHard one_lt_γ below hints)

/-! ## The hint problem from other forms of circular security -/

open ThreeXors.Bridge ThreeXors.Split

/-- The security game of a hinting generator, and that of an encryption of the labels under the hidden bits, are
generalized hint problems. -/
theorem hints_from_circular_security {g h : ℕ} {γ : ℝ} (h_pos : 0 < h) (one_lt_exponent : h < g)
    (γ_lt : γ < (g : ℝ) / h) : ThreeXors.HintsHard g h ∨ HintingPRG g h ∨ ProjectionKDM g h → HardAt γ
  | .inl hard => Pke.WeakPrfs.hardAt_of_hintsHard (one_lt h_pos one_lt_exponent) γ_lt (hintsHard h_pos hard)
  | .inr (.inl generator) => Pke.WeakPrfs.hardAt_of_hinting h_pos one_lt_exponent γ_lt generator
  | .inr (.inr scheme) => Pke.WeakPrfs.hardAt_of_kdm h_pos one_lt_exponent γ_lt scheme

/-! ## Part (a) of the general theorem -/

theorem encryption_from_circular_security : Statements.EncryptionFromCircularSecurity := by
  intro formulas g h a b h_pos b_pos one_lt_exponent β_lt circular
  -- Choose γ between max(β, 1) and g/h.
  obtain ⟨γ, above, below⟩ := exists_between (max_lt (frac_lt h_pos b_pos β_lt) (one_lt h_pos one_lt_exponent))
  obtain ⟨β_lt_γ, one_lt_γ⟩ := max_lt_iff.1 above
  have hints : HardAt γ := hints_from_circular_security h_pos one_lt_exponent below circular
  exact encryption_of_hard_hints b_pos one_lt_γ β_lt_γ formulas hints

end BlockCiphers.SchemeSecurity
