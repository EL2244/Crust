import BlockCiphers.Scheme.Amplification
import BlockCiphers.Scheme.FromThreeXors
import BlockCiphers.ShortWitnesses
import BlockCiphers.Statements.Scheme

/-! # What the scheme needs

The encryption scheme is that of the companion paper (note 000018), and it never runs the cipher. Its security proof has two
requirements, and each theorem about a cipher is proved by meeting them.

1. Pseudorandom formulas: some functions of logarithmic depth have truth tables that look random. In Lean this is
   `¬NaturalProperties.ExistAgainstNC1`, the absence of natural properties against NC¹.
2. The hint problem is hard. For each hidden bit an instance has two strings. The one that the bit selects is a known
   function of all hidden bits, and the other one is uniform. `HardAt γ` says that for all large L some such function of
   polynomial size, with strings of L bits, has a hidden bit that size 2^((log L)^γ) does not suffice to predict. The
   function may also read a public string.

Depth enters only through the first requirement: the table of a shallow function is a short sum of products. The
tables that ignore one group of variables form a linear code of low rate, so a pseudorandom formula gives a pseudorandom
sum of products of codewords. The noise of the scheme is made of such sums with independent factors, and the proof makes
the factors independent by adding masks. The cross terms then behave like the gates of a garbled circuit, and an
instance of the hint problem supplies its input labels.

This module gives the theorem on the scheme in the forms that the later sections use. The steps of its proof are in
`BlockCiphers.SumsOfProducts`, `BlockCiphers.SchemeSecurity` and `BlockCiphers.ShortWitnesses`. -/

open scoped Classical

namespace BlockCiphers
open ThreeXors (Encryption IsShortSumOfProducts IsFormula NoPropertyAgainstSums Table)
open Pke.WeakPrfs (HardAt)

/-! ## Where depth is used -/

/-- The table of every shallow function is a short sum of products. This is the step that looks at the gates of a formula,
and it is false relative to a random oracle. -/
theorem sums_of_products : Statements.SumsOfProducts := SumsOfProducts.shallow_functions_are_sums

/-- If no efficient test recognizes the tables of shallow functions, then none recognizes short sums of products, even in
size 2^(μ^p). -/
theorem pseudorandom_sums_of_products (formulas : ¬NaturalProperties.ExistAgainstNC1) (p : ℕ) :
    NoPropertyAgainstSums p 1 :=
  SchemeSecurity.no_property_against_sums formulas p

/-! ## The scheme from the hint problem -/

/-- The hint problem is hard at every quasi-polynomial size. -/
def HintProblemIsHard : Prop := ∀ γ : ℕ, HardAt ((γ : ℝ) / (1 : ℕ))

/-- The two requirements, with the hint problem hard at γ = g/h > 1, give PKE(β) for all β = a/b < γ. -/
theorem encryption_below_gamma {g h a b : ℕ} (h_pos : 0 < h) (b_pos : 0 < b) (one_lt_γ : h < g) (β_lt_γ : a * h < g * b)
    (formulas : ¬NaturalProperties.ExistAgainstNC1) (hints : HardAt ((g : ℝ) / h)) : Encryption a b :=
  encryption_of_sums_of_products h_pos one_lt_γ b_pos β_lt_γ hints (pseudorandom_sums_of_products formulas (g + 1))

/-- The two requirements give PKE(β) for every β. This is the form of part (a) that the later sections use. -/
theorem encryption_of_requirements (formulas : ¬NaturalProperties.ExistAgainstNC1) (hints : HintProblemIsHard) : PKEForEveryBeta :=
  fun a b b_pos =>
    have β_lt_γ : a * 1 < (a + 2) * b := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ b_pos)
    encryption_below_gamma one_pos b_pos (by omega) β_lt_γ formulas (hints (a + 2))

/-! ## The three parts of the theorem on the scheme

Each part is a case of the general theorem, whose proof in `SchemeSecurity` and `ShortWitnesses` turns the hypothesis
into `HardAt γ` and then argues as above. Part (a) assumes `HintsHard`, the form of the hint problem in which the solver
receives a description of the map. -/

theorem scheme_from_hint_problem : Statements.SchemeFromHintProblem :=
  fun formulas g h a b h_pos b_pos one_lt_γ β_lt_γ hints =>
    SchemeSecurity.encryption_from_circular_security formulas g h a b h_pos b_pos one_lt_γ β_lt_γ (.inl hints)

theorem scheme_from_key_dependent_messages : Statements.SchemeFromKeyDependentMessages :=
  fun formulas g h a b h_pos b_pos one_lt_γ β_lt_γ secure =>
    SchemeSecurity.encryption_from_circular_security formulas g h a b h_pos b_pos one_lt_γ β_lt_γ (.inr (.inr secure))

theorem scheme_from_short_witnesses : Statements.SchemeFromShortWitnesses :=
  fun formulas g h a b h_pos b_pos half_lt_σ β_lt witnesses =>
    ShortWitnesses.encryption_from_worst_case_hardness formulas g h a b h_pos b_pos half_lt_σ β_lt
      (.inr (.inl witnesses))

end BlockCiphers
