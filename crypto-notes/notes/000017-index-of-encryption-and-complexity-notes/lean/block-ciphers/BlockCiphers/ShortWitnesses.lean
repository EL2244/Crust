import BlockCiphers.SchemeSecurity
import BlockCiphers.SchemeSecurity.Background.Arithmetic.LogarithmicSlack
import BlockCiphers.ShortWitnesses.Assumptions.FromSatisfiabilityToParity
import BlockCiphers.Statements.ShortWitnesses

/-! # The hint problem from short witnesses

By isolation, deciding whether a witness of v bits exists comes down to a sum over v Boolean variables. A solver for the
hint problem with 2^u hidden bits computes such sums for v almost u². As in the sum-check protocol, the reduction removes
the variables in steps, about u at a time, and it has room for almost u steps. So hardness 2^(v^σ) of the sum gives
hardness about 2^(u^(2σ)) of the hint problem, which is superpolynomial in 2^u if σ > 1/2.

The formal reduction is a variant of the printed one with a different construction: it sums polynomials over finite
fields, and the paper sums branching programs. Its steps are in the folders `Summation` and `KeysWithoutSampler`. -/

open scoped Classical

namespace BlockCiphers.ShortWitnesses
open Pke Filter ThreeXors.Bridge ThreeXors.Split
open NaturalProperties (ExistAgainstNC1)
open Pke.Kdm (SumsHard)
open ThreeXors (Encryption ThreeSatHard ShortWitnessesAreHard)

/-! ## Short keys from pseudorandom formulas -/

/-- For some c and all large n, a key of n^c bits generates a table of 2^n bits that looks uniform to circuits of size
2^(n²). Each entry has a branching program and a circuit of size n^c. The distribution of the key is arbitrary. -/
def ShortKeysExist : Prop := ∃ c : ℕ, 2 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (key : Ω → V (n ^ c)) (entry : V (n ^ c) → V n → F2),
    HasProg (fun p : V (n ^ c) × V n => entry p.1 p.2) (n ^ c) ∧
    HasCirc (fun p : V (n ^ c) × V n => entry p.1 p.2) (n ^ c) ∧
    Pseudorandom (IndependentFactors.level 2 n) (1 / IndependentFactors.level 2 n) fun ω => entry (key ω)

/-- The description of a pseudorandom formula serves as such a key. -/
theorem short_keys (formulas : ¬ExistAgainstNC1) : ShortKeysExist :=
  Pke.WeakPrfs.codesAt (δ := 2) (by norm_num) (NaturalProperties.noNatural formulas)

/-! ## Hard sums -/

/-- The isolation technique of Valiant and Vazirani: if 3-SAT or short witnesses are hard at the exponent g/h, then ⊕SAT
is hard at every smaller exponent g'/h'. -/
theorem parity_is_hard {g h g' h' : ℕ} (h'_pos : 0 < h') (smaller : g' * h < g * h') :
    ThreeSatHard g h ∨ ShortWitnessesAreHard g h → ThreeXors.ParitySatHard g' h'
  | .inl hard => SizeBridge.threeSatStep h'_pos smaller hard
  | .inr hard => SizeBridge.witnessStep h'_pos smaller hard

/-- ⊕SAT is the sum of a universal formula over all assignments. `SumsHard σ` says that sums over v bits of polynomials
of quasi-polynomial degree and size need circuits of size 2^(v^σ). -/
theorem sums_are_hard {g h : ℕ} (h_pos : 0 < h) (hard : ThreeXors.ParitySatHard g h) : SumsHard ((g : ℝ) / h) :=
  IndependentFactors.sumsHard' (paritySat h_pos hard)

/-! ## Where the square comes from -/

/-- **From sums to the hint problem.** If sums are hard at the exponent σ, then the hint problem is hard at every
quasi-polynomial exponent γ < 2σ.

The finite form is `theoremSumH` in `KeysWithoutSampler/SumsFromSolverWithHeaders.lean`: with these keys, a solver for
maps of size 2^u computes sums over v bits as long as v, times a factor that is polylogarithmic in u, is at most u². -/
theorem hints_from_sums {γ σ : ℝ} (keys : ShortKeysExist) (sums : SumsHard σ) (one_lt_γ : 1 < γ) (σ_pos : 0 < σ)
    (γ_lt : γ < 2 * σ) : IndependentFactors.HintsHard γ :=
  Pke.WeakPrfs.hintsHard_of_codes NaturalProperties.parts keys sums one_lt_γ σ_pos γ_lt

/-- If 1/2 < σ = g/h and β = a/b < 2σ, then some γ lies between max(β, 1) and 2σ. -/
theorem exponent_between {g h a b : ℕ} (h_pos : 0 < h) (b_pos : 0 < b) (half_lt_σ : h < 2 * g)
    (β_lt : a * h < 2 * g * b) : ∃ γ : ℝ, 1 < γ ∧ (a : ℝ) / b < γ ∧ γ < 2 * ((g : ℝ) / h) := by
  have twice : ((2 * g : ℕ) : ℝ) / h = 2 * ((g : ℝ) / h) := by push_cast; rw [mul_div_assoc]
  obtain ⟨γ, above, below⟩ := exists_between (max_lt (frac_lt h_pos b_pos β_lt) (one_lt h_pos half_lt_σ))
  exact ⟨γ, (max_lt_iff.1 above).2, (max_lt_iff.1 above).1, twice ▸ below⟩

/-! ## Part (b) of the general theorem -/

/-- The case of ⊕SAT. The absence of natural properties is used twice: for the keys of the reduction, and for the
scheme. -/
theorem encryption_from_parity {g h a b : ℕ} (h_pos : 0 < h) (b_pos : 0 < b) (half_lt_σ : h < 2 * g)
    (β_lt : a * h < 2 * g * b) (formulas : ¬ExistAgainstNC1) (hard : ThreeXors.ParitySatHard g h) : Encryption a b := by
  obtain ⟨γ, one_lt_γ, β_lt_γ, γ_lt⟩ := exponent_between h_pos b_pos half_lt_σ β_lt
  have σ_pos : (0 : ℝ) < (g : ℝ) / h := div_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 h_pos)
  have hints := hints_from_sums (short_keys formulas) (sums_are_hard h_pos hard) one_lt_γ σ_pos γ_lt
  exact SchemeSecurity.encryption_of_standard_hints b_pos one_lt_γ β_lt_γ formulas hints

theorem encryption_from_worst_case_hardness : Statements.EncryptionFromWorstCaseHardness := by
  intro formulas g h a b h_pos b_pos half_lt_σ β_lt hard
  rcases or_assoc.2 hard with witnesses | parity
  · -- Isolation loses a little in the exponent, and g'/h' is still above 1/2 and β/2.
    obtain ⟨g', h', h'_pos, half_lt_σ', smaller, β_lt'⟩ := SizeModel.Implications.between h_pos half_lt_σ β_lt
    exact encryption_from_parity h'_pos b_pos half_lt_σ' β_lt' formulas (parity_is_hard h'_pos smaller witnesses)
  · exact encryption_from_parity h_pos b_pos half_lt_σ β_lt formulas parity

end BlockCiphers.ShortWitnesses
