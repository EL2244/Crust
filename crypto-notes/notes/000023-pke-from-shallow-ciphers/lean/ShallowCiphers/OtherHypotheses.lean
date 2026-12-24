import ShallowCiphers.CircularSecurity.HintingGenerators
import ShallowCiphers.CircularSecurity.ParitySat
import ShallowCiphers.Main
import ShallowCiphers.Statements.OtherHypotheses

/-! # The theorem on the scheme in full generality

Low rank and the scheme are used as in `Main`. Each form of circular security is a generalized hint problem, and each hard
problem leads to a hard sum. -/

namespace ShallowCiphers
open Complexity Cryptography Filter

theorem encryption_from_circular_security : Statements.EncryptionFromCircularSecurity := by
  intro noNaturalProofs γ one_lt circular β β_lt
  have lowRank : LowRankCanLookRandom := hidden_low_rank (formulas_iff_no_natural_properties.2 noNaturalProofs)
  obtain ⟨γ', above, gap⟩ := exists_between (max_lt one_lt β_lt)
  obtain ⟨one_lt', β_lt'⟩ := max_lt_iff.1 above
  rcases circular with hints | generator | scheme
  · exact encryption_of_generalized_hints lowRank (hints.generalized (by linarith)) one_lt β_lt
  · exact encryption_of_generalized_hints lowRank (generator.generalized one_lt' gap) one_lt' β_lt'
  · exact encryption_of_generalized_hints lowRank (scheme.generalized one_lt' gap) one_lt' β_lt'

theorem encryption_from_worst_case_hardness : Statements.EncryptionFromWorstCaseHardness := by
  intro noNaturalProofs σ half_lt hard β β_lt
  have formulas : PseudorandomFormulasExist := formulas_iff_no_natural_properties.2 noNaturalProofs
  refine encryption_of_requirements formulas ?_ (by linarith) β_lt
  rcases hard with threeSat | parity | witnesses
  · exact circular_security_from_hardness formulas σ half_lt (short_witnesses_of_three_sat threeSat)
  · exact hints_from_sums formulas σ half_lt parity.sums
  · exact circular_security_from_program_witnesses formulas half_lt witnesses

/-- At any positive exponent the function excludes natural proofs, by the argument of Razborov and Rudich. -/
theorem encryption_from_functions_in_nc1 : Statements.EncryptionFromFunctionsInNC1 := by
  intro F c s pos secure
  have weakly : ∀ᶠ n in atTop, HasDepth (F n) (c * n.log2) ∧
      ∃ keys : Law (Str n), Pseudorandom (keys.map fun k x => F n (k, x)) (expSize s n) (1 / 3) := by
    filter_upwards [secure, show ∀ᶠ n in atTop, 3 ≤ expSize s n by growth] with n ⟨shallow, random⟩ large
    exact ⟨shallow, unif _, random.mono le_rfl (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast large))⟩
  have formulas : PseudorandomFormulasExist := formulas_of_pseudorandom_function pos weakly
  exact ⟨fun half_lt => any_pseudorandom_function F c s half_lt weakly, scheme_from_universal_hints formulas,
    fun σ half_lt parity =>
      encryption_from_worst_case_hardness (no_natural_properties formulas) σ half_lt (.inr (.inl parity))⟩

end ShallowCiphers
