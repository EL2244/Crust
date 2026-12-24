import ConstantDepthEncryption.Limits.PolynomialTime
import ConstantDepthEncryption.ManyBits
import ConstantDepthEncryption.PrimePowers
import ConstantDepthEncryption.Sanity
import ConstantDepthEncryption.Sanity.SparseKeys
import ConstantDepthEncryption.SparseKeys.BlockCircuits
import ConstantDepthEncryption.SparseKeys.BlockSecurity
import ConstantDepthEncryption.SparseKeys.CandidateCircuits
import ConstantDepthEncryption.SparseKeys.CandidateSecurity
import ConstantDepthEncryption.SparseKeys.Elimination
import ConstantDepthEncryption.SparseKeys.Search

/-! # Every statement, with its proof and the file that has it -/

namespace ConstantDepthEncryption

open Statements

/-! ## Parts I and II: the tree scheme -/

example : EncryptionInConstantDepth := encryption_in_constant_depth -- TreeScheme
example : Attacks := attacks -- Limits/Attacks
example : SecurityNeedsLowerBound := security_needs_lower_bound -- Limits/TwoPrimes
example : PrimePowers := prime_powers -- PrimePowers
example : ManyBits := many_bits -- ManyBits

/-! ## Part III: sparse keys -/

example : BlockSchemeWorks := block_scheme_works -- SparseKeys/BlockCircuits
example : BlockSchemeSecure := block_scheme_secure -- SparseKeys/BlockSecurity
example : BlockSchemeBrokenBySearch := block_scheme_searched -- SparseKeys/Search
example : BlockSchemeBrokenInPolynomialTime := block_scheme_eliminated -- SparseKeys/Elimination
example : SparseKeyAssumption := sparse_key_assumption -- SparseKeys/Assumption
example : CandidateInAC0 := candidate_in_AC0 -- SparseKeys/CandidateCircuits
example : CandidateCorrect := candidate_correct -- SparseKeys/Correctness
example : CandidateSecure := candidate_secure -- SparseKeys/CandidateSecurity
example : CandidateBrokenInPolynomialTime := candidate_eliminated -- SparseKeys/Elimination

end ConstantDepthEncryption
