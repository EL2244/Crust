import ShannonKEM.Bridge.Security
import ShannonKEM.Bridge.SquareRootBound
import ShannonKEM.ClassicalSecurity.Margins
import ShannonKEM.Correctness.Interpolation
import ShannonKEM.Correctness.Levels
/-!
# The classical theorems

Each is a general lemma applied to the three parameter sets. A `decide +kernel` is a list of
inequalities between rational numbers, which the kernel evaluates.
-/
namespace ShannonKEM.KEM
open Bridge Correctness Margins MainTheorems
set_option exponentiation.threshold 5000
set_option synthInstance.maxSize 2000

theorem sizes : Sizes := by
  simp only [Sizes, Params.HasSizes, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  decide

theorem specified_decoder : SpecifiedDecoder := by
  have each {P : Params} (fields : P.code.Fit) (fits : CodeFits P ∧ 512 ≤ P.digestGates) :
      P.DecoderIsAdmissible ∧ P.HasImplementation :=
    have admissible := decoderIsAdmissible fields fits.1
    ⟨admissible, hasImplementation admissible fits.2⟩
  simp only [SpecifiedDecoder, List.forall_mem_cons]
  exact ⟨each Slots.Level1.code_fits (by decide), each Slots.Level3.code_fits (by decide),
    each Slots.Level5.code_fits (by decide), nofun⟩

theorem decryption_rarely_fails : DecryptionRarelyFails :=
  ⟨everyKeyRarelyFails fits1 rates1 (sampler_onto (by decide +kernel)) (by norm_num),
    rarelyFails fits1 rates1 (by norm_num),
    everyKeyRarelyFails fits3 rates3 (sampler_onto (by decide +kernel)) (by norm_num),
    rarelyFails fits3 rates3 (by norm_num),
    everyKeyRarelyFails fits5 rates5 (sampler_onto (by decide +kernel)) (by norm_num),
    rarelyFails fits5 rates5 (by norm_num)⟩

/-- The solver's constants give the losses for a public key and for a ciphertext. -/
theorem square_root_bounds : SquareRootBounds := by
  have root {solver : Search.Certificate} {P n r Φ G most} (numbers : solver.Fit P n r Φ G most) :
      Search.RootBound P n r Φ G most := ClassicalSecurity.square_root_bound numbers
  exact ⟨squareRootBound (P := shannonKEM1) (root Slots.Level1.solver_constants.1)
      (root Slots.Level1.solver_constants.2) (by decide +kernel),
    squareRootBound (P := shannonKEM3) (root Slots.Level3.solver_constants.1)
      (root Slots.Level3.solver_constants.2) (by decide +kernel),
    squareRootBound (P := shannonKEM5) (root Slots.Level5.solver_constants.1)
      (root Slots.Level5.solver_constants.2) (by decide +kernel)⟩

theorem cast_two_pow (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by rw [Nat.cast_pow, Nat.cast_ofNat]

/-- The shares of the advantage that are allowed for decoding the key, for decoding a ciphertext and
for guessing a message, and the square root of the number of ciphertexts. -/
def sharesForOne : Scheme.Weights := ⟨51 / 100, 48 / 100, 1 / 100, 1, by decide +kernel⟩

@[inherit_doc sharesForOne]
def sharesForMany : Scheme.Weights := ⟨1 / 100, 89 / 100, 10 / 100, 1024, by decide +kernel⟩

theorem classical_attackers : ClassicalAttackers :=
  ⟨matchesKeySearch (Y := level1) (P := shannonKEM1) level1_theorems fits1 rates1 _ sharesForOne
      (cast_two_pow 167).le (by decide +kernel),
    matchesKeySearch (Y := level3) (P := shannonKEM3) level3_theorems fits3 rates3 _ sharesForOne
      (cast_two_pow 232).le (by decide +kernel),
    matchesKeySearch (Y := level5) (P := shannonKEM5) level5_theorems fits5 rates5 _ sharesForOne
      (cast_two_pow 298).le (by decide +kernel)⟩

theorem classical_attackers_on_many_ciphertexts : ClassicalAttackersOnManyCiphertexts :=
  ⟨matchesKeySearch (Y := level1) (P := shannonKEM1) level1_theorems fits1 rates1 (548 * 2 ^ 176)
      sharesForMany (le_two_rpow 1851 (by norm_num) (by decide +kernel)) (by decide +kernel),
    matchesKeySearch (Y := level3) (P := shannonKEM3) level3_theorems fits3 rates3 (548 * 2 ^ 241)
      sharesForMany (le_two_rpow 2501 (by norm_num) (by decide +kernel)) (by decide +kernel),
    matchesKeySearch (Y := level5) (P := shannonKEM5) level5_theorems fits5 rates5 (588 * 2 ^ 307)
      sharesForMany (le_two_rpow 3162 (by norm_num) (by decide +kernel)) (by decide +kernel)⟩

theorem classical_margins : ClassicalMargins :=
  ⟨hasMargin _ (cast_two_pow 167).ge (by decide +kernel),
    hasMargin (549 * 2 ^ 176) (two_rpow_le 1851 (by norm_num) (by decide +kernel)) (by decide +kernel),
    hasMargin _ (cast_two_pow 232).ge (by decide +kernel),
    hasMargin (549 * 2 ^ 241) (two_rpow_le 2501 (by norm_num) (by decide +kernel)) (by decide +kernel),
    hasMargin _ (cast_two_pow 298).ge (by decide +kernel),
    hasMargin (589 * 2 ^ 307) (two_rpow_le 3162 (by norm_num) (by decide +kernel)) (by decide +kernel)⟩

end ShannonKEM.KEM
