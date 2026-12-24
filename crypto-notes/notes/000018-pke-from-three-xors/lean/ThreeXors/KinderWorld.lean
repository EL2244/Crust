import ThreeXors.KinderWorld.Sizes
import BeyondAlekhnovich.Scheme.Secure
import BeyondAlekhnovich.Scheme.Efficient
import Shared.Cryptography.Strings

/-! # A kinder world

How can two secret-key objects combine into a public key? This is the paper's Section 2, which answers the question with better
pads than Goldreich's function provides. It is independent of the proof of the main theorem, and short enough to read in one sitting.
The files of the folder `KinderWorld` follow the section:

- `Moves`: the three identities, among them the one by which a random product hides an AND gate;
- `Circle`: the unknown terms go round the circuit once, and none is left;
- `Independence`: T looks uniform, by a hybrid argument that goes upward from the pads that are not selected;
- `Reduction` and `Garbling`: so an attacker on (T, T(s) + E) solves the hint problem;
- `Sizes`: pads of two sizes keep the rank of the noise low.

`Circuits` and `Hybrids` hold general facts. Three files are not imported here. `Consistent` shows that the assumptions can be met,
with the help of `FromLpn` and `LabelsFromEncryption`. `FromGoldreich` gets the labels from Goldreich's function, by way of
`FromWorstCase`. `Sanity` shows that broken pads and labels fail the assumptions. -/

namespace ThreeXors.KinderWorld
open Filter Complexity Cryptography BeyondAlekhnovich Shared

theorem independent_noise : IndependentNoise := choose_sizes

/-- The analysis of the scheme is that of note 000053 on LPN. -/
theorem scheme_works : SchemeWorks := by
  intro d m D good
  refine ⟨scheme_efficient (by ptime) (by ptime) good.samplable, good.low_rank.mono fun n => always_correct _ _ _, ?_⟩
  have cost : PolyBounded fun n => encryptionCost (n ^ d) (n ^ m) + 1 := by
    simp only [encryptionCost, len_prod, len_fun, len_matrix, len_F2, Fintype.card_fin]
    fun_prop
  refine good.hides.of_reduces (.linear (fun _ _ _ _ _ => Indist.mono) (fun _ _ _ _ _ h hS hε μ => (h μ).mono hS hε)
    (.const 1) cost (.const 2) (.of_forall fun n S ε _ hides μ => ?_))
  rw [one_mul] at hides
  exact_mod_cast view_pseudorandom hides μ

theorem pads_and_labels_give_encryption : PadsAndLabelsGiveEncryption := by
  intro pads labels
  obtain ⟨d, m, D, good⟩ := independent_noise pads labels
  obtain ⟨fast, correct, uniform⟩ := scheme_works d m D good
  refine EncryptionExists.of_scheme fast (uniform.of_reduces
    (.linear (fun _ _ _ _ _ h hS hε μ => (h μ).mono hS hε) (by monotonic) (.const 1) (.const 0) (.const 2) ?_))
  filter_upwards [correct] with n correct S ε pos uniform
  rw [one_mul, add_zero] at uniform
  rw [Nat.cast_two, two_mul]
  exact ⟨correct.mono (by positivity), fun μ μ' => Indist.trans (uniform μ) (Indist.symm (uniform μ'))⟩

end ThreeXors.KinderWorld
