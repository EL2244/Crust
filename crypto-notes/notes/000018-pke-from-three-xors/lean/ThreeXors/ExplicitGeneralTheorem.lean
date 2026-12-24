import Mathlib
import ThreeXors.Statements.GeneralTheorem
import ThreeXors.GeneralTheorem.ExplicitTree.PadsGivePublicKeys

/-! # The general construction and the conditions for pads, for the paper's own tree

This file proves Theorem 29.11 and the results on pads of Sections 18.6 and 29.5, in terms of the working definitions.
They come in two halves. A lookup matrix gives (Pads), and (Pads), (Shallow) and (Hint) give public keys. Other
assumptions, such as standard LPN, enter between the halves. `Paper/General` restates these results in the definitions
of the shared library, and puts the two halves together.

The main theorem does not use this file. Its proof has a tree with other sizes, and so the choice of constants is
repeated in `GeneralTheorem/ExplicitTree` for the tree of Construction 18.13. The reductions themselves are shared. In
that folder, `TreeAndStatements` is the place to start. -/
open scoped Classical

namespace ThreeXors
open Pke.GeneralProof

/-! ## Sufficient conditions for pads

Below, `fitSt` says that the tree fits on its coordinates (Theorem 18.14), and `padsIff` translates the working
definition of pads. -/

/-- Proposition 18.25. Pseudorandom arrays of two-part forms give pads. -/
theorem forms_give_pads : Generic.FormsGivePads := formsGivePads_by_translation padsIff (formsSt fitSt)

/-- Proposition 18.26. So do pseudorandom matrices whose entries satisfy the identity (18.5). -/
theorem identity_gives_pads : Generic.IdentityGivesPads := rows padsIff (rowsSt fitSt (formsSt fitSt))

/-- Theorem 18.27. So does a pseudorandom lookup matrix, given a two-part decomposition. -/
theorem two_parts_give_pads : Generic.TwoPartsGivePads :=
  twoPartsGivePads_of_identity padsIff (rowsSt fitSt (formsSt fitSt))

/-- From Lemma 29.4(c): every setting leaves room for the tree. -/
theorem settings_have_room : Generic.SettingsHaveRoom := settingsHaveRoom_of_fits fitSt

/-! ## The two halves -/

/-- **Lemma 29.13.** In suitable settings, a pseudorandom lookup matrix gives pads. -/
theorem matrix_gives_pads : Generic.MatrixGivesPads := cycle_of_constants_closes fitSt padsIff (formsSt fitSt)

/-- **Theorem 29.11 and Proposition 29.12.** Pads, a shallow weak pseudorandom function and a hard hint problem give
encryption and obfuscation. -/
theorem pads_give_public_keys : Generic.PadsGivePublicKeys := by
  -- The hypothesis makes the data hard (`lawsSt`), and these give an encoding (`tabsSt`) and a generator (`gensSt`).
  have one_scale := scaleSt fitSt tabsSt gensSt lawsSt
  -- Two scales give encryption and obfuscation.
  obtain ⟨c₀, a, schemes⟩ := engSt (pairSt one_scale)
  -- Read this at each length, for a fixed setting, and for growing settings.
  exact ⟨_, c₀, schemes.1, construction families_run_on_machines padsIff shallowIn schemes,
    forFixedSetting_of_schemes fixed_setting_gives_conclusions padsIff shallowIn schemes,
    encryption_for_growing_settings alongSt padsIff shallowIn c₀ a schemes⟩

end ThreeXors
