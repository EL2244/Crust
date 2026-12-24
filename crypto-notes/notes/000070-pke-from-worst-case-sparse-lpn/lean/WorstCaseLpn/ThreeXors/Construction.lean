import ThreeXors.AnyPredicate.NoisyParities.EncryptionAndObfuscation
import ThreeXors.GeneralTheorem
import ThreeXors.Paper.Translation.Conclusions

/-! # From hard matrices and the hint problem to public keys (Proposition 10.2)

The paper adapts Proposition 8.1 of note 000029 on random matrices, by which a noisy local generator gives (Pads) and (Shallow). We
take its proof from the project of Three XORs, because the copy there leads to all of that paper's conclusions. Its final theorem
has a uniform string as the public index, but its steps allow any rational distribution (see `Rational`), so we join them once
more. -/

namespace WorstCaseLpn
open Pke NoisyParity
open Pke.Schemes (ThreeObjectsGive)
open ThreeXors.Paper (circuits polynomial_conclusions subexponential_conclusions)

/-- If (Pads), (Shallow) and (Hint) make some family of schemes `Secure`, then so do a noisy local generator and (Hint).
`Core Secure` states the second claim at each scale and level of security. -/
theorem noisy_generator_suffices {Family : Type} {Secure : Family → ℕ → ℕ → Prop} (general : ThreeObjectsGive Secure) :
    Core Secure :=
  -- Composing the generator with itself gives a long table with rare errors, and the other steps make pads and a cipher of it.
  have long_table := chainSt walkSt levelSt stepSt
  have halving := gameSt Halving.startSt Halving.halveSt Halving.roundsSt
  core Pads.one_lookup halving Pads.fewer_factors long_table baseSt roundSt (padSt errSt) decSt general

/-- The general construction, for obfuscators that are computed by circuits. -/
theorem three_objects_give_circuits : ThreeObjectsGive CircuitObfuscation.Enc := by
  obtain ⟨E, pos, general⟩ := WeakPrfs.Lin.engineIo
  refine ⟨E, pos, fun x => (general x).imp fun _ general j large g lower upper => ?_⟩
  obtain ⟨C, Y, family, f, start, hC, hY, secure⟩ := general j large g lower upper
  exact ⟨C, Y, family, f, start, hC, hY, fun m late level _ objects => secure m late level objects⟩

open _root_.Schemes in
/-- `FromSrc A X` says that a noisy local generator and a hard hint problem give `A` if both resist polynomial size, and `X` if
both resist subexponential size. -/
theorem noisy_generator_gives_public_keys : FromSrc circuits.PolynomialConclusions circuits.SubexponentialConclusions := by
  have encryption := fromSrc (noisy_generator_suffices GeneralTheorem.three_objects_give_encryption)
    (fun F => (ccaEnd F).1) fun F => (ccaEnd F).2
  have by_circuits := fromSrc (noisy_generator_suffices three_objects_give_circuits)
    (fun _ => CircuitObfuscation.of_pol) fun _ _ _ => CircuitObfuscation.of_sub
  have by_machines := fromSrc (A := True) (noisy_generator_suffices GeneralTheorem.three_objects_give_obfuscation)
    (fun _ _ => trivial) pubEnd
  -- The machines come with more security than the conclusions ask for. We forget the surplus.
  refine (encryption.and (by_circuits.and by_machines)).imp
    (fun ⟨E, short, _⟩ => polynomial_conclusions ⟨enc_of (fun _ _ h => ⟨Nat.pow_pos h, le_rfl⟩) E, short⟩) ?_
  rintro ⟨E, perfect, ⟨U, _, N, obf, eval, good⟩, O, _, N', obf', eval', secure⟩
  exact subexponential_conclusions ⟨enc_of (fun _ t _ => ⟨t.two_pow_pos, four t⟩) E, perfect,
    ⟨U, N, obf, eval, fun t large => Adversaries.prob_not (good t large).2 fun _ h => hides_mono h t.two_pow_pos (four t)⟩,
    O, N', obf', eval', fun t large => ⟨(secure t large).2.1, hides_mono (secure t large).2.2 t.two_pow_pos (four t)⟩⟩

end WorstCaseLpn
