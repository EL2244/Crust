import Vrf.Vole.Sound.Main
import Vrf.Vole.Sound.Witness.Broken
import Vrf.Vole.Sound.Witness.Real
/-! # The page's figures and the instances, with no premise left -/
noncomputable section
namespace Vrf.Vole
open Common Nizk

theorem theorem1 : WholeAt := wholeAt wholeExtracts
theorem theorem1_lean : LeanLongAt := leanLongAt leanExtracts
theorem theorem2 : LeanAt := leanAt leanSound
theorem Real.sound : (Real.lean 136).SoundAt := (Real.lean_sound leanSound).1
/-- One program of 71 calls loses against the small instance and wins against each broken variant. -/
theorem Toy.contrast : (∀ s pick tag, (Toy.system 4 Toy.Long Toy.Long).sound (rom .closed Pt.law) (own (Toy.cheat s pick tag)) ≤ 1 / 2 ^ 20) ∧
    1 - 1 / 2 ^ 20 ≤ (Toy.system 0 Toy.Long Toy.Long).sound (rom .closed Pt.law) (own (Toy.cheat Toy.one (fun _ => Toy.one) 0)) ∧
    1 - 1 / 2 ^ 20 ≤ (Toy.system 4 Unit Toy.Long).sound (rom .closed Pt.law) (own (Toy.cheat (Toy.unseen 0) Toy.unseen 0)) ∧
    1 - 1 / 2 ^ 20 ≤ (Toy.system 4 Toy.Long Unit).sound (rom .closed Pt.law) (own (Toy.cheat Toy.one (fun _ => Toy.one) Toy.cancelling)) :=
  ⟨fun s pick tag => Toy.sound leanExtracts _ _ (Toy.cheat_calls s pick tag), Toy.noLines, Toy.shortSalt, Toy.noCommitments⟩
end Vrf.Vole
