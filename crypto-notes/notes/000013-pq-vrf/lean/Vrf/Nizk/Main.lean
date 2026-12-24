import Vrf.Nizk.Statement.Laws
import Vrf.Nizk.Proof.Comap
import Vrf.Nizk.Proof.Inline
import Vrf.Nizk.Proof.Lift
import Vrf.Nizk.Proof.SumHides
import Vrf.Nizk.Proof.Parts
import Vrf.Nizk.Witness.Pins
import Vrf.Nizk.Witness.Built
import Vrf.Nizk.Witness.Digested
/-! # Proof systems on random oracles: top theorems -/
namespace Vrf.Nizk
open Common Vrf.Nizk.System
theorem rom_laws : Laws.Rom := fun _ _ _ _ _ ν p => ⟨fun E => rom_law E ν p, fun μ =>
  (rom_random ν μ p).trans (congrArg (fun l => (Env.random l).law p) (funext fun c => by cases c <;> rfl))⟩
theorem games : Laws.Games := fun _ _ _ _ _ _ _ _ _ Γ E =>
  ⟨fun h _ => ⟨fun w => ideal_plain_checks w h, fun _ c => (ideal_bare h c).env_law E⟩,
  fun _ X => ⟨Γ.watch_fst X, (Γ.ideal_inline · X)⟩,
  ⟨fun h B => ⟨sound_le_ext E h B, sound_eq E h B⟩, fun _ => Γ.simSound_le E,
    fun B => ⟨Γ.slack_le_zk E B, Γ.zk_le E B, (Γ.hit_zero E · B)⟩⟩,
  ⟨fun _ => Γ.le_noted E, Γ.le_strict E, fun _ => Γ.real_extract E⟩,
  fun _ _ _ _ _ _ _ _ _ _ l => ⟨fun _ => .plain, fun _ f o => ⟨Γ.forget_fits f, Γ.guessed_fits f, Γ.forget_others o, l.real_calls f,
    Γ.real_others o⟩, fun _ f o => ⟨f.blind, f.noted, f.strict Γ, l.inline_fits f, fun w => ⟨l.ideal_calls w f, Γ.ideal_others w o,
    l.guesses_le w f E⟩⟩⟩,
  fun _ _ o _ _ _ _ _ _ _ _ _ a b => ⟨Γ.real_forwards o (a · |>.1) (b · |>.1),
    Γ.forget_forwards o (fun g => (a g).1.trans (a g).2.symm) fun z => (b z).1.trans (b z).2.symm,
    Γ.ideal_forwards o (a · |>.2) (b · |>.2), fun l => ⟨fun B L c => ⟨l.real_own o c L, forget_own o B L⟩,
    fun _ u c c' => l.ideal_own o c c' u⟩⟩⟩
theorem moves : Laws.Moves := fun _ _ _ _ _ _ _ _ _ =>
  ⟨fun _ _ _ _ φ key cut h => ⟨fun _ _ _ _ => .comap φ key cut, fun _ => .comap φ key cut, fun _ => .comap φ key cut h,
    fun _ => .comap φ key cut, fun _ => .comap φ key cut, fun _ => .comap φ key cut⟩,
  fun _ _ ι _ h => ⟨fun _ _ _ _ => .along ι, fun _ => .along ι h, fun _ => .along ι h, fun _ => .along ι h, fun _ => .along ι h,
    fun _ => .along ι h⟩⟩
theorem sums : Laws.Sums := fun _ _ _ _ _ _ _ _ _ Γ _ _ _ _ _ h =>
  have := fun i => (h i).1; have := fun i => (h i).2.1
  ⟨.pi Γ fun i => (h i).2.2, fun _ => ⟨.pi Γ, .pi Γ⟩, fun _ => .pi Γ fun i => (h i).2.2.start,
    fun _ => ⟨.pi Γ, fun e _ _ _ E _ _ _ _ => Extracts.pi Γ e E⟩⟩
theorem adds : Laws.Adds := adds_holds
theorem linear : Witness.Linear := Witness.linear_holds
theorem figures : Witness.Figures := Witness.figures
theorem malleable : Witness.Malleable := Witness.malleable
theorem tag : Witness.Tag := Witness.tag_holds
theorem broken : Witness.Broken := Witness.broken
theorem pins : Witness.Pins := Witness.pins
theorem lists : Witness.Lists := Witness.lists
theorem hops : Witness.Hops := Witness.hops
theorem built : Witness.Built := Witness.built
theorem digested : Witness.Digested := Witness.digested
theorem search : Witness.Search := Witness.search
theorem unlawful : Witness.Unlawful := Witness.unlawful
theorem inhabits : Witness.Inhabits := Witness.inhabits
end Vrf.Nizk
