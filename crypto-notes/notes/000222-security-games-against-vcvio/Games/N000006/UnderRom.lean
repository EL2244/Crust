import Games.Layer.Rolled
import Games.N000006.Direct
/-! Note 000006: the games with static corruptions and with direct signing contain existential forgery under the random oracle. -/
open Sylvanite Faest Faest.Ctx
namespace Games.N000006

theorem probROM_of_probWith {C : Ctx} (p : Prog C.O Bool) {c : Comp Query (fun _ => C.Ans) Bool} (h : Rolls c)
    (e : ∀ H, (probWith H p : ℝ) = (c.eval H true).toReal) : (probROM p : ℝ) = wins C c := by
  rw [probROM_eq, rom_of_eval (.dice p) h fun H => (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    ((probWith_eq H p).symm.trans (e H))]

/-- A standard forger wins `Unmodified.game` through the owner as often as the standard game, for randomised signing. -/
theorem unmodified_rom (G : Group) (corrupt : List G.Party) (A : DiceForger G.C) :
    (probROM (Unmodified.game corrupt false (Unmodified.viaOwner (back G.C A))) : ℝ) = wins G.C ((scheme G.C false).euf fun pk => dice (A pk)) :=
  probROM_of_probWith _ (Scheme.Rolls.forge ⟨(Rolls.dice _).bind fun _ => .pure _, fun _ _ _ => .dice _,
    fun _ _ s => by cases s; exacts [.pure _, .dice _]⟩ _ fun _ => .dice _) (unmodified_eq G corrupt A).1

/-- The same for `Static.game`. -/
theorem static_rom (det) (G : Group) (E : Static.Setup G) (F : Static.Prf G) (A : DiceForger G.C) :
    (probROM (Static.game E F false (toStatic det G A)) : ℝ) = wins G.C ((scheme' G.C det).euf fun pk => dice (A pk)) :=
  probROM_of_probWith _ (Scheme.Rolls.forge ⟨(Rolls.dice _).bind fun _ => .pure _, fun _ _ _ => .dice _,
    fun _ _ s => by cases s; exacts [.pure _, .dice _]⟩ _ fun _ => .dice _) fun H => static_eq det G E F H A

end Games.N000006
