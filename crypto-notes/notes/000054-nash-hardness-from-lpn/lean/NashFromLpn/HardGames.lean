import NashFromLpn.Classes
import NashFromLpn.Games
import NashFromLpn.Search.Reductions

/-!
# Hard lines give hard games (the end of Section 10.2)

Draw a hard line and turn it into a game. The reduction also says how precise an equilibrium has to be, and it says so in unary.
So one inverse polynomial is precise enough for all the games that are drawn.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Filter

theorem Game.IsEquilibrium.mono {ε ε' : ℚ} {G : Game} {σ : G.Profile} (h : G.IsEquilibrium ε σ) (le : ε ≤ ε') :
    G.IsEquilibrium ε' σ :=
  ⟨h.mixed, fun x hx => (h.row x hx).trans (by gcongr), fun y hy => (h.column y hy).trans (by gcongr)⟩

theorem HardLinesExist.hardGames {L : Level} [L.IsStandard] : HardLinesExist L → HardGamesExist L := by
  rintro ⟨lines, sampler, hard⟩
  obtain ⟨game, solution, hgame, hsolution, sound⟩ := MeteredLine.inPPAD.2.trans equilibria_reveal_ends
  obtain ⟨b, hb, precise⟩ := exists_bound_on_samples sampler hgame.ptime.snd.succ
  obtain ⟨h, polynomial⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound hb.pbound)
  refine ⟨h, fun n => (lines n).map fun I => (game I).1,
    samplable_iff.2 ((samplable_iff.1 sampler).map (hgame.ptime.fst.pull _ PTime.var)),
    hard_along_reduction (Solves := MeteredLine.IsSolution) hgame.ptime.fst.polyTime hsolution sampler ?_ ?_⟩
  · filter_upwards [polynomial] with n polynomial I possible σ equilibrium
    exact sound I σ <| equilibrium.mono <|
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (precise n I possible).trans polynomial)
  · exact Level.imp hard (fun _ _ _ _ _ h hS hε => ⟨h.1.trans hε, h.2.mono hS hε⟩) (.of_forall fun _ _ _ h => h.2)

end NashFromLpn
