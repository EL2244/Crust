import NashFromLpn.HardGames
import NashFromLpn.Sanity.Algorithms
import NashFromLpn.Sanity.Assumptions
import NashFromLpn.Sanity.Equilibria
import NashFromLpn.Sanity.Examples
import NashFromLpn.Sanity.RoughEquilibria
import NashFromLpn.Sanity.Witnesses

/-!
# The conclusion is not true for free

Games would be hard for free if they had no equilibria, or none that fit into a solver's output, or if solvers could not read
them. None of this is so. Solvers do find rough equilibria, and they would find precise ones if P were NP. The assumptions are
tested in `Sanity/Assumptions`, and the definitions are tried on small games and lines in `Sanity/Examples`.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Filter SymmetricGame

theorem Game.ptime_marginals {α : Type} {e : α → Tree} {G : α → Game} {M : α → ℕ}
    {w : ∀ a, Fin (G a).m × Fin (G a).n → Fin (M a)} (hm : PTime e fun a => (G a).m) (hn : PTime e fun a => (G a).n)
    (hw : PTime e w) : PTime e fun a => (G a).marginals (proportions (w a)) := by
  polytime

/-- The probabilities are computed from the weights alone, so their length does not depend on the payoffs. -/
theorem short_equilibria_exist : ShortEquilibriaExist := by
  choose w answers using Game.exists_weights
  let sizes (p : Game × ℕ) := (p.1.m, p.1.n, p.2)
  have known : PTime (fun p => enc (sizes p)) sizes := PTree.self
  have hm : PTime _ fun p : Game × ℕ => p.1.m := known.fst
  have hn : PTime _ fun p : Game × ℕ => p.1.n := known.snd.fst
  have hk : PTime _ fun p : Game × ℕ => p.2 := known.snd.snd
  have profile := Game.ptime_marginals hm.weaken hn.weaken
    (PTime.var (ι := fun p : Game × ℕ => Weights (Fin p.1.m × Fin p.1.n) (p.1.m * p.1.n) p.2))
  obtain ⟨b, hb, le⟩ := profile.size.exists_forall_le (by polytime)
  have total : PTime (fun p : Game × ℕ => enc (p.1.m + p.1.n + p.2)) fun p => p.1.m + p.1.n + p.2 := PTree.self
  have short : PSize (fun p : Game × ℕ => enc (p.1.m + p.1.n + p.2)) sizes := by
    refine .pair ?_ (.pair ?_ ?_) <;> exact (total.pbound.of_le fun _ => by omega).size_enc_nat
  obtain ⟨c, polynomial⟩ := (hb.pull_of_size id short).exists_le_pow fun p => by have := p.1.nonempty; omega
  exact ⟨c, fun G k => ⟨_, G.isEquilibrium_marginals (answers G k),
    (codeLength_eq _).trans_le ((le ⟨(G, k), w G k⟩).trans (polynomial (G, k)))⟩⟩

/-- If P = NP, then approximate equilibria are found in polynomial time, by searching for the weights. -/
theorem exists_equilibrium_finder (collapse : P = NP) :
    ∃ find : ∀ p : Game × ℕ, p.1.Profile, PolyTime find ∧ ∀ (G : Game) (k : ℕ), G.IsEquilibrium (1 / (k + 1)) (find (G, k)) := by
  obtain ⟨w, hw, answers⟩ := exists_witness_finder collapse (e := enc) (by polytime) (by polytime)
    (by polytime [stdSimplex, Game.btime_A, Game.btime_B]) fun p : Game × ℕ => p.1.exists_weights p.2
  exact ⟨_, (Game.ptime_marginals (G := Prod.fst) (by polytime) (by polytime) hw).polyTime,
    fun G k => G.isEquilibrium_marginals (answers (G, k))⟩

theorem rough_equilibria_are_easy : RoughEquilibriaAreEasy := fun _ sampler =>
  let ⟨find, efficient, equilibrium⟩ := Game.exists_rough_finder
  always_solved_of_algorithm sampler efficient.ptime equilibrium

theorem hard_games_separate_p_from_np : HardGamesSeparatePFromNP := by
  rintro ⟨h, games, sampler, hard⟩ collapse
  obtain ⟨find, efficient, equilibrium⟩ := exists_equilibrium_finder collapse
  refine not_hard_of_algorithm sampler (find := fun p => find (p.2, p.1 ^ h))
    (efficient.ptime.pull _ (PTime.self.snd.pair (PTime.self.fst.powConst h))) (fun {n} _ G => ?_) hard
  exact (equilibrium G (n ^ h)).mono (one_div_le_one_div_of_le (by positivity) (by simp))

/-! ## Lines -/

/-- Every instance of End-of-Line has a solution, so a reduction to it cannot hold for want of solutions. -/
theorem Line.exists_isEnd (I : Line) : ∃ x, I.IsEnd x := by
  obtain ⟨game, solution, -, -, sound⟩ := equilibria_reveal_ends
  obtain ⟨_, short⟩ := short_equilibria_exist
  obtain ⟨σ, equilibrium, -⟩ := short (game I).1 (game I).2
  exact ⟨solution I σ, sound I σ equilibrium⟩

variable {L : Level} [L.IsStandard]

theorem HardGamesExist.polynomially : HardGamesExist L → HardGamesExist Polynomially
  | ⟨h, games, sampler, hard⟩ => ⟨h, games, sampler, Level.polynomially hard fun _ _ _ _ _ => HardToSolve.mono⟩

/-- Hard lines are not free either, at either level. -/
theorem hard_lines_separate_p_from_np (hard : HardLinesExist L) : P ≠ NP :=
  hard_games_separate_p_from_np hard.hardGames.polynomially

end NashFromLpn
