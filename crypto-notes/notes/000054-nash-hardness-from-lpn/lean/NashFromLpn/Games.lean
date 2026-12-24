import NashFromLpn.Games.RunningTime
import NashFromLpn.Statements

/-!
# Equilibria reveal the ends of lines

Chen, Deng and Teng showed that finding an approximate equilibrium of a two-player game, with an inverse-polynomial error, is
hard for PPAD. The paper cites their theorem. We prove it in three steps, each in the file of that name:

    line  ─Tube→  rule on a grid  ─Sampling→  network  ─Payoffs→  game

A solution travels the other way:

    loose end  ←  stable cluster  ←  stable state  ←  approximate equilibrium

The last two steps are standard. The grid has many dimensions and a constant width. Chen, Deng and Teng reach such a grid by
folding up a flat one, whereas we lay the line into it directly.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

variable {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)]

/-- Finding a stable state of a network reduces to finding an approximate equilibrium. -/
theorem Network.exists_game (net : ∀ a, Network (V a)) (hnet : PTime e net) :
    ∃ (G : α → Game × ℕ) (state : ∀ p : Σ a, (G a).1.Profile, V p.1 → ℚ), PTime e G ∧
      (BTime (ext (ext e fun a => (G a).1.Profile) fun p => V p.1) fun q => state q.1 q.2) ∧
      ∀ a σ, (G a).1.IsEquilibrium (1 / ((G a).2 + 1)) σ → (net a).IsStable (state ⟨a, σ⟩) := by
  obtain ⟨φ, number, strategy⟩ := (hnet.listed.prod (.const Bool)).exists_equivFin
  have game := (ptime_game hnet strategy).pair ((ptime_scale hnet).powConst 5)
  have state := btime_state (hnet.weaken (ι := fun a => ((net a).game (φ a)).Profile)) (y := fun p s => p.2.y (φ p.1 s))
    (Game.Profile.btime_y (fun a => (net a).game (φ a)) (fun a s => φ a s) number)
  exact ⟨fun a => ((net a).game (φ a), (net a).scale ^ 5), fun p => (net p.1).state fun s => p.2.y (φ p.1 s), game, state,
    fun a σ => stable_of_equilibrium (net := net a) (φ := φ a) (σ := σ)⟩

open Sampling in
/-- So does finding a stable cluster of a rule that is computed in polynomial time. We write down a circuit for the rule, then the
network of the circuit, and then the game of the network. -/
theorem Grid.exists_game (rule : ∀ a, Rule (V a)) (axes : Listed e V)
    (hrule : PTime (ext e fun a => V a → ℕ) fun p => rule p.1 p.2) :
    ∃ (G : α → Game × ℕ) (K : α → ℕ) (cluster : ∀ p : Σ a, (G a).1.Profile, Fin (K p.1) → V p.1 → ℕ), PTime e G ∧
      PTime (ext e fun a => (G a).1.Profile) cluster ∧
      ∀ a σ, (G a).1.IsEquilibrium (1 / ((G a).2 + 1)) σ → IsStable (rule a) (Set.range (cluster ⟨a, σ⟩)) := by
  obtain ⟨K, hK, many⟩ : ∃ K : α → ℕ, PTime e K ∧ ∀ a, 2 * Fintype.card (V a) < K a :=
    ⟨fun a => 2 * Fintype.card (V a) + 1, by ptime, fun _ => Nat.lt_succ_self _⟩
  obtain ⟨C, hC, computes⟩ := exists_circuit axes hrule
  have hnet := ptime_network (C := fun a => (C a).2) axes hK hC.sigmaFst hC.sigmaSnd
  obtain ⟨G, state, hG, hstate, stable⟩ := Network.exists_game (fun a => network (C a).2 (K a)) hnet
  have samples := ptime_sample (x := state) hstate (by ptime) (by ptime)
  exact ⟨G, K, fun p k => sample (state p) k, hG, samples,
    fun a σ equilibrium => samples_stable (stable a σ equilibrium) (many a) (computes a)⟩

open Tube in
/-- **The reduction of Chen, Deng and Teng.** An equilibrium gives a stable cluster for the tubes, and that shows a loose end. -/
theorem equilibria_reveal_ends : EquilibriaRevealEnds := by
  obtain ⟨G, K, cluster, hG, hcluster, stable⟩ := Grid.exists_game rule listed_axes ptime_rule
  have search := ptime_firstEnd Sigma.fst (fun p => K p.1) cluster hcluster ptree_ext
  exact ⟨G, fun I σ => firstEnd I (cluster ⟨I, σ⟩), hG.polyTime, efficient_iff.2 search,
    fun I σ equilibrium => isEnd_firstEnd (cluster_shows_end (stable I σ equilibrium))⟩

end NashFromLpn
