import QuantumLubyRackoff.Definitions
import Shared.Quantum.Queries.PolynomialMethod

/-! # Replacing round functions, and adding rounds (Section 13) -/

noncomputable section
namespace QuantumLubyRackoff
open Equiv Function Shared.Quantum
variable {G : Type} [AddCommGroup G] {r : ℕ}

/-- As a function of one round function, the network is that round between two fixed permutations. -/
theorem feistel_update (f : Fin r → G → G) (i : Fin r) :
    ∃ before after : Perm (G × G), ∀ g, feistel (update f i g) = after * leftRound g * before := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [feistel, Fin.init_update_last, update_self]
      split_ifs
      · exact ⟨feistel (Fin.init f), 1, fun _ => rfl⟩
      · exact ⟨(feistel (Fin.init f)).trans (prodComm G G), prodComm G G, fun _ => rfl⟩
    | cast i =>
      obtain ⟨before, after, h⟩ := ih (Fin.init f) i
      simp only [feistel, Fin.init_update_castSucc, h, update_of_ne (Fin.castSucc_lt_last i).ne']
      exact ⟨before, after.trans _, fun _ => rfl⟩

/-- Further rounds are an independent permutation after the first ones. -/
theorem network_random_of_le [Finite G] {s : ℕ} (le : s ≤ r) : ∃ rest : Law (Perm (G × G)),
    network (fun _ : Fin r => random) = rest.bind fun σ => (network fun _ : Fin s => random).map (σ * ·) := by
  induction r, le using Nat.le_induction with
  | base => exact ⟨.pure 1, by simp⟩
  | succ r _ ih =>
    obtain ⟨rest, h⟩ := ih
    let last (g : G → G) := if r % 2 = 0 then leftRound g else rightRound g
    have step : network (fun _ : Fin (r + 1) => random) =
        random.bind fun g => (network fun _ : Fin r => random).map (last g * ·) := Law.ext' fun φ => by
      rw [network, Law.pi_finSnoc]
      simp only [network, Law.ex_map, Law.ex_bind, feistel, Fin.init_snoc, Fin.snoc_last]
      exact Law.ex_comm _ _ _
    exact ⟨random.bind fun g => rest.map (last g * ·), by rw [step, h]; rfl⟩

variable [Fintype G] [DecidableEq G] {X : Type} [Fintype X] [DecidableEq X]

/-- An answer of the network depends on one value of each round function. So the acceptance probability is a polynomial of
degree `2 q` in the table of that function. The map `point` says which queries are allowed. -/
theorem acceptance_of_kWiseUniform (A : Attacker X (G × G)) (point : X → Bool × G × G) (f : Fin r → G → G) (i : Fin r)
    {F : Law (G → G)} (h : F.KWiseUniform (2 * A.queries)) :
    (F.ex fun g => A.acceptance (standardOracle fun x => bothWays (feistel (update f i g)) (point x))) =
      random.ex fun g => A.acceptance (standardOracle fun x => bothWays (feistel (update f i g)) (point x)) := by
  obtain ⟨before, after, split⟩ := feistel_update f i
  simp only [split]
  have degree := (A.degreeIn_prob (degreeIn_standardOracle fun O : X → G × G => O) (· = true)).comp
    (table' := fun g : G → G => g) (g := fun g x => bothWays (after * leftRound g * before) (point x)) (m := 1) fun x => by
      rcases point x with ⟨_ | _, z⟩
      · exact ⟨{(before z).2}, by simp, fun g g' same =>
          congrArg (fun v => after ((before z).1 + v, (before z).2)) (same _ (Finset.mem_singleton_self _))⟩
      · exact ⟨{(after.symm z).2}, by simp, fun g g' same =>
          congrArg (fun v => before.symm ((after.symm z).1 + -v, (after.symm z).2)) (same _ (Finset.mem_singleton_self _))⟩
  exact degree.ex_eq fun S small => (h S (by omega)).trans (Law.kWiseUniform_unif _ S le_rfl).symm

/-- The round functions are replaced one at a time. -/
theorem accepts_network_eq (A : Attacker X (G × G)) (point : X → Bool × G × G) {f f' : Fin r → Law (G → G)}
    (h : ∀ i, f i = f' i ∨ (f i).KWiseUniform (2 * A.queries) ∧ f' i = random) :
    accepts A ((network f).map fun π x => bothWays π (point x)) =
      accepts A ((network f').map fun π x => bothWays π (point x)) := by
  suffices ∀ S : Finset (Fin r), accepts A ((network (S.piecewise f f')).map fun π x => bothWays π (point x)) =
      accepts A ((network f').map fun π x => bothWays π (point x)) by simpa using this .univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert i S new ih =>
    rw [← ih, Finset.piecewise_insert]
    conv_rhs => rw [← update_eq_self i (S.piecewise f f')]
    simp only [accepts, network, Law.pi_update, Law.ex_map, Law.ex_bind, Finset.piecewise, ite_eq_right new]
    refine Law.ex_congr _ fun g => ?_
    rcases h i with same | ⟨limited, uniform⟩
    · rw [same]
    · rw [uniform, acceptance_of_kWiseUniform A point g i limited]

end QuantumLubyRackoff
