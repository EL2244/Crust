import NoisyXor.Conclusion.Attackers
import NoisyXor.ThreeXors.Construction
import NoisyXor.ThreeXors.Hint
import ThreeXors.PostQuantum.FixingAnswers

/-! # Extra gates stand in for the attackers (Section 11.1)

Our reductions fix an attacker's coins, and a quantum circuit has none. Three XORs gets round this by sampling the
circuit's answer to every input in advance. The tables of answers become extra gates. They are as strong as quantum
circuits, and yet they do not help to win any game from a countable family that is named beforehand. -/

noncomputable section
namespace NoisyXor
open Complexity Cryptography
open ThreeXors.PostQuantum (Game Pair indexSize)

/-- The gates `G` are strong enough for the construction to resist `V`. Circuits of size `2 ^ L` with these gates do at most
`2 ^ -L` better, in the given problems, than attackers of size `2 ^ O(L)`. -/
structure StandsIn (G : GateSet) (V : Attackers) (C : ℕ) (games : List ℕ → Game) (pairs : List ℕ → Pair) : Prop where
  works : ConstructionWorks G V
  game (i : List ℕ) {L : ℕ} {β : ℝ} : indexSize i + len (games i).In + len (games i).Out < 2 ^ L →
    (∀ A, V.Computes A (2 ^ (C * (L + 1))) → ((games i).draw.ex fun p => (A p.1).pr (· ∈ p.2)) ≤ β) →
    ∀ A, HasCircWith G A (2 ^ L) → ((games i).draw.pr fun p => A p.1 ∈ p.2) ≤ β + 1 / (2 ^ L : ℕ)
  pair (i : List ℕ) {L : ℕ} {ε : ℝ} : indexSize i + len (pairs i).Sample < 2 ^ L →
    V.Indist (2 ^ (C * (L + 1))) ε (pairs i).left (pairs i).right →
    (pairs i).left ≈[G; 2 ^ L, ε + 1 / (2 ^ L : ℕ)] (pairs i).right
  hint {y L L' : ℕ} : 3 * y + 2 ≤ L → L' ≤ L →
    ¬V.SolveHints (2 ^ y) ((2 ^ y) ^ 3) (2 ^ (C * (L + 1))) → LpnObfuscation.Quoted.HintIsHard G y L'

theorem standsIn_classical {C : ℕ} (pos : 0 < C) (games : List ℕ → Game) (pairs : List ℕ → Pair) :
    StandsIn noGates .classical C games pairs :=
  have larger (L : ℕ) : 2 ^ L ≤ 2 ^ (C * (L + 1)) := two_pow_le (by nlinarith)
  { works := constructionWorks_classical
    game := fun i L β _ hard A hA =>
      ((Attackers.classical_success_iff (games i).draw Prod.fst (fun p y => y ∈ p.2) β).1 hard A
        ((hasCircWith_noGates.1 hA).mono (larger L))).trans (le_add_of_nonneg_right (by positivity))
    pair := fun _ L _ _ hard =>
      (indistWith_noGates.2 (Attackers.classical_indist_iff.1 hard)).mono (larger L) (le_add_of_nonneg_right (by positivity))
    hint := fun _ le hard solved =>
      hard ((solveHints_of_hintSolved solved).mono (Nat.two_pow_pos _) ((two_pow_le le).trans (larger _))) }

theorem exists_gates : ∃ C, ∀ V games pairs, ∃ G, StandsIn G V C games pairs := by
  obtain ⟨C, fix⟩ := ThreeXors.PostQuantum.fixing_answers
  refine ⟨C + 1, fun V games pairs => ?_⟩
  rcases V with _ | ⟨gates, finite, advice⟩
  · exact ⟨_, standsIn_classical (by omega) games pairs⟩
  obtain ⟨G, simulates, keeps⟩ := fix gates advice ⟨finite.isUnitary, finite.contains⟩ games pairs
  obtain ⟨c, covers⟩ := LpnObfuscation.covers_of_simulates finite simulates
  have room (L : ℕ) : (2 ^ L + 1) ^ C ≤ 2 ^ (C * (L + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by have := L.two_pow_pos; omega) C
  have more (L : ℕ) := (room L).trans (two_pow_le (Nat.mul_le_mul_right _ C.le_succ))
  refine ⟨G, constructionWorks_of_covers (V := .quantum gates finite advice) covers,
    fun i L _ small => keeps.game i small le_rfl (more L), fun i L _ small => keeps.pair i small le_rfl (more L),
    fun {y L L'} large le hard => ?_⟩
  have cube : (2 ^ y) ^ 3 * 4 ≤ 2 ^ L := le_trans (le_of_eq (by ring)) (two_pow_le large)
  have first : 2 ^ y ≤ (2 ^ y) ^ 3 := Nat.le_self_pow (by omega) _
  exact keeps.hint (B := 2 ^ L) (by have := y.two_pow_pos; omega) L'.two_pow_pos (two_pow_le le) (more L) fun solver =>
    hard (solveHints_of_hintHasSolver finite (Nat.two_pow_pos _) solver)

end NoisyXor
