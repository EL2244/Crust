import NashFromLpn.Sanity.Equilibria
import Shared.Complexity.PolyTime

/-!
# Equilibria with the error 1/2 are easy to find

This is the algorithm of Daskalakis, Mehta and Papadimitriou. Take any row `i`, a best reply `j` to it, and a best reply `k` to
that. One player tosses a coin between `i` and `k`, and the other plays `j`. Then each makes a best reply half of the time.
-/

noncomputable section
namespace NashFromLpn
open Complexity Matrix

namespace Game

private def rough (G : Game) (i k : Fin G.m) (j : Fin G.n) : G.Profile :=
  ⟨Pi.single i (1 / 2) + Pi.single k (1 / 2), Pi.single j 1⟩

private theorem isEquilibrium_rough (G : Game) {i k : Fin G.m} {j : Fin G.n} (hj : ∀ c, G.B i c ≤ G.B i j)
    (hk : ∀ r, G.A r j ≤ G.A k j) : G.IsEquilibrium (1 / 2) (G.rough i k j) where
  mixed := by
    refine ⟨segment_single_subset_stdSimplex ℚ i k ?_, single_mem_stdSimplex ℚ j⟩
    exact ⟨1 / 2, 1 / 2, one_half_pos.le, one_half_pos.le, add_halves 1, by simp [rough, ← Pi.single_smul]⟩
  row x mixed := by
    have best : x ⬝ᵥ G.A.col j ≤ G.A k j := mixture_le mixed fun r _ => hk r
    simp only [rough, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply]
    linarith [(G.payoffs i j).1.1, (G.payoffs k j).1.2]
  column y mixed := by
    have first : (G.B *ᵥ y) i ≤ G.B i j := (dotProduct_comm ..).trans_le (mixture_le mixed fun c _ => hj c)
    have second : (G.B *ᵥ y) k ≤ 1 := (dotProduct_comm ..).trans_le (mixture_le mixed fun c _ => (G.payoffs k c).2.2)
    simp only [rough, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply]
    linarith [(G.payoffs k j).2.1]

section
variable {α : Type} {e : α → Tree} {G : α → Game} {i : ∀ a, Fin (G a).m} {j : ∀ a, Fin (G a).n}
  (hG : PTime e G) (hi : PTime e i) (hj : PTime e j)
include hG hi hj

/-- An algorithm can look up a payoff in the code of a game. -/
theorem btime_A : BTime e fun a => (G a).A (i a) (j a) :=
  have table : PTime e fun a i j => Binary.mk ((G a).A i j) := (PTree.snd hG).snd.fst
  ((table.app _ _ hi).app _ _ hj :)

theorem btime_B : BTime e fun a => (G a).B (i a) (j a) :=
  have table : PTime e fun a i j => Binary.mk ((G a).B i j) := (PTree.snd hG).snd.snd
  ((table.app _ _ hi).app _ _ hj :)

end

theorem exists_rough_finder : ∃ find : ∀ G : Game, G.Profile, PolyTime find ∧ ∀ G : Game, G.IsEquilibrium (1 / 2) (find G) := by
  obtain ⟨t, ht, best⟩ := PDec.exists_ptime (e := enc) (ι := fun G : Game => Fin G.m × Fin G.m × Fin G.n)
    (p := fun G t => (∀ c, G.B t.1 c ≤ G.B t.1 t.2.2) ∧ ∀ r, G.A r t.2.2 ≤ G.A t.2.1 t.2.2) (by polytime)
    (by polytime [btime_A, btime_B]) fun G => by
      have : Nonempty (Fin G.m) := ⟨⟨0, G.nonempty.1⟩⟩
      have : Nonempty (Fin G.n) := ⟨⟨0, G.nonempty.2⟩⟩
      obtain ⟨j, hj⟩ := Finite.exists_max (G.B ⟨0, G.nonempty.1⟩)
      obtain ⟨k, hk⟩ := Finite.exists_max fun r => G.A r j
      exact ⟨(_, k, j), hj, hk⟩
  have search : PolyTime t := ht.polyTime
  refine ⟨fun G => G.rough (t G).1 (t G).2.1 (t G).2.2, ?_, fun G => G.isEquilibrium_rough (best G).1 (best G).2⟩
  simp only [rough, Pi.add_def, funext (Pi.single_apply _ _)]
  polytime

end Game
end NashFromLpn
