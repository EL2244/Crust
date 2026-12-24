import DualDistance.RankTests.Form
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# A rank test is a small circuit

Gaussian elimination over a fixed finite field takes polynomial time. So the test has circuits of polynomial size, in
which the vectors and the threshold are wired in.
-/

noncomputable section
namespace DualDistance
open Complexity Cryptography Shared

/-- Whatever the vectors and the threshold, comparing the rank of the syndrome matrix with the threshold takes a number
of gates that is polynomial in `M`. -/
theorem hasCirc_rank_syndrome (F : Type) [Field F] [Fintype F] :
    ∃ size : ℕ → ℕ, PolyBounded size ∧ ∀ M (u v : Fin M → Fin M → F) (τ : ℝ),
      HasCirc (fun y : Str M => decide ((syndrome u v y).rank ≤ τ)) (size M) := by
  let _ : Coded F := .comap (Fintype.equivFin F) (Equiv.injective _)
  -- The advice consists of the vectors and the set of ranks to accept.
  let Advice (M : ℕ) := (Fin M → Fin M → F) × (Fin M → Fin M → F) × Finset (Fin (M + 1))
  have fast : PDec (ext (ext enc Advice) fun a => Str a.1) fun p =>
      ∃ k ∈ p.1.2.2.2, (syndrome p.1.2.1 p.1.2.2.1 p.2).rank = k := by
    unfold syndrome Matrix.vecMulVec Advice
    polytime
  obtain ⟨gates, few, circuit⟩ := PDec.hasCirc (p := fun (a : Σ M, Advice M) y =>
    ∃ k ∈ a.2.2.2, (syndrome a.2.1 a.2.2.1 y).rank = k) fast
  obtain ⟨size, small, le_size⟩ := few.exists_forall_le (by unfold Advice; polytime)
  obtain ⟨c, -, hc⟩ := small.exists_le_poly (t := id) 0
  refine ⟨size, ⟨c, hc⟩, fun M u v τ => ?_⟩
  let accepted : Finset (Fin (M + 1)) := {k | k.val ≤ τ}
  refine ((circuit ⟨M, u, v, accepted⟩).mono (le_size _)).congr fun y => decide_eq_decide.2 ?_
  exact ⟨fun h => ⟨⟨_, Nat.lt_succ_of_le (syndrome u v y).rank_le_width⟩, by simpa [accepted] using h, rfl⟩,
    fun ⟨k, hk, eq⟩ => by simpa [accepted, ← eq] using hk⟩

/-- A family that yields to one rank computation is easy. -/
theorem EasyByRank.easy {S : ℕ → System} {η : ℝ} (h : EasyByRank S η) : Easy S η := by
  obtain ⟨F, _, _, -, u, v, -, separates⟩ := h
  obtain ⟨size, small, circuit⟩ := hasCirc_rank_syndrome F
  exact ⟨_, size, small, fun n => circuit _ (u n) (v n) (η * (S n).M), by simpa using separates⟩

end DualDistance
