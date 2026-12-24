import Vrf.Ring.Quantum.Proof.Tables
import Vrf.Qrom.Witness.Counted
/-! # The error of soundness at one budget, a player in superposition, and a twin -/
noncomputable section
namespace Vrf.Ring.Owned.Witness
open Common Classical Vrf.Ideal Vrf.Qrom Vrf.Ring.Witness

/-- At 2^40 queries in 2^40 layers and 2^64 calls, with 2^20 claims, the error is below 2^-42. It counts the verifier's calls twice. -/
theorem error_at : wiredErr 90752 (2 ^ 40) (2 ^ 40) (2 ^ 64 + 2 ^ 20 * 90752) ≤ 1 / 2 ^ 42 ∧
    ∀ nv q d h, wiredErr nv q d h = soundErr 4 (Core.work q d (h + 2 * nv)) := by
  refine ⟨?_, fun _ _ _ _ => rfl⟩
  have w : Core.work (2 ^ 40 : ℕ) (2 ^ 40 : ℕ) ((2 ^ 64 + 2 ^ 20 * 90752 : ℕ) + 2 * (90752 : ℕ)) ≤ 2 ^ 83 := by
    have a : √(((2 ^ 64 + 2 ^ 20 * 90752 : ℕ) : ℝ) + 2 * (90752 : ℕ)) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have b : √(((2 ^ 40 : ℕ) : ℝ) * (2 ^ 40 : ℕ)) ≤ 2 ^ 40 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    exact le_trans (b := (2 ^ 33 + 2 * 2 ^ 40) ^ 2) (by unfold Core.work; gcongr) (by norm_num)
  exact (wiredFigure _ (work_nonneg ..) (w.trans (by norm_num))).trans (le_trans (b := 5 * 2 ^ 83 / 2 ^ 128) (by gcongr) (by norm_num))
/-- A player that queries O in superposition meets the premise on counts with no classical call. -/
theorem superposed :
    let ask (z : Fin 2) : Talks (Two (fun _ : Empty => Unit) fun _ : Fin 2 × Unit => ZMod 2) (Fin 2) Unit Unit (ZMod 2) :=
      .ask (.inl (.inr (z, ()))) .ret
    let P : QPlayer (fun _ : Empty => Unit) Unit (Fin 2) (ZMod 2) Unit Unit :=
      show Prog _ _ _ from (fun y => [⟨[0, 1], (), y⟩]) <$> (Quantum.Wit.deutsch.shadow ()).via ask
    Qrom.Counted first onLast 1 1 1 0 P := by
  intro ask P
  exact (Qrom.Witness.oneQuery.1.via (f := ask) (a' := first) (o' := onLast) (k := 1) fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩).map _
/-- With many keys the function is not injective, and a lister wins with no call. -/
theorem twin_needs : twin (atPoint (W₀ := .none) (A := Unit) (D := Unit) fun _ (_ : Bool) _ => ()) .closed (pure [((), ())]) = 1 := by
  rw [twin, chanceBy, ← mean_ind_true, mean_bind, mean_congr _ (g' := fun _ => 1) fun ω _ => ?_, mean_const]
  · rfl
  · erw [Env.law_pure, mean_pure]; exact ind_pos ⟨_, List.mem_cons_self, true, false, nofun, rfl, rfl⟩
end Vrf.Ring.Owned.Witness
