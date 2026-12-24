import PrunedLedger.SplitSimulation
import PrunedLedger.MergePrivacyGame
/-! The counters of the privacy theorems are met at the design's parameters, under Cy with 16 slots, by short plays. -/
namespace PrunedLedger.LedgerResults
open Hide M Guard ToyReleases
def rowD : Row := ⟨0, 1, 4, 4095, 2 ^ 16, 16384, .Cy, 16, 16, [1]⟩
def tableD : Table := ⟨⟨4, 2100000000000000, 4095, 4096, 511, 2 ^ 16, 16384, 29, 32⟩, 12, [rowD]⟩
def rowsD : Rows := tableD.rowsAt rowD
/-- two paired plans with other accounts, payees, values and caps, their release, and one step -/
def pairD : AdvStep 2 := .move (depositPair 7) ⟨[], []⟩ [] fun _ =>
  .move (.release 0 [] 0 1) ⟨[], []⟩ (anCalls tableD ToySizeRuns.H []) fun
  | .form .. => .put rowD (.step (.node 0 [] [] 0)) [(.it, [0, 0])] fun b => .out (b.outs.length = 1)
  | _ => .out false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
theorem tableD_ok : tableD.Ok := ⟨rfl, ⟨_, .head _, rfl⟩, by decide, List.forall_mem_singleton.2 (by constructor <;> decide)⟩
theorem walkD_small : Small (playG rowsD (toy .Cy 16) (walk 1)) 9999999 := by repeat kstep
theorem pairD_small : ∀ f s, Small (playStep rowsD tableD ToySizeRuns.S 2 (toy .Cy 16) f pairD s) 99999 := by
  intro f s; cases f <;> cases s <;> repeat sstep
/-- The premises of privacy_simulation and privacy_merge_game hold, for every N, and neither game stops on the toy hash. -/
theorem design_privacy (N) : tableD.Ok ∧ rowsD.Ok ∧ (toy .Cy 16).Correct ∧
    (Bounded N 10000000 10000000 (ideal (playG rowsD (toy .Cy 16) (walk 1)) .init) (fun _ => none) ∧
      gameR rowsD (toy .Cy 16) (envR (toy .Cy 16) ω) (walk 1) ⟨[], [], []⟩ ⟨[], [], []⟩ = true) ∧
    ∀ s, let p := fun f => playStep rowsD tableD ToySizeRuns.S 2 (toy .Cy 16) f pairD s
      Bounded N 100000 100000 (ideal (p false) .init) (fun _ => none) ∧ Counted N 100000 (ideal (p false) .init) (fun _ => none) ∧
      Asks N (real (p true)) (fun _ => none) 100000 ∧
      realStep rowsD tableD ToySizeRuns.S 2 (toy .Cy 16) (fun _ v _ _ => v) pairD s ω = true :=
  ⟨tableD_ok, M.rows_ok tableD_ok (.head _) (List.forall_mem_singleton.2 le_rfl), ToySizeRuns.S_ok,
    ⟨(small_bounded _ _ walkD_small).1, by decide +kernel⟩, fun s =>
    have k := privacy_merge_game_counters (N := N) _ _ pairD s (pairD_small · s)
    ⟨k.1.1, k.1.2, k.2, by cases s <;> decide +kernel⟩⟩
/-- the bounds at Q = 2^100 and Z = 2^40 -/
theorem design_bounds : let N : ℚ := 2 ^ 256; let Q : ℚ := 2 ^ 100; let Z : ℚ := 2 ^ 40
    Q * Z / N = 1 / 2 ^ 116 ∧ 1 / 2 ^ 55 < 2 * (Q * Z + Q ^ 2) / N ∧ 2 * (Q * Z + Q ^ 2) / N < (1 + 1 / 2 ^ 59) / 2 ^ 55 := by
  norm_num
end PrunedLedger.LedgerResults
