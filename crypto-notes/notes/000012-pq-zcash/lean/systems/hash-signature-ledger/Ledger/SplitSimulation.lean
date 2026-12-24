import PrunedLedger.DecodedNodes
import Ledger.SimulationTheorem
namespace PrunedLedger.LedgerResults
open Hide Split
/-- **The simulation theorem**, Leak and Sim as two machines (simulated). Q, Z are the counters of the same game. -/
theorem leak_sim_split {P : Params} {S : Scheme Nat} {U : Nat} (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat}
    (hN : 0 < N) (A : Adv U) (hb : Bounded N Q Z (ideal (playS P S A) .init) fun _ => none) :
    ∃ s₀, ∀ s, s₀ ⊆ s →
      |Ex N s (fun ω => if gameR P S (envR S ω) A ⟨[], [], []⟩ ⟨[], []⟩ then 1 else 0)
        - pr N true (simulated P S A) (fun _ => none)| ≤ Q * Z / N :=
  ⟨_, fun s hs => by
    have := sound_eager hN _ hb s hs
    simp only [playS_eq hP hS] at this; rw [← er_all, pr_er]; exact this⟩
/-- the game whose counters are read is simulated, with notes and flags added -/
theorem leak_sim_split_counters {P : Params} {S : Scheme Nat} {U : Nat} (A : Adv U) :
    er (ideal (playS P S A) .init) = simulated P S A := er_all A
/-- in a move Leak reads the values of mask and order coins only -/
theorem leak_sim_split_decodes {P : Params} {S : Scheme Nat} {U : Nat} (rs) (h : Hon U T) (m) :
    (moveL P S rs h m).Decodes fun x => ∃ K q z, x = coin .h K q z 7 0 ∨ ∃ i, x = coin .h K q z 0 i :=
  move_dec rs h m
set_option maxRecDepth 100000 in
theorem walk_small_split : Small (playS ToySizeRuns.P ToySizeRuns.S walk) 99999 := by repeat kstep
/-- the premise is met with Q = Z = 100000, for any N -/
theorem leak_sim_split_example {N} :
    Bounded N 100000 100000 (ideal (playS ToySizeRuns.P ToySizeRuns.S walk) .init) fun _ => none :=
  (small_bounded _ _ walk_small_split).1
end PrunedLedger.LedgerResults
