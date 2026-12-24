import PrunedLedger.LargerSetSound
import PrunedLedger.SplitSimulation
namespace PrunedLedger.LedgerResults
open Hide Guard
variable {P : Rows} {S : Setup} {U : Nat}
/-- **Simulation** with any box X that Sim keeps -/
theorem privacy_any_box {β ι} (X : Mach β ι) (b : β) (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat} (hN : 0 < N)
    (A : AdvAnyBox U β ι) (hb : Bounded N Q Z (ideal (playG P S (inside X A b)) .init) fun _ => none) : ∃ s₀, ∀ s, s₀ ⊆ s →
      |Ex N s (fun ω => if gameBox P S X (PrunedLedger.envR S ω) A ⟨[], [], []⟩ ⟨[], [], []⟩ b then 1 else 0)
        - pr N true (simulatedBox P S X A b) (fun _ => none)| ≤ Q * Z / N := by
  simpa only [in_real, simulated, simulatedBox, in_world] using privacy_simulation hP hS hN _ hb
/-- the box of steps -/
theorem privacy_step_box (T S' dc) (hP : P.Ok) (hS : S.Correct) {N Q Z : Nat} (hN : 0 < N) (A : AdvAnyBox U _ _) :
    let X := stepBox P T S' dc
    Bounded N Q Z (ideal (playG P S (inside X A .init)) .init) (fun _ => none) → ∃ s₀, ∀ s, s₀ ⊆ s →
      |Ex N s (fun ω => if gameBox P S X (PrunedLedger.envR S ω) A ⟨[], [], []⟩ ⟨[], [], []⟩ .init then 1 else 0)
        - pr N true (simulatedBox P S X A .init) (fun _ => none)| ≤ Q * Z / N :=
  privacy_any_box _ _ hP hS hN A
/-- recipes exist, for any code: messages are made of words in Leak's table, words written in the terms,
drawn words, and answers of H on these -/
theorem privacy_recipes {α} (p : Split.Pm α) (s W) (w : Written W p) (h : Guard.Holds W s) : Said (Split.leak p s) W :=
  said_leak p w W [] s (fun _ => id) nofun h
end PrunedLedger.LedgerResults
