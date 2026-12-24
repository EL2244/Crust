import Vrf.Ring.Quantum.Statement.Games
/-! # Pins: soundness, simulation soundness and the budget of an attacker that asks for proofs -/
namespace Vrf.Ring.QHonest.Witness
open Common Classical Vrf.Nizk Vrf.Qrom Scheme
variable {W : Ideal.World} {K X M V G I α : Type} {S : Scheme W K X M V} {RG : G → Type}
/-- Soundness covers all attackers with `q` queries in `d` layers and `h` classical calls. -/
theorem qSound_pin (E₀ b) : S.QSound E₀ b ↔ ∀ (G : Type) (RG : G → Type) (E : Env G RG) (B : S.Wide RG (S.St × S.Pf)) q d h,
    Quantum.Tabled E all → Counted all Sum.isRight 1 q d h B → S.lies E E₀ B ≤ b q d h := .rfl
/-- A lie is an accepted proof of a false statement that was not itself simulated. -/
theorem lies_pin (T : S.Told) (E : Env G RG) (E₀) (B : S.Wants RG Unit (S.St × S.Pf)) : T.lies E E₀ B = (S.wide E E₀).Pr (do
    let r ← B.serve T.bare (T.start, [])
    let x ← S.full r.1.1
    let ok ← own ((S.Γ.verify x r.1.2).via (T.ask (fun _ => none) r.2.1))
    pure (ok = true ∧ r.1.1 ∉ r.2.2 ∧ ¬ ∃ w, S.rel x w)) := rfl
/-- The budget counts the calls of the proof system's oracles and the requests. -/
theorem wants_pin (B : S.Wants RG I α) (q d h n : ℕ) : B.Fits S q d h n ↔
    Counted (fun c => !(c matches .prove ..)) (· matches .hash _) 1 q d h B ∧ Law.Calls (· matches .prove ..) B n := by
  refine and_congr (iff_of_eq (congrArg₂ (Counted · · 1 q d h B) ?_ ?_)) (iff_of_eq (congrArg (Law.Calls · B n) ?_)) <;>
    exact funext fun c => by cases c <;> rfl
end Vrf.Ring.QHonest.Witness
