import Vrf.Qrom.Witness.Samples
/-! # Samples: listed consequences in plain numbers, which fix the bound, the budgets and the pool -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum

/-- The simulator of `Simulates`, as a map from `r` samples to a law on outputs. -/
abbrev best {X Y : Type} [Fintype X] [Fintype Y] (B : Bare X Y) (n r : ℕ) (b : Bool) := ours B n ((r - n) / (2 * n)) r b
/-- The sample lemma with no oracle below. -/
def Plainly : Prop := ∀ (X Y : Type) [Fintype X] [Fintype Y] (B : Bare X Y) q d n r ν b, Fits B q d n → n ≤ r →
  |truth B ν - guess (best B n r b) ν| ≤ 12 * n ^ 2 / r ∧ √(truth B ν) ≤ √(guess (best B n r b) ν) + 6 * n ^ 2 / r
/-- Against the attacker of `Square`, where `n²` samples leave an error of 1/8, `192 n²` samples bring it to 1/16. -/
def Enough : Prop := ∀ n : ℕ, 0 < n → ∀ ν ν' b, let B := grover (12 * n ^ 2) n; errs B (best B n (192 * n ^ 2) b) ν ν' ≤ 1 / 16
/-- No simulator has an error of `C n/r`, and none errs by less than 1/10 with `r = C W` samples, for any constant `C`. -/
def NotLinear : Prop := ∀ C : ℕ,
  (∃ (N n r : ℕ) (B : Bare (Fin N) Bool) (ν ν' : PMF Bool), Fits B n n n ∧ n ≤ r ∧
    ∀ sim : (Fin r → Bool) → PMF Bool, C * n / r < errs B sim ν ν') ∧
  ∃ (N q r : ℕ) (B : Bare (Fin N) Bool) (ν ν' : PMF Bool), Fits B q 4 q ∧ C * Core.work q 4 0 ≤ r ∧
    ∀ sim : (Fin r → Bool) → PMF Bool, 1 / 10 ≤ errs B sim ν ν'
/-- The simulator for `small` has its one slot, one layer and one classical call below, and no fewer. -/
def Exactly : Prop := ∀ q d h, (simulator small 2 11 49 0).Meets (fun _ => true) (Law.Plain (fun _ => true) · 1) q d h ↔
  1 ≤ q ∧ 1 ≤ d ∧ 1 ≤ h
/-- The simulator for `reader` returns `false` on each path if its pool holds nothing else, and not otherwise. -/
def Hands : Prop := ∀ (m r : ℕ) (s : Fin r → Bool), Leaves (· = false) ((simulator reader 1 m r false).shadow ((), s)) ↔ ∀ j, s j = false
/-- A host whose oracle `true` shows a counter, which the message `false` raises. -/
def counter : Env Bool fun _ => ℕ := ⟨ℕ, .pure 0, fun x t => .pure (t, if x then t else t + 1)⟩
/-- It meets the premises on hosts, and does not if the message is taken for an oracle. -/
def Moving : Prop := Still id counter.answer ∧ Tabled counter id ∧ ¬Still (fun _ => true) counter.answer
def Pinned : Prop := Plainly ∧ Enough ∧ NotLinear ∧ Exactly ∧ Hands ∧ Moving
end Vrf.Qrom.Samples.Witness
