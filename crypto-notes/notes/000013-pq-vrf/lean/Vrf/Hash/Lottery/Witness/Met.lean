import Vrf.Hash.Lottery.Main
import Vrf.Hash.Lottery.Witness.Secret
/-! # Events that occur, and premises that hold together -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook
/-- Under a constant hash two different points clash. -/
theorem clash : Clash (fun _ => 0) [.step 0, .salt 0] := ⟨.step 0, by simp, .salt 0, by simp, nofun, rfl⟩
/-- For all terms and owners, the chain tree's simulator meets the premises of `Secret` at each counted attacker. -/
theorem simulated (X : Type) (T : Terms) (n : ℕ) (e : Point Node Node Draw ↪ X) (account : Fin n → Node) :
    let M := (Secrecy.chainLayout e T.shape n false).sim; let δ : ℝ := n * 2 ^ T.shape.h * T.shape.L / 2 ^ 256
    T.Total e M ∧ M.Still (fun _ => unif Node) 1 ∧ ∀ A (q d h : ℕ), Delay.Plays Sum.isLeft q d h A →
      Delay.Ideal M ((T.layer e account).run A) (2 * √(q * d * δ)) (h * δ + (n * (2 ^ T.shape.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257) :=
  have c := Secrecy.chain X Draw e T.shape n false _ le_rfl
  ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, c.still, fun A q d h u => (c.ideal _ q d h ((secret X T n e account A).1 q d h u)).1⟩
abbrev Pt := Point Node Node Draw
/-- Hashes a point, gives the hash as the first beacon, and has the first of 2^40 owners claim slot 0. -/
def claims : eightChains.Player (2 ^ 40) Pt := fun _ => .ask (.inl (.step 0)) fun y => .ask (.inr (.beacon y)) fun _ =>
  .ask (.inr (.claim 0 ⟨0, by decide⟩ thousandth)) fun r => .ret (r ≠ none)
abbrev chainSim := (Secrecy.chainLayout (.refl Pt) eightChains.shape (2 ^ 40) false).sim
/-- In the third row, with 2^40 owners and any accounts, these premises hold for this attacker at an error below 2^-150. -/
theorem simulatedAt (account : Fin (2 ^ 40) → Node) : eightChains.Total (.refl Pt) chainSim ∧ ∃ x ε : ℝ, 0 ≤ x ∧ 0 ≤ ε ∧ x + ε < 1 / 2 ^ 150 ∧
    Delay.Ideal chainSim ((eightChains.layer (.refl Pt) account).run claims) x ε := by
  obtain ⟨a, -, b⟩ := simulated Pt eightChains (2 ^ 40) (.refl _) account
  refine ⟨a, _, _, by positivity, by positivity, ?_, b claims 0 0 1 ((Delay.playsAll ..).1 _ 1 fun _ =>
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩)⟩
  rw [show eightChains.shape.h = 3 from rfl, show eightChains.shape.L = 512 from rfl, pow_succ 2 256]; norm_num
end Vrf.Hash.Lottery.Witness
