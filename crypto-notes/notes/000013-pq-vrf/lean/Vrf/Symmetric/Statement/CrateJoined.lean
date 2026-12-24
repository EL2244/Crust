import Vrf.Symmetric.Statement.CrateIdeal
import Vrf.Symmetric.Statement.CrateTester
/-! # The figure, joined to δ and to pseudorandomness

The attackers call Ascon's permutation. The term γ is what that permutation adds to the chance of the named predictor. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vole Vole.Cipher Qrom Quantum Fintype
variable {In : Type} {u : Setting}

abbrev TesterOn (In : Type) (u : Setting) := Attacker (outputs In u).Pub (_ ⊕ Bool × Block) (Two (outputs In u).Tests fun _ => Block) Prop
/-- It computes Ascon's permutation. -/
def TesterOn.real (A : TesterOn In u) : QuantumTester In u := ⟨A.S, A.start, fun k => solve (both Ascon.P) (A.tree k)⟩
/-- The tester inside Core's reduction, with the calls of the permutation passed on. -/
def TesterOn.answering (A : TesterOn In u) (b : Bool) : Caller' In u :=
  let c := (outputs In u).answers (fun _ => unif Dg) b
  A.inside ⟨c.σ, fun k => left (c.first k), onward c.host, fun a s => left (c.last a s)⟩
variable [Fintype In] [Fintype (Pt (params In u))] [Fintype (St In)]
/-- The predictor's chance at Ascon's permutation, less its chance at an ideal one. -/
def excess (A : Caller' In u) (g : ℕ) : ℝ := let S := probedOn In u
  S.chance (beside (aesWorld In u) (.fixed (both Ascon.P))) (S.predicts g) (predictorOn A 2) -
    S.chance (idealWorld expand In (ideal _)) (S.predicts g) (predictorOn A 2)
/-- **δ for the crate,** for inputs of 32 bytes. -/
def CrateJoined : Prop := EachCaller fun In _ u _ _ _ A q d h n => card In ≤ 2 ^ 256 →
  let W := idealWork In u q d h n; let γ := excess A (q + 1)
  let δ := (honestly In u).delta (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.real.shadow
  ∀ s ∈ [(64, 34), (32, 55)], n ≤ 2 ^ s.1 → W ≤ 2 ^ 122 → δ ≤ √((4 * d + 1) * (492 * W / 2 ^ 128 + 1 / 2 ^ s.2 + γ)) + 2 / 2 ^ 128 ∧
    ((4 * d + 1) * W ≤ 2 ^ 117 → 4 * d + 1 ≤ 2 ^ (s.2 - 7) → δ ≤ 1 / 2 + √((4 * d + 1) * γ) + 2 / 2 ^ 128)
/-- **Pseudorandomness of the crate.** The two players keep the tester's counts. -/
def TesterJoined : Prop := ∀ (In : Type) [Fintype In] (u : Setting) [Fintype (Pt (params In u))] [Fintype (St In)]
  (A : TesterOn In u) (q d h n : ℕ), u.Crate → u.Wired → A.Caps (Sum.elim Sum.isLeft all) 1 q d h →
  (∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) (A.tree k).skel n) → card In ≤ 2 ^ 256 →
  let W := idealWork In u q d h n; let γ b := excess (A.answering b) (q + 1)
  let adv := |(outputs In u).pseudorandom (beside (aesWorld In u) (.random fun _ => unif Dg)) (fun _ => unif Dg) A.real.shadow|
  (∀ b, (A.answering b).Caps (Sum.elim Sum.isLeft all) 1 q d h ∧
    ∀ k, Law.Calls (Sum.elim Sum.isRight fun _ => false) ((A.answering b).tree k).skel n) ∧
  ∀ s ∈ [(64, 34), (32, 55)], n ≤ 2 ^ s.1 → W ≤ 2 ^ 122 → let root b := √((4 * d + 1) * (492 * W / 2 ^ 128 + 1 / 2 ^ s.2 + γ b))
    adv ≤ root true + root false + 4 / 2 ^ 128 ∧ ((4 * d + 1) * W ≤ 2 ^ 115 → 4 * d + 1 ≤ 2 ^ (s.2 - 9) →
      adv ≤ 1 / 2 + √((4 * d + 1) * γ true) + √((4 * d + 1) * γ false) + 4 / 2 ^ 128)
end Vrf.Symmetric.AsconVrf
