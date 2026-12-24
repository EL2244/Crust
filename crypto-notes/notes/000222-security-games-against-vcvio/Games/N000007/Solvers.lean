import Signer.Complex
import Target.Complex
import Games.N000007.Shapes
import Games.N000007.Terms
/-! The right sides of the quantum bounds of note 000007. `QuantumSolvers.lean` transfers the terms to the model of note 000005. -/
namespace Games.N000007
open Games.Rational MlDsa MlDsa.Signer Skel.QL
open Problems (advMLWE succSTM)
open Sig.Real (ofRat)
open Classical

/-- The three terms of `SecureQ`. -/
theorem qred_eq (B : QRed) (strong : Bool) : B.den.adv strong = (advMLWE fun M t => alone (B.dist M t)) +
    (succSTM fun sb M t => beside B.inH (B.solve sb M t)) + if strong then succMSIS fun M => alone (B.short M) else 0 := by
  have e : @Quant.spare B.X = fun inH => spare (FinSum.univ Problems.Y) inH :=
    funext fun inH => funext fun τ => funext fun p => by unfold Quant.spare spare; cases inH p <;> rfl
  unfold beside
  simp only [Red.adv, QRed.den, Quant.QRed.den, advMLWE, succMSIS, alone, Skel.Prog.out, Skel.Dist.Pr, E_map, E_bind, E_pure, e]

/-- Solvers with real amplitudes, rounded. -/
noncomputable def rounded (B : RRed) (ε : Rat) : QRed :=
  ⟨⟨B.X, B.inH, B.R, fun M t => approx (B.dist M t) ε, fun sb M t => approx (B.solve sb M t) ε⟩, fun M => approx (B.short M) ε⟩

/-- The right side of `SecureC` is within `4 ε` of that of the rounded solvers, which keep the budgets. -/
theorem rounded_near (B : RRed) {ε : Rat} (h : 0 < ε) (strong : Bool) : let B' := rounded B ε
    (ofRat (B'.den.adv strong) ≤ B.adv strong + 4 * ofRat ε ∧ B.adv strong ≤ ofRat (B'.den.adv strong) + 4 * ofRat ε) ∧
    ∀ a n, B.Within a n → ∀ M, (B'.short M).Budget (fun _ => a) 1 n ∧ ∀ t, (B'.dist M t).Budget (fun _ => a) 1 n ∧
      ∀ sb, (B'.solve sb M t).Budget (fun _ => a) 1 n :=
  ⟨adv_near ⟨_, _, _, rfl, fun _ _ => .approx _ h, fun _ _ _ => .approx _ h, fun _ => .approx _ h⟩ h strong, fun _ _ w M =>
    ⟨approx_budget (w M).1 ε, fun t => ⟨approx_budget ((w M).2 t).1 ε, fun sb => approx_budget (((w M).2 t).2 sb) ε⟩⟩⟩

/-- The same for a solver of SelfTargetMSIS with one oracle. -/
theorem oneOracle_near {G} (B : Target.Wide → RP G Target.Pt Target.Ball _) {ε : Rat} (h : 0 < ε) :
    let B' : Target.Solver := ⟨G, fun A => approx (B A) ε⟩
    realVal (Target.succ Target.zeta) id B ≤ ofRat (Target.succ Target.zeta B'.den) + ofRat ε ∧
      ofRat (Target.succ Target.zeta B'.den) ≤ realVal (Target.succ Target.zeta) id B + ofRat ε :=
  realVal_close id Target.Real.has_succ B h

end Games.N000007
