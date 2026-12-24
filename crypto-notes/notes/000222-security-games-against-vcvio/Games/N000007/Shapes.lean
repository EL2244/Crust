import Params
import Signer.Stmt
import Target.Std
import Quant.Complex
import Quant.Real.Link
import Runs.Finite
import Games.N000007.Scheme
import Games.N000007.Weight
/-! Games and problems of note 000007 as instances of the forms in `Games/Rational/Game.lean`.
`Games/Rational/Problems.lean` proves these forms equal to, or at most, the standard ones. -/
namespace Games.N000007
open Games.Rational MlDsa Classical
open Problems (Y Mat matLaw abar polysQ unifT)

/-- The game on calls. -/
theorem wins_eq {C R W F : Type} (step : W → C → Orc (R × W)) (w won) (A : Prog C R F) :
    Processor.wins step w won A = chance (FinSum.univ Y) (play step w won A) := rfl

open Params in
/-- MSIS. -/
theorem msis_eq (B) : let ζ := max (2 * (γ₁ - β)) (3 * γ₂ + 1 + 2 ^ 12 * τ); Signer.succMSIS B = search matLaw (fun A x => let n := 256 * (Params.k + Params.l)
    decide ((∃ i < n, x i ≠ 0) ∧ (∀ i < n, (x i).natAbs ≤ ζ) ∧ ∀ i < Params.k, abar A (polysQ x) i = 0)) B := by
  unfold Signer.succMSIS search
  exact E_congr _ fun A => congrArg _ (funext fun x => decide_eq_decide.2 Iff.rfl)

/-- SelfTargetMSIS with one oracle. -/
theorem oneOracle_eq (ζ) (B) : Target.succ ζ B = target ((unifT Target.Wide).map (·, ())) (FinSum.univ Target.Ball)
    (fun A _ h c y => let n := Params.k + Params.l
      decide (h.1 = Target.image A y) && decide ((∀ i < 256 * (n + 1), (y i).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * n + j) = c.coef j))
    fun a => (B a.1).map fun o => ((Target.image a.1 o.1, o.2), o.1) := by
  simp only [Target.succ, target, chance, Skel.Prog.out, Skel.Dist.Pr, E_bind, E_map, E_pure, E_run_bind, E_run_map, run, id,
    decide_true, Bool.true_and]
  rfl

/-- The game on calls for algorithms with complex amplitudes. -/
theorem oddsC_eq {Q C A O W : Type} [DecidableEq Q] (st : W → C → Prog Q Y (A × W)) (w won l) {G : Skel.Q.Reg Q Y} (T : Skel.QL.CP G C A O) :
    Amplitudes.oddsC st w won l T = weight (FinSum.univ Y) st w won l T := by
  obtain rfl : ‹DecidableEq Q› = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  rfl

/-- The premise of `SecureC`. -/
theorem plain_iff {Q C A O : Type} {G : Skel.Q.Reg Q Y} (T : Skel.QL.CP G C A O) : Plain T ↔ Quant.PlainC T := by
  induction T <;> simp_all [Plain, Quant.PlainC]

/-- Its challenger passes the reading of the table on to the oracle. -/
theorem lift_passes {X α : Type} (run : X → Signer.Exec) (x : X) (U : Orc α) (w) :
    ((Signer.lift U).mapQ (·, x)).via (fun w c => Signer.step (run c.2) w c.1) w = U.map (·, w) := by
  induction U with
  | ret a => rfl
  | ask p k ih => simp only [Signer.lift, Skel.Prog.mapQ, via, Signer.step, Skel.Prog.bind, Skel.Prog.map] at ih ⊢; simp only [ih]
  | coin d k ih => exact congrArg (Skel.Prog.coin d) (funext ih)

/-- On the calls of `Claim.playable` no step stops the run, and the judge does not. -/
theorem calls_total {ι : Type} (B : ι → Processor.Binary Signer.Entry) (code x w c s o) :
    Total (Signer.step (Processor.Finite.calls B code x) w c) ∧ Total (Signer.won s o w) := by
  have ask : ∀ l : List XQ, Total (Problems.askAll l : Orc _) := fun l => by
    induction l with
    | nil => trivial
    | cons x l ih => exact fun _ => total_map ih _
  have h : ∀ e i, Total (Processor.Finite.calls B code x e i) := fun _ _ => total_map (ask _) _
  refine ⟨?_, (total_hash ..).bind fun _ => (total_hash ..).bind fun _ => total_ite trivial (total_ite trivial ((total_verify ..).bind fun _ => trivial))⟩
  cases c <;> simp only [Signer.step]
  · exact fun _ => trivial
  · exact And.intro (Skel.Dist.mass_unif (univ_ne _ fun _ => 0)) fun _ _ => total_map (h ..) _
  · split; exact total_map (h ..) _; trivial
  · split; exact total_map (h ..) _; trivial
  · trivial

end Games.N000007
