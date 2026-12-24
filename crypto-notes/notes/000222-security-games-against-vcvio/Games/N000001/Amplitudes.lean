import Bridge.Proof.Family
import Moulin.QStmt
import Games.Rational.Approx
import Games.N000001.MachineQuantum
/-! The machine part of note 000001: its quantum game against programs with complex amplitudes, in the model of note 000005. -/
open Sylvanite Sylvanite.Quantum Games.Rational Threshold Threshold.Moulin Classical
open E2E (Y)
namespace Games.N000001

theorem total_of_whole {Q A α : Type} {T : Prog Q A α} (h : Bridge.Whole T) : Total T := by
  induction T with
  | ret => trivial
  | ask q k ih => exact fun a => ih a (h a)
  | coin d k ih => exact ⟨h.1, fun b _ => ih b (h.2 b)⟩

theorem iid_mass {α : Type} {d : Skel.Dist α} (h : d.mass = 1) : ∀ n, (Skel.iid d n).mass = 1
  | 0 => E_pure ..
  | n + 1 => (E_bind ..).trans ((E_congr (g := fun _ => 1) _ fun _ => Games.Lattice.map_mass (iid_mass h n) _).trans h)

variable {σ : Type} (m : Machine XQ σ) (W : Moulin.Num → Com) (verify : Threshold.Bytes → Threshold.Bytes → Threshold.Bytes → Orc (Option Bool))
  {G : Skel.Q.Reg XQ Y} (p : Circuit G (Cmd XQ) (fun _ => Ans) Forgery) (ε : {ε : ℝ // 0 < ε})

/-- The game under `SecureQ`, over the programs of note 000005. -/
noncomputable def quantumGame : PMF Bool := rom (fun _ => entry _ univ_ne)
  (((den (fun x => .query (.xof x) fun | .y y => .pure y | _ => .pure fun _ => 0) (program p)).sim
    (fun c w => dice (toDice (fun _ => id) (.seen [], start σ) (step m W w c))) (start σ)).bind
      fun r => dice (toDice (fun _ => id) false (won m W r.2 verify r.1)))

theorem machine_le (hm : ∀ e s x, Bridge.Whole (m.exec e s x)) (hv : ∀ k M s, Bridge.Whole (verify k M s)) :
    quantumGame m W verify p true ≤ .ofReal (succ m W verify ((rational p ε).den asXof) : ℚ) + .ofReal ε.1 := by
  have exec (e s x) {β} (f : _ → β) : Total ((m.exec e s x).map f) := (total_of_whole (hm e s x)).bind fun _ => trivial
  have e (A) : succ m W verify A = chance (MM.univ Y) (play (step m W) (start σ) (fun o w => won m W w verify o) A) := by
    unfold succ chance play; congr!
  rw [e]
  refine le_rational _ _ (won := fun o w => won m W w verify o) (fun w c => ?_) (fun o w => ?_) _ (fun U w => ?_) p ε _ fun _ _ => rfl
  · cases c <;> simp only [Moulin.step, World.run]
    case xof => exact fun _ => trivial
    case make => split; exacts [⟨iid_mass (Skel.Dist.mass_unif univ_ne) 2, fun _ _ => exec ..⟩, trivial]
    all_goals repeat' first | exact trivial | exact exec .. | split
  · unfold won
    split; exact trivial
    split; exacts [(total_of_whole (hv ..)).bind fun _ => trivial, trivial]
  · induction U with
    | ret a => rfl
    | ask x k ih => simp only [asXof, via, Moulin.step, Skel.Prog.bind, map] at ih ⊢; simp only [ih]
    | coin d k ih => exact congrArg (Skel.Prog.coin d) (funext ih)

/-- A program with complex amplitudes wins at most as often as its rational form, up to `ε`. That form meets the premises of `SecureQ` with
the same budgets. -/
theorem quantumGame_le (code) : quantumGame (codeMachine code) W Fips.verify p true ≤
      .ofReal (succ (codeMachine code) W Fips.verify ((rational p ε).den asXof) : ℚ) + .ofReal ε.1 ∧
    Plain (rational p ε) ∧ ∀ w a n, (program p).Cost (weight a w) n → (rational p ε).Budget w a n := by
  refine ⟨machine_le _ W _ p ε (Bridge.family_code code ()).2 Bridge.whole_verify, ?_, fun w a n => rational_budget w a p ε n⟩
  induction p generalizing ε with
  | pure => trivial
  | unif n k ih => exact fun i => ih i ε
  | query q k ih => rcases q with (_ | I) | q; exacts [⟨rfl, ih _ ε⟩, fun i => ih i _, fun a => ih a ε]

end Games.N000001
