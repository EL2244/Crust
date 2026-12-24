import Potluck.Spec.UnmodifiedDirect
import Games.Layer.Kinds
import Games.N000006.Assumptions
import Games.N000008.Prf
/-! Note 000006: a PRF with a fresh key on every call, against the game for one key. -/
open Sylvanite Faest Faest.Unmodified
namespace Games.N000006
variable (C : Ctx) (H : Query → C.Ans) (D : Prog (PrfSig C) Bool)

/-- `H₃(x ‖ ρ)` as a keyed function. -/
def hashed (ρ : C.Key) (x : Bits) : Coins C := (H ⟨.H3, x ++ toBits ρ⟩).setWidth _

/-- The distinguisher with the hash function fixed. It names the keys by the numbers of its calls. -/
noncomputable def numberedCalls : Comp (ℕ × Bits) (fun _ => Coins C) Bool := ((dice D).sim (fun
  | .ro q, n => .pure (H q, n)
  | .prf x, n => .query (n, x) fun a => .pure (a, n + 1)) 0).bind fun o => .pure o.1

/-- With `q` calls, `advPrf` is a sum of `q` advantages under one key, with the other sign. -/
theorem fresh_prf {q} (h : D.AtMost (fun x : PrfQ => x matches .prf _) q) :
    (advPrf C H D : ℝ) = -∑ j ∈ Finset.range q, prfGap (PMF.uniformOfFintype _) (hashed C H) (hybrid (PMF.uniformOfFintype _) (hashed C H) j (numberedCalls C H D)) ∧
    ∀ j, (hybrid (PMF.uniformOfFintype _) (hashed C H) j (numberedCalls C H D)).QBound q ∧ Rolls (hybrid (PMF.uniformOfFintype _) (hashed C H) j (numberedCalls C H D)) := by
  have cost : (numberedCalls C H D).QBound q := by
    refine (cost_map ..).2 (cost_sim' ?_ ((dice_cost ..).1 h) _)
    rintro (_ | _) _
    exacts [.pure _ _, cost_query.2 ⟨le_rfl, fun _ => .pure _ _⟩]
  have rolls : Rolls (numberedCalls C H D) := by
    refine (Rolls.sim ⟨_, .refl _⟩ ?_ _).bind fun _ => .pure _
    rintro (_ | _) _
    exacts [.pure _, .query _ fun _ => .pure _]
  refine ⟨?_, fun j => ⟨hybrid_cost _ _ cost j, hybrid_rolls _ _ (.unif _) rolls j⟩⟩
  have world (b) : (dice (D.lift (world C b))).eval H = ((dice D).run (fun q (s : Unit) => ((dice (world C b q)).eval H).map (·, s)) ()).map Prod.fst := by
    rw [dice_lift, eval_eq_run, run_subst]; congr; funext q s
    rw [eval_eq_run, PMF.map_comp]; exact (PMF.map_id _).symm
  have real : (dice (D.lift (Unmodified.world C true))).eval H = manyReal (PMF.uniformOfFintype _) (hashed C H) (numberedCalls C H D) := by
    simp only [world, manyReal, numberedCalls, rom, run_subst, run_fst, run_sim, PMF.map_comp]
    refine run_rel _ (fun _ u => ∀ i, u.1 ≤ i → Log.get u.2 i = none) ?_ (asks_true _) fun _ _ => rfl
    rintro (q | x) _ ⟨n, L⟩ - e
    · exact ⟨_, PMF.pure (), fun _ => H q, fun _ => (), fun _ => (n, L), by simp [Unmodified.world, Prog.ask, dice, Comp.eval, PMF.pure_map],
        by simp [Comp.run, PMF.pure_map], fun _ => e⟩
    · refine ⟨_, PMF.uniformOfFintype C.Key, (hashed C H · x), fun _ => (), fun ρ => (n + 1, ⟨n, ρ⟩ :: L), ?_, ?_, fun ρ i hi => ?_⟩
      · simp only [Unmodified.world, if_true, dice_bind, eval_bind, N000008.eval_bits (T := C.O) H, PMF.map_bind]
        exact congrArg _ (funext fun ρ => by simp [Ctx.hash, bind, pure, Prog.ask, Prog.bind, dice, Comp.eval, PMF.pure_map, hashed])
      · simp only [Comp.run, ro, e n le_rfl, PMF.bind_map, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, Function.comp_def]; rfl
      · exact (get_head ..).trans ((if_neg (by dsimp only at hi; omega)).trans (e i (by dsimp only at hi ⊢; omega)))
  have ideal : (dice (D.lift (Unmodified.world C false))).eval H = prfIdeal (numberedCalls C H D) := by
    simp only [world, prfIdeal, numberedCalls, rom, run_fst, run_sim, PMF.map_comp]
    refine run_rel _ (fun _ u => ∀ i x, u.1 ≤ i → Log.get u.2 (i, x) = none) ?_ (asks_true _) fun _ _ _ => rfl
    rintro (q | x) _ ⟨n, L⟩ - e
    · exact ⟨_, PMF.pure (), fun _ => H q, fun _ => (), fun _ => (n, L), by simp [Unmodified.world, Prog.ask, dice, Comp.eval, PMF.pure_map],
        by simp [Comp.run, PMF.pure_map], fun _ => e⟩
    · refine ⟨_, PMF.uniformOfFintype (Coins C), id, fun _ => (), fun a => (n + 1, ⟨(n, x), a⟩ :: L), ?_, ?_, fun a i y hi => ?_⟩
      · simp only [Unmodified.world, Bool.false_eq_true, if_false]; erw [N000008.eval_bits (T := C.O) H]; rfl
      · simp only [Comp.run, ro, e n x le_rfl, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]; rfl
      · exact (get_head ..).trans ((if_neg fun c => by cases c; dsimp only at hi; omega).trans (e i y (by dsimp only at hi ⊢; omega)))
  rw [advPrf, Rat.cast_sub, probWith_eq, probWith_eq, real, ideal, ← neg_sub, many_eq _ _ _ (names_of_cost cost)]; rfl

end Games.N000006
