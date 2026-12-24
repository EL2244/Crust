import Vrf.Lattice.Proof.Altered.Plan
import Common.Tools.Same
/-! # The tester decides the game of malleability -/
noncomputable section
namespace Vrf.Lattice.Altered
open Classical Common Common.Prog Vrf.Core Quantum Claims
variable {P : Params} {rule : Rule}

/-- The proofs given so far. -/
def shownProofs (l : (user P rule).Log) : List (Input × Option Bytes) :=
  l.filterMap fun | ⟨.act (.prove _ x _), r⟩ => some (x, r.1) | _ => none
/-- The states of the tester and of the game with no log. -/
def forget (s : (user P rule).State) : (Step6.tester P).σ × (user P rule).bare.σ := ((s.1 0, shownProofs s.2.2), s.1, s.2.1)
theorem forget_host (x) (s : (user P rule).State) : (fun r => (r.1, forget r.2)) <$> (user P rule).host x s =
    (fun r => (r.1.1, r.1.2, r.2)) <$> ((Step6.tester P).host x (forget s).1).serve (user P rule).bare.host (forget s).2 := by
  rcases x with x | e | (_ | _) | e
  · rfl
  all_goals first | exact e.elim | skip
  all_goals simp only [Step6.tester, System.host, System.bare, serve_map, serve_call, Functor.map_map]; rfl
theorem serve_left {α : Type} (p : Hashing P α) (s) : (left p).serve (user P rule).bare.host s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem tests : Tests := fun P rule A => by
  refine Prog.Below.pr ?_ _
  have e (y : (user P rule).Pub × (user P rule).σ) : ((Step6.tester P).run A y.1).serve (user P rule).bare.host y >>=
      (fun r => (pure r.1 : Hashing P Prop)) = (A y.1).serve (user P rule).host (y.1, y.2, []) >>= fun r =>
        (fun v => v ≠ none ∧ (r.1.2.1, some r.1.2.2) ∉ shownProofs r.2.2.2) <$> verify P (r.2.1 0) r.1.2.1 r.1.2.2 := by
    have a := serve_abs forget (h := (user P rule).host) (h' := fun x (u : (Step6.tester P).σ × (user P rule).bare.σ) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((Step6.tester P).host x u.1).serve (user P rule).bare.host u.2) forget_host (A y.1) (y.1, y.2, [])
    have b := serve_serve_pair (Step6.tester P).host (user P rule).bare.host (A y.1) (y.1 0, []) y
    refine Eq.trans (congrArg (· >>= _) ((serve_seq (user P rule).bare.host ((A y.1).serve (Step6.tester P).host (y.1 0, []))
      (fun r => (Step6.tester P).last r.1 r.2) y).trans (congrArg (· >>= _) (b.trans (congrArg _ a.symm))))) ?_
    simp only [bind_map_left, Step6.tester, serve_map, bind_pure_comp, _root_.map_bind, Functor.map_map]
    exact congrArg _ (funext fun r => (congrArg _ (serve_left _ _)).trans (Functor.map_map ..))
  refine .trans (.of_same (.of_eq (bind_map_left ..))) (.trans ?_ (.of_same (.of_eq (bind_map_left ..).symm)))
  refine .right _ fun y => .trans ?_ (.of_same (.of_eq (e y).symm))
  refine .right _ fun ⟨⟨i, x, π⟩, s⟩ => ?_
  obtain rfl : i = 0 := Subsingleton.elim ..
  refine .map _ fun v h => ⟨h.1, fun m => ?_⟩
  obtain ⟨⟨c, r⟩, hc, e⟩ := List.mem_filterMap.1 m
  rcases c with _ | (⟨i, x', a⟩ | _) | c
  · cases e
  · obtain ⟨r, z⟩ := r
    obtain rfl : i = 0 := Subsingleton.elim ..
    cases e; exact h.2.1 a z hc
  · cases e
  · exact c.elim
end Vrf.Lattice.Altered
