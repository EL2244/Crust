import Games.Layer
/-! Noisy learning (LWE), short solutions (SIS) and SelfTargetMSIS in the generic forms of VCVio (`Games/VCVio/Lattice.lean`).
Without an oracle, the law of a solver's output is all that matters. -/
open Sylvanite ENNReal
namespace Games
variable {A S T H O Z : Type}

/-- Tell `(a, f s a + e)` from `(a, u)`: the two laws of the distinguisher's bit. -/
noncomputable def lweReal [Add T] (pA : PMF A) (pS : PMF S) (pE : PMF T) (f : S → A → T) (D : A × T → PMF Bool) : PMF Bool :=
  pA.bind fun a => pS.bind fun s => pE.bind fun e => D (a, f s a + e)
noncomputable def lweIdeal (pA : PMF A) (pU : PMF T) (D : A × T → PMF Bool) : PMF Bool := pA.bind fun a => pU.bind fun u => D (a, u)

/-- Find a valid solution for a random instance. -/
noncomputable def sis (pA : PMF A) (valid : A → S → Bool) (B : A → PMF S) : PMF Bool := pA.bind fun a => (B a).map (valid a)

/-- Find an input of the random oracle and a response that are valid for its value. The input has to be in the oracle's table. -/
noncomputable def selfTarget [DecidableEq H] (pA : PMF (A × T)) (D : PMF O) (valid : A → T → H → O → Z → Bool)
    (B : A × T → Comp H (fun _ => O) (H × Z)) : PMF Bool :=
  pA.bind fun a => ((B a).run (ro fun _ => D) []).map fun o => (o.2.get o.1.1).any fun y => valid a.1 a.2 o.1.1 y o.1.2

/-- The same, where the game asks the oracle for the value. -/
noncomputable def selfTarget' [DecidableEq H] (pA : PMF (A × T)) (D : PMF O) (valid : A → T → H → O → Z → Bool)
    (B : A × T → Comp H (fun _ => O) (H × Z)) : PMF Bool :=
  pA.bind fun a => rom (fun _ => D) ((B a).bind fun o => .query o.1 fun y => .pure (valid a.1 a.2 o.1 y o.2))

variable [DecidableEq H] (pA : PMF (A × T)) (D : PMF O) (valid : A → T → H → O → Z → Bool) (B : A × T → Comp H (fun _ => O) (H × Z))

/-- A solver that asks for its own input at the end, one more query, does as well in the first form as in the second. -/
theorem selfTarget_ask : selfTarget pA D valid (fun a => (B a).bind fun o => .query o.1 fun _ => .pure o) = selfTarget' pA D valid B := by
  simp only [selfTarget, selfTarget', rom, run_bind, Comp.run, PMF.map_bind, PMF.pure_map]
  congr; funext a; congr; funext o
  rw [ro]
  cases h : o.2.get o.1.1 with
  | some y => simp [h]
  | none => simp [PMF.bind_map, Function.comp_def, Log.get]

/-- The second form is no harder than the first. -/
theorem selfTarget_le : selfTarget pA D valid B true ≤ selfTarget' pA D valid B true := by
  simp only [selfTarget, selfTarget', rom, run_bind, Comp.run, ← PMF.bind_pure_comp, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]
  simp only [PMF.bind_apply _ _ true]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_right (ENNReal.tsum_le_tsum fun o => mul_le_mul_right ?_ _) _
  rw [← PMF.bind_apply, ro]
  cases h : o.2.get o.1.1 <;> simp

/-- Answers drawn from the image of a law: the program may as well apply the map itself. -/
theorem rom_map {Q O' α : Type} [DecidableEq Q] (D : PMF O) (f : O → O') (c : Comp Q (fun _ => O') α) :
    rom (fun _ => D.map f) c = rom (fun _ => D) (c.subst fun q => .query q fun y => .pure (f y)) := by
  suffices ∀ (L : Log Q fun _ => O) (L' : Log Q fun _ => O'), (∀ q, L'.get q = (L.get q).map f) →
      (c.run (ro fun _ => D.map f) L').map Prod.fst = ((c.subst fun q => .query q fun y => .pure (f y)).run (ro fun _ => D) L).map Prod.fst from
    this [] [] fun _ => rfl
  induction c with
  | pure a => intros; simp [Comp.run, Comp.subst, PMF.pure_map]
  | sample p k ih => intro L L' h; simp only [Comp.run, Comp.subst, PMF.map_bind, ih _ L L' h]
  | query q k ih =>
    intro L L' h
    simp only [Comp.run, Comp.subst, Comp.bind, PMF.map_bind, ro, h]
    cases e : L.get q with
    | some y => simpa using ih _ L L' h
    | none =>
      simp only [Option.map_none, PMF.bind_map, PMF.map_comp, Function.comp_def]
      refine congrArg _ (funext fun y => ih _ _ _ fun x => ?_)
      by_cases e : x = q
      · subst e; simp [Log.get]
      · exact (List.dlookup_cons_ne L' ⟨q, f y⟩ e).trans ((h x).trans (congrArg _ (List.dlookup_cons_ne L ⟨q, y⟩ e).symm))

end Games
