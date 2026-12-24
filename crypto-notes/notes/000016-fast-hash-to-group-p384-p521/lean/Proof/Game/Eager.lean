import Proof.Game.Compose
import Proof.Game.Cost

/-! # Lazy sampling is a function drawn at the start

For a finite set of messages the two worlds are those of the textbook definition. -/
namespace HashToGroup.Game
open Proof
open Function
open scoped Classical
set_option linter.unusedSectionVars false

variable {M X Y α : Type} [DecidableEq M] [Fintype M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- The oracle that answers by a function. -/
noncomputable def fixed (h : M → X) : Oracle M (fun _ => X) Unit := fun m _ => PMF.pure (h m, ())

/-- The real world with the function h. -/
noncomputable def realWith (f : X → Y) (h : M → X) : Oracle (M ⊕ M) (Answer M X Y) Unit
  | .inl m, _ => PMF.pure (h m, ())
  | .inr m, _ => PMF.pure (f (h m), ())

/-- The ideal world with the function F. -/
noncomputable def idealWith (S : Simulator M X Y) (F : M → Y) : Oracle (M ⊕ M) (Answer M X Y) S.State
  | .inl m, s => ((S.step m s).run (fixed F) ()).map Prod.fst
  | .inr m, s => PMF.pure (F m, s)

theorem uniform_update (m : M) (G : (M → X) → PMF α) :
    (PMF.uniformOfFintype (M → X)).bind G
      = (PMF.uniformOfFintype X).bind fun x => (PMF.uniformOfFintype (M → X)).bind fun h => G (update h m x) := by
  have e (x x' r) : update ((Equiv.funSplitAt m X).symm (x', r)) m x = (Equiv.funSplitAt m X).symm (x, r) := by
    funext m'; by_cases h : m' = m
    · subst h; simp
    · simp [h]
  simp only [uniform_equiv (Equiv.funSplitAt m X).symm, uniform_prod, e, PMF.bind_const]

theorem out_lazy (P : Prog M (fun _ => X) α) (T : M → Option X) :
    P.out randomOracle T
      = (PMF.uniformOfFintype (M → X)).bind fun h => P.out (fixed fun m => (T m).getD (h m)) () := by
  induction P generalizing T with
  | ret a => simp [out_ret]
  | rand p k ih => simp only [out_rand, ih]; exact PMF.bind_comm ..
  | ask m k ih =>
    simp only [out_ask, fixed, PMF.pure_bind]
    cases e : T m with
    | some x => rw [ro_some e, PMF.pure_bind, ih]; rfl
    | none =>
      rw [ro_none e, uniform_update m]
      simp only [PMF.bind_bind, PMF.pure_bind, ih, Option.getD_none, update_self]
      refine congrArg _ (funext fun x => congrArg _ (funext fun h => ?_))
      congr 2
      funext m'; by_cases hm : m' = m
      · subst hm; simp [e]
      · simp [hm]

/-- A random oracle with an empty table is a uniform function. -/
theorem randomOracle_eager (P : Prog M (fun _ => X) α) :
    (P.run randomOracle fun _ => none).map Prod.fst
      = (PMF.uniformOfFintype (M → X)).bind fun h => (P.run (fixed h) ()).map Prod.fst :=
  out_lazy P _

theorem realWorld_eager (f : X → Y) (D : Prog (M ⊕ M) (Answer M X Y) α) :
    (D.run (realWorld f) fun _ => none).map Prod.fst
      = (PMF.uniformOfFintype (M → X)).bind fun h => (D.run (realWith f h) ()).map Prod.fst := by
  have := randomOracle_eager (D.rename (A' := fun _ => X) (Sum.elim id id) fun | .inl _ => id | .inr _ => f)
  simp only [run_rename] at this
  refine Eq.trans ?_ (this.trans (congrArg _ (funext fun h => ?_))) <;>
    refine congrArg (PMF.map Prod.fst) (congrFun (congrArg (fun O => D.run O) (funext₂ fun q u => ?_)) _)
  · cases q; exacts [(PMF.map_id _).symm, rfl]
  · cases q <;> simp [realWith, fixed, PMF.pure_map]

theorem idealWorld_eager (S : Simulator M X Y) (D : Prog (M ⊕ M) (Answer M X Y) α) :
    (D.run (idealWorld S) (S.init, fun _ => none)).map Prod.fst
      = (PMF.uniformOfFintype (M → Y)).bind fun F => (D.run (idealWith S F) S.init).map Prod.fst := by
  let g : (q : M ⊕ M) → S.State → Prog M (fun _ => Y) (Answer M X Y q × S.State) := fun
    | .inl m, s => S.step m s
    | .inr m, s => .ask m fun y => .ret (y, s)
  have := congrArg (PMF.map Prod.fst) (randomOracle_eager (D.via g S.init))
  simp only [run_via, PMF.map_comp, PMF.map_bind] at this
  refine Eq.trans ?_ (this.trans (congrArg _ (funext fun F => ?_)))
  · refine congrArg (PMF.map Prod.fst) (congrFun (congrArg (fun O => D.run O) (funext₂ fun q u => ?_)) _)
    cases q with
    | inl m => rfl
    | inr m => simp only [g, idealWorld, Prog.run, PMF.map_bind, PMF.pure_map]; rfl
  · refine out_state (idealWith S F) _ (fun s => (s, ())) (fun q s => ?_) D S.init
    cases q with
    | inl m => simp only [g, idealWith, PMF.map_comp]; rfl
    | inr m => simp [g, idealWith, Prog.run, fixed, PMF.pure_map]

/-- The advantage is the difference of the probabilities of true with a uniform function h and with a
uniform function F. -/
theorem advantage_eager (f : X → Y) (S : Simulator M X Y) (D : Distinguisher M X Y) :
    advantage f S D = |(∑ h : M → X, D.accept (realWith f h) ()) / Fintype.card (M → X)
      - (∑ F : M → Y, D.accept (idealWith S F) S.init) / Fintype.card (M → Y)| := by
  rw [advantage, Prog.accept, Prog.accept, realWorld_eager, idealWorld_eager]
  exact congrArg₂ (|· - ·|) (pr_bind_uniform _) (pr_bind_uniform _)

end HashToGroup.Game
