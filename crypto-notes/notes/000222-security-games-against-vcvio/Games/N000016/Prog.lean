import Spec.Game
import Games.Layer.Eager
import Games.Layer.Guess
import Games.Layer.Monad
/-! The programs of note 000016 are those of note 000005 under other names, and its two worlds are programs over one random oracle. -/
open Sylvanite HashToGroup.Game
namespace Games.N000016
variable {Q α σ : Type} {R : Q → Type}

def up : Prog Q R α → Comp Q R α
  | .ret a => .pure a
  | .ask q k => .query q fun r => up (k r)
  | .rand p k => .sample p fun b => up (k b)

def down : Comp Q R α → Prog Q R α
  | .pure a => .ret a
  | .query q k => .ask q fun r => down (k r)
  | .sample p k => .rand p fun b => down (k b)

@[simp] theorem down_up (p : Prog Q R α) : down (up p) = p := by induction p <;> simp_all [up, down]
@[simp] theorem up_down (c : Comp Q R α) : up (down c) = c := by induction c <;> simp_all [up, down]

/-- The two types are isomorphic. -/
theorem up_bijective : Function.Bijective (up : Prog Q R α → _) := (Equiv.mk up down down_up up_down).bijective

/-- `run` is kept. -/
theorem run_eq (O : Oracle Q R σ) (p : Prog Q R α) (s : σ) : p.run O s = (up p).run O s := by
  induction p generalizing s <;> simp_all [up, Prog.run, Comp.run]

/-- `Asks` is the bound on all queries. -/
theorem asks_iff (p : Prog Q R α) (n : ℕ) : p.Asks n ↔ (up p).QBound n := by
  induction p generalizing n with
  | ret a => exact ⟨fun _ => .pure _ _, fun _ => by cases n <;> trivial⟩
  | ask q k ih => cases n <;> simp [up, Prog.Asks, Comp.QBound, cost_query, ih]
  | rand p k ih => cases n <;> simp [up, Prog.Asks, Comp.QBound, cost_sample, ih]

variable {M X Y : Type} [DecidableEq M] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- One question to the random oracle: the same answer and the same table. -/
theorem oracle_eq (m : M) (L : Log M fun _ => X) :
    randomOracle m L.get = (ro (unif _) m L).map (Prod.map id Log.get) := by
  unfold randomOracle ro
  cases h : L.get m with
  | some x => simp [PMF.pure_map]
  | none =>
    simp only [PMF.map_comp]
    congr 1; funext x
    refine Prod.ext rfl (funext fun m' => ?_)
    by_cases e : m' = m
    · subst e; simp [Log.get]
    · exact (Function.update_of_ne e _ _).trans (List.dlookup_cons_ne L ⟨m, x⟩ e).symm

/-- A whole program, from the empty table. -/
theorem rom_eq (c : Comp M (fun _ => X) α) : (c.run randomOracle fun _ => none).map Prod.fst = rom (unif _) c := by
  have := run_map Log.get (ro (unif fun _ : M => X)) randomOracle (fun m L => (oracle_eq m L).symm) c []
  exact (congrArg (PMF.map Prod.fst) this).symm.trans (PMF.map_comp ..)

/-- Both interfaces of the real world, from the oracle. -/
def real (f : X → Y) : ∀ q, Comp M (fun _ => X) (Answer M X Y q)
  | .inl m => .query m .pure
  | .inr m => .query m fun x => .pure (f x)

/-- Both interfaces of the ideal world, from the oracle. -/
def ideal (S : Simulator M X Y) : ∀ q, S.State → Comp M (fun _ => Y) (Answer M X Y q × S.State)
  | .inl m, s => up (S.step m s)
  | .inr m, s => .query m fun y => .pure (y, s)

/-- In the real world, acceptance is that of one program in the random oracle model. -/
theorem real_eq (f : X → Y) (D : Distinguisher M X Y) :
    D.accept (realWorld f) (fun _ => none) = (rom (unif _) ((up D).subst (real f)) true).toReal := by
  rw [← rom_eq, run_subst, Prog.accept, run_eq]
  congr 4; funext q T
  rcases q with m | m
  · exact (PMF.bind_pure _).symm
  · rfl

/-- So it is in the ideal world. -/
theorem ideal_eq (S : Simulator M X Y) (D : Distinguisher M X Y) :
    D.accept (idealWorld S) (S.init, fun _ => none) =
      ((rom (unif _) ((up D).sim (ideal S) S.init)).map Prod.fst true).toReal := by
  rw [← rom_eq, run_sim, Prog.accept, run_eq, PMF.map_comp, PMF.map_comp]
  congr 4; funext q ⟨s, T⟩
  rcases q with m | m
  · exact congrArg (PMF.map _) (run_eq ..)
  · simp [idealWorld, ideal, Comp.run, PMF.map_bind, PMF.pure_map]; rfl

/-- The answers of a function h and of f after h. -/
def both (f : X → Y) (h : M → X) : ∀ q, Answer M X Y q
  | .inl m => h m
  | .inr m => f (h m)

/-- With finitely many messages, the real world is a uniform function h drawn at the start, and f after h. -/
theorem real_eager [Fintype M] (f : X → Y) (D : Distinguisher M X Y) :
    D.accept (realWorld f) (fun _ => none) =
      (((PMF.uniformOfFintype (M → X)).bind fun h => (up D).eval (both f h)) true).toReal := by
  rw [real_eq, rom_eager]
  congr 3; funext h
  exact eval_subst _ _ _ (fun q => by cases q <;> rfl) _

/-- With finitely many messages, the ideal world is a uniform function F drawn at the start, which the simulator asks. -/
theorem ideal_eager [Fintype M] (S : Simulator M X Y) (D : Distinguisher M X Y) :
    D.accept (idealWorld S) (S.init, fun _ => none) =
      (((PMF.uniformOfFintype (M → Y)).bind fun F => (((up D).sim (ideal S) S.init).eval F).map Prod.fst) true).toReal := by
  rw [ideal_eq, rom_eager, PMF.map_bind]

/-- A distinguisher without coins and within the same budget does as well. -/
theorem exists_det (f : X → Y) (S : Simulator M X Y) (D : Distinguisher M X Y) :
    ∃ d, Fix (up D) d ∧ advantage f S D ≤ advantage f S (down (dice d)) := by
  let σ := (M → Option X) × S.State × (M → Option Y)
  let h : Bool → ∀ q, σ → PMF (Answer M X Y q × σ) := fun b q u =>
    if b then (realWorld f q u.1).map fun o => (o.1, o.2, u.2) else (idealWorld S q u.2).map fun o => (o.1, u.1, o.2)
  let s : σ := (fun _ => none, S.init, fun _ => none)
  have e (c : Comp (M ⊕ M) (Answer M X Y) Bool) : advantage f S (down c) =
      (adv (guess (fun _ => ()) h (fun _ => s) (fun _ => c) (.pure true))
        (guess (fun _ => ()) h (fun _ => s) (fun _ => c) (.pure false))).toReal := by
    have a := run_map Prod.fst (h true) (realWorld f) (fun q u => by
      simp only [h, if_true, PMF.map_comp]; exact PMF.map_id _) c s
    have b := run_map Prod.snd (h false) (idealWorld S) (fun q u => by
      simp only [h, Bool.false_eq_true, if_false, PMF.map_comp]; exact PMF.map_id _) c s
    simp only [adv_toReal, advantage, Prog.accept, run_eq, up_down, guess, PMF.pure_bind]
    rw [← a, ← b, PMF.map_comp, PMF.map_comp]; rfl
  obtain ⟨d, hd, le⟩ := exists_fix_adv (fun _ => ()) h (fun _ => s) (fun _ => up D) (.pure true) (.pure false)
  refine ⟨d (), hd (), ?_⟩
  rw [← down_up D, e, e]
  exact ENNReal.toReal_mono (adv_ne_top _ _) le

end Games.N000016
