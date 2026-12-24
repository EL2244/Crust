import SixRounds.Six.Time.Search
import Shared.Complexity.PolyTime.Search.Elimination

/-!
# The simulator for six rounds runs in polynomial time

This is the time bound of Lemma 11.6(c). The tactic `ptime` follows the text of `Six.Simulator` one definition at a time, and
each loop needs a bound on the size of its state. `Time.Tables` and `Time.Search` treat the attempts and the checks. This
file supplies Gaussian elimination, and treats the ordering and the solving of the equations.
-/

noncomputable section
namespace SixRounds.Six
open Cryptography Complexity

/-- The solution that Gaussian elimination finds. -/
def eliminate {M : ℕ} (system : LinearSystem M) : Fin M → F2 :=
  (genInverse (Matrix.of fun (i : Fin system.length) v => (system.get i).1 v)).mulVec fun i => (system.get i).2

theorem isSolver_eliminate {M : ℕ} : IsSolver (eliminate (M := M)) := by
  intro system ℓ solves r hr
  obtain ⟨i, rfl⟩ := List.get_of_mem hr
  exact congrFun (mulVec_genInverse (Matrix.of fun (i : Fin system.length) v => (system.get i).1 v)
    (b := fun i => (system.get i).2) ⟨ℓ, funext fun i => solves _ (List.get_mem _ _)⟩) i

/-- The change of the variables that Gaussian elimination proposes for moving the far side of `e`. -/
def proposal {K W : Type} [DecidableEq K] [DecidableEq W] {M : ℕ} (es : List (Equation K (Formal W M)))
    (e : Equation K (Formal W M)) (a b : F2) : Fin M → F2 := eliminate (movingOnly e (others e es) a b)

/-- That change moves no other side. -/
def Works {K W : Type} [DecidableEq K] [DecidableEq W] {M : ℕ} (es : List (Equation K (Formal W M)))
    (e : Equation K (Formal W M)) (a b : F2) : Prop := Solves (proposal es e a b) (movingOnly e (others e es) a b)
deriving Decidable

section
universe u
variable {α : Type u} {e : α → Tree} {K W : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (W a)] {M : α → ℕ} {j : α → ℕ}

@[ptime] theorem ptime_eliminate {system : ∀ a, LinearSystem (M a)} (hM : PTime e M) (h : PTime e system) :
    PTime e fun a => eliminate (system a) := by
  unfold eliminate
  ptime

@[ptime] theorem pdec_solves {system : ∀ a, LinearSystem (M a)} {ℓ : ∀ a, Fin (M a) → F2} (hM : PTime e M) (hℓ : PTime e ℓ)
    (h : PTime e system) : PDec e fun a => Solves (ℓ a) (system a) := by
  unfold Solves
  ptime

@[ptime] theorem ptime_movingOnly {c : ∀ a, Equation (K a) (Formal (W a) (M a))}
    {rest : ∀ a, List (Equation (K a) (Formal (W a) (M a)))} {x y : α → F2} (hc : PTime e c) (h : PTime e rest)
    (hx : PTime e x) (hy : PTime e y) : PTime e fun a => movingOnly (c a) (rest a) (x a) (y a) := by
  unfold movingOnly
  ptime

section
variable [∀ a, DecidableEq (K a)] [∀ a, DecidableEq (W a)]

@[ptime] theorem ptime_others {c : ∀ a, Equation (K a) (W a)} {es : ∀ a, List (Equation (K a) (W a))} (hc : PTime e c)
    (h : PTime e es) : PTime e fun a => others (c a) (es a) := by
  unfold others Prod.swap
  ptime

section
variable {c : ∀ a, Equation (K a) (Formal (W a) (M a))} {es : ∀ a, List (Equation (K a) (Formal (W a) (M a)))} {x y : F2}

theorem ptime_proposal (hM : PTime e M) (h : PTime e es) (hc : PTime e c) : PTime e fun a => proposal (es a) (c a) x y :=
  ptime_eliminate hM (ptime_movingOnly hc (ptime_others hc h) (.const x) (.const y))

theorem pdec_works (hM : PTime e M) (h : PTime e es) (hc : PTime e c) : PDec e fun a => Works (es a) (c a) x y :=
  pdec_solves hM (ptime_proposal hM h hc) (ptime_movingOnly hc (ptime_others hc h) (.const x) (.const y))

theorem ptime_firstWaiting (hM : PTime e M) (h : PTime e es) : PTime e fun a =>
    ((es a).find? fun c => Works (es a) c 1 0 ∧ Works (es a) c 0 1).map fun c =>
      (c, proposal (es a) c 1 0, proposal (es a) c 0 1) := by
  ptime [ptime_proposal, pdec_works]

end

/-- The loop that sets chains aside takes polynomial time, since its list of equations only shrinks. -/
@[ptime] theorem ptime_schedule {es : ∀ a, List (Equation (K a) (Formal (W a) (M a)))} (hM : PTime e M) (hj : PTime e j)
    (h : PTime e es) : PTime e fun a => schedule eliminate (j a) (es a) := by
  -- One turn of the loop sets aside `first es`, and leaves `rest es`.
  obtain ⟨first, hfirst, unroll⟩ : ∃ first : ∀ a, List (Equation (K a) (Formal (W a) (M a))) → Option (Waiting (K a) (W a) (M a)),
      PTime (ext e fun a => List (Equation (K a) (Formal (W a) (M a)))) (fun p => first p.1 p.2) ∧
      ∀ a m es, schedule eliminate (m + 1) es = (first a es).elim [] fun w => w :: schedule eliminate m (others w.1 es) := by
    refine ⟨fun a es => (es.find? fun c => Works es c 1 0 ∧ Works es c 0 1).map fun c =>
      (c, proposal es c 1 0, proposal es c 0 1), ptime_firstWaiting hM.weaken .var, fun a m es => ?_⟩
    rw [schedule]
    dsimp only
    split <;> rename_i found <;> rw [show (es.find? fun c => Works es c 1 0 ∧ Works es c 0 1) = _ from found] <;> rfl
  let rest (a es) := (first a es).elim es fun w => others w.1 es
  have left : PTime (ext e fun _ => ℕ) fun p => (rest p.1)^[p.2] (es p.1) := by
    refine .iterate_of_invariant (smallIf_sublist h.weaken) (fun p i _ => ?_) (by simp only [rest]; ptime) .var h.weaken
    refine Function.Iterate.rec (List.Sublist · (es p.1)) (.refl _) (fun s sub => ?_) i
    simp only [rest]
    cases first p.1 s
    exacts [sub, List.filter_sublist.trans sub]
  refine (PTime.filterMap (f := fun a i => first a ((rest a)^[i] (es a))) hj.range
    (PTime.substAlong (f := first) hfirst Sigma.fst ptree_ext left)).congr fun a => ?_
  generalize es a = s
  induction j a generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [unroll]
    cases found : first a s with
    | none => simp [Function.iterate_fixed (show rest a s = s by simp [rest, found]), found]
    | some w =>
      have : rest a s = others w.1 s := by simp [rest, found]
      rw [List.range_succ_eq_map, List.filterMap_cons_some (f := fun i => first a ((rest a)^[i] s)) (a := 0) found,
        List.filterMap_map, Option.elim_some, ih, ← this]
      rfl

end

variable [∀ a, AddCommGroup (W a)] [∀ a, Module F2 (W a)]

@[ptime] theorem ptime_eval {ω : ∀ a, Fin (M a) → W a} {f : ∀ a, Formal (W a) (M a)} (hW : PAdd e W) (hM : PTime e M)
    (hω : PTime e ω) (hf : PTime e f) : PTime e fun a => (f a).eval (ω a) := by
  unfold Formal.eval
  ptime

variable {ω : ∀ a, Fin (M a) → W a} (bK : Bounded e K) (bW : Bounded e W) (hW : PAdd e W) (hM : PTime e M)
include bK bW hW hM

@[ptime] theorem pquery_solve {ws : ∀ a, List (Waiting (K a) (W a) (M a))} (hω : PTime e ω) (h : PTime e ws) :
    PQuery e fun a => solve (ω a) (ws a) :=
  PQuery.listRec (A := fun a => solve (ω a))
    (fun _ w ω => .ask (w.1.1.map (Formal.eval ω)).query fun y => .ret (correct w ω ((w.1.1.map (Formal.eval ω)).opposite y)))
    (fun _ _ _ => rfl) h (.ret hω) (by unfold correct Side.map; ptime) (by ptime) (by ptime)

@[ptime] theorem pquery_respond [∀ a, DecidableEq (K a)] [∀ a, DecidableEq (W a)] {T : ∀ a, Table (K a) (W a)}
    {z : ∀ a, Point (K a) (W a)} (hT : PTime e T) (hz : PTime e z) (hω : PTime e ω) :
    PQuery e fun a => respond eliminate (T a) (z a) (ω a) := by
  unfold respond mapTable Point.map Point.input
  ptime

end

/-- **The simulator runs in polynomial time,** for any polynomial bound `M` on its table. -/
theorem simulator_runsInPolyTime {M : Params → ℕ} (hM : PTime enc M) :
    RunsInPolyTime fun p : Params => simulator (Str p.κ) (Str p.n) (eliminate (M := M p)) p.q := by
  refine runsInPolyTime_of_step (d := fun _ => 0) (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
    (fun p _ s => s.1.length ≤ M p ∧ s.2.length ≤ p.q) (fun p s hs => ?_) (fun p _ s z f h => ?_)
    (bounded_of_smallIf ((SmallIf.length_le (by ptime) (by ptime)).prod (.length_le (by ptime) (by ptime))))
  · obtain ⟨ρ, rfl⟩ := mem_support_law.1 hs
    simp
  · simp only [respond, QueryAlg.run_bind, QueryAlg.run_ret, mapTable, List.length_map, List.length_tail]
    exact ⟨attempt_fits le_rfl h.1 _ _, (Nat.sub_le _ _).trans h.2⟩

end SixRounds.Six
