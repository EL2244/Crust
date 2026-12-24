import PRFDepth.Constructions.Tree
import PRFDepth.Constructions.Reductions
/-! # The generator that outputs all the leaves of the tree -/
noncomputable section
namespace PRFDepth
open Complexity Cryptography Shared Filter

/-- Strings of one length, written one after another. -/
def concat {a b : ℕ} : (Fin a → Str b) ≃ Str (a * b) :=
  (Equiv.curry ..).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

@[ptime] theorem ptime_concat {α : Type} {e : α → Tree} {p k : α → ℕ} {ys : ∀ a, Fin (p a) → Str (k a)} (hp : PTime e p)
    (hk : PTime e k) (h : PTime e ys) : PTime e fun a => concat (ys a) :=
  PTime.congr (f := fun a (i : Fin (p a * k a)) => ys a i.divNat i.modNat) (by ptime) fun _ => rfl

variable (σ : ℕ) [NeZero σ] {r : ℕ → ℕ}

/-- The path to the leaf with a given number. -/
def pathTo {r : ℕ} (leaf : Fin (σ ^ r)) : ℕ → Fin σ := orZero ((numbering (D := Fin r → Fin σ) (by simp)).symm leaf)

theorem pathTo_injective (r : ℕ) : Function.Injective fun leaf : Fin (σ ^ r) => nodeAt r (pathTo σ leaf) := fun _ _ same =>
  (numbering (D := Fin r → Fin σ) (by simp)).symm.injective
    (funext fun i => by simpa [nodeAt, pathTo, orZero] using congrFun same i)

@[ptime] theorem ptime_pathTo {α : Type} {e : α → Tree} {r i : α → ℕ} {leaf : ∀ a, Fin (σ ^ r a)} (hr : PTime e r)
    (leaves : PTime e fun a => σ ^ r a) (h : PTime e leaf) (hi : PTime e i) : PTime e fun a => pathTo σ (leaf a) (i a) :=
  .orZero (.const 0) (ptime_numbering_symm (.pi (.fin hr) (.const _) (by simpa using leaves.pbound)) h) hi

/-- All the leaves of a tree of arity `σ` and depth `r n`. -/
abbrev allLeaves (r : ℕ → ℕ) : Construction fun k => σ * k :=
  .generator (fun n => σ ^ r n * n) fun n f seed => concat fun leaf => walk (f.at n) (pathTo σ leaf) 0 (r n) seed

theorem allLeaves_within : (allLeaves σ r).Within r (fun n => σ ^ r n) fun n => n := fun n seed _ =>
  ((InRounds.parallel fun leaf => inRounds_walk (m := (σ * ·)) (pathTo σ leaf) 0 (r n) seed).map concat).mono le_rfl
    (mul_one _).le fun _ => id

/-- The machine walks down to all the leaves side by side. -/
theorem allLeaves_runsInPolyTime (hr : PolyTime r) (leaves : PolyTime fun n => σ ^ r n) : (allLeaves σ r).RunsInPolyTime r := by
  have leaves' : PTime enc fun x : Σ n, Str n × Unit => σ ^ r x.1 := leaves.call PTime.self.sigmaFst
  have hr' : PTime enc fun x : Σ n, Str n × Unit => r x.1 := hr.call PTime.self.sigmaFst
  refine Construction.runsInPolyTime_of_states (fun x => Fin (σ ^ r x.1) → Str x.1) (fun x _ => x.2.1)
    (fun _ s => List.ofFn fun leaf => ⟨_, s leaf⟩)
    (fun _ s round leaf => block _ (round.1.getD leaf ⟨_, s leaf⟩).2 (pathTo σ leaf round.2))
    (fun _ s => ⟨_, concat s⟩) (fun ⟨n, seed, _⟩ f => congrArg (Sigma.mk _) (congrArg concat (funext fun leaf => ?correct)))
    hr ?_ ?_ ?_ ?_ ?_
  case correct =>
    rw [walk, ← List.range_eq_range']
    refine (List.foldl_hom (fun s : Fin (σ ^ r n) → Str n => s leaf) fun s i => ?_).symm
    exact congrArg (fun y : Point => block n y.2 (pathTo σ leaf i)) (a₁ := f.answer ⟨n, s leaf⟩) (by simp)
  all_goals dsimp only; ptime

/-- A distinguisher for this generator is an adversary that asks for every leaf. -/
theorem allLeaves_isPRG {advice : ℕ → Tree} (hk : PTime advice fun k => k) (hr : PTime advice r)
    (leaves : PTime advice fun k => σ ^ r k) (c : ℕ) : (allLeaves σ r).prgGame.ReducesWith advice c := by
  replace hk := (allLeaves σ r).prgGame.inWorlds hk
  replace hr := (allLeaves σ r).prgGame.inWorlds hr
  replace leaves := (allLeaves σ r).prgGame.inWorlds leaves
  let A (a : (allLeaves σ r).prgGame.World × ℕ) (ys : List (Str a.2)) : Fin (σ ^ r a.2) × Bool :=
    (Fin.ofNat _ ys.length, a.1.adversary a.2 ((), concat fun leaf => ys.getD leaf 0))
  have tree := Exploits.tree (G := (allLeaves σ r).prgGame) (w := fun a => a.1) A (fun _ => pathTo σ) (fun _ => le_rfl) hk
    (by ptime) leaves (.const σ) hr (by refine .pair (PTime.oTime ?_) (otime_adversary ?_ ?_) <;> ptime) (by ptime)
  refine tree.reducesWith .zero (.of_forall fun n w => le_of_eq ?_)
  have verdict (F) : interact (A (w, n)) F (σ ^ r n) [] = w.adversary n ((), concat F) := by
    rw [interact_of_fixed id fun _ h => Fin.ext (Nat.mod_eq_of_lt h)]
    simp [A]
  simp only [verdict, add_zero]
  rw [gap_without_public_string, law_restrict (pathTo_injective σ (r n)), ← law_bijective concat.bijective]
  rfl

end PRFDepth
