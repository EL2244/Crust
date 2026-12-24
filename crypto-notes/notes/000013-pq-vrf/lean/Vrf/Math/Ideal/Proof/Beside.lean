import Vrf.Math.Ideal.Proof.Rules
import Common.Tools.OracleTable
/-! # A random table drawn as it is read, and one world beside another -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {A B α : Type}

section Table
variable [Fintype A] [Fintype B] [Nonempty B]
/-- One value of a uniform table may be drawn apart. -/
theorem mean_unif_update (a : A) (g : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) g = mean (unif B) fun b => mean (unif (A → B)) fun f => g (update f a b) := by
  have e : Involutive fun u : B × (A → B) => (u.2 a, update u.2 a u.1) := fun u => by simp
  have := mean_unif_equiv e.toPerm fun u => g u.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (mean_const _ _).symm.trans this.symm
variable (A B)
/-- The random table, drawn as it is read: the record is the table of `Env.random`. -/
@[reducible] def Lazy.table : Lazy (World.table A B) where
  τ := A → Option B
  start := .pure fun _ => none
  upd a b T := update T a (some b)
  ans a T := (T a).elim (unif B) .pure
  post T := (World.table A B).μ.map fun f a => (T a).getD (f a)
  Ok _ := True
  ok_start _ _ := trivial
  post_start := by rw [PMF.pure_bind]; exact PMF.map_id _
  ok_upd _ _ _ _ _ := trivial
  step a T _ φ := by
    simp only [mean_map, id]
    rcases h : T a with _ | v
    · rw [Option.elim_none, mean_unif_update a]
      refine mean_congr _ fun b _ => mean_congr _ fun f _ => ?_
      simp only [Option.getD_none, update_self]
      congr 1; funext x
      by_cases hx : x = a
      · subst hx; simp [h]
      · simp [update_of_ne hx]
    · simp only [Option.elim_some, mean_pure, Option.getD_some]
      rw [← h, update_eq_self]
theorem table_lazy : (Lazy.table A B).lazy = (Env.random fun _ : A => unif B).answer := by
  funext a T
  simp only [Lazy.lazy, Env.random]
  rcases h : T a with _ | v
  · rfl
  · simp only [Option.elim_some, PMF.pure_map]
    rw [← h, update_eq_self]
end Table

section Prod
variable {W W' : World}
/-- Passes calls of the first world on and answers the second from its tables. -/
def leftOf (W W' : World) (ω' : W'.Ω) : (z : W.Z ⊕ W'.Z) → Prog W.Z W.R (Two W.R W'.R z)
  | .inl z => call z | .inr z => pure (W'.g ω' z)
/-- Passes calls of the second world on and answers the first from its tables. -/
def rightOf (W W' : World) (ω : W.Ω) : (z : W.Z ⊕ W'.Z) → Prog W'.Z W'.R (Two W.R W'.R z)
  | .inl z => pure (W.g ω z) | .inr z => call z
theorem fixed_leftOf (ω : W.Ω) (ω' : W'.Ω) (p : Prog (W.Z ⊕ W'.Z) (Two W.R W'.R) α) :
    fixed ((W.prod W').g (ω, ω')) p = fixed (W.g ω) (p.via (leftOf W W' ω')) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with z | z <;> exact ih _
theorem fixed_rightOf (ω : W.Ω) (ω' : W'.Ω) (p : Prog (W.Z ⊕ W'.Z) (Two W.R W'.R) α) :
    fixed ((W.prod W').g (ω, ω')) p = fixed (W'.g ω') (p.via (rightOf W W' ω)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => rcases x with z | z <;> exact ih _
theorem mean_prod (g : W.Ω × W'.Ω → ℝ≥0∞) :
    mean (W.prod W').μ g = mean W.μ fun ω => mean W'.μ fun ω' => g (ω, ω') := by
  simp only [mean_bind', mean_pure']
theorem mean_prod' (g : W.Ω × W'.Ω → ℝ≥0∞) :
    mean (W.prod W').μ g = mean W'.μ fun ω' => mean W.μ fun ω => g (ω, ω') := (mean_prod g).trans (mean_comm _ _ _)

/-- Beside any independent world: fix its tables, and draw those of `W` as they are read. -/
theorem Lazy.mean_fixed_left (L : Lazy W) (p : W'.Ω → Prog (W.Z ⊕ W'.Z) (Two W.R W'.R) α)
    (φ : α → W.Ω × W'.Ω → ℝ≥0∞) :
    mean (W.prod W').μ (fun ω => mean (fixed ((W.prod W').g ω) (p ω.2)) (φ · ω)) = mean W'.μ fun ω' =>
      mean L.start fun t => mean (lawWith L.lazy ((p ω').via (leftOf W W' ω')) t) fun r =>
        mean (L.post r.2) fun ω => φ r.1 (ω, ω') := by
  rw [mean_prod']
  refine mean_congr _ fun ω' _ => ?_
  refine .trans (mean_congr _ fun ω _ => ?_) (L.mean_fixed _ fun a ω => φ a (ω, ω'))
  rw [← fixed_leftOf]
end Prod

section Fixed
variable {Z Q σ β : Type} {V : Z → Type} {R : Q → Type} (g : (z : Z) → V z)
theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p.bind f) = (fixed g p).bind fun b => fixed g (f b) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun b => fixed g (f b)).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask x k ih => exact ih _
theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_bind g p _
/-- A program served by a host on fixed tables, as a run under one host. -/
theorem fixed_serve (k : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) :
    fixed g (p.serve k s) = lawWith (fun x s => fixed g (k x s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x k ih => exact (fixed_bind g _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
end Fixed
end Vrf.Ideal
