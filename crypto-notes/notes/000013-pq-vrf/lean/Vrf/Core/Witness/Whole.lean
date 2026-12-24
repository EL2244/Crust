import Vrf.Core.Proof.PinsIdeal
/-! # Finite tables drawn whole, planted and mixed -/
noncomputable section
namespace Vrf.Core.Table
open Classical Common Function Pins
open scoped ENNReal
variable {Q Z Z' X C Y σ α : Type} {R : Q → Type} {V : Z → Type}

/-- Each cell of the table `π` may be drawn anew from `ν`. -/
def Redraw (ν : (z : Z) → PMF (V z)) (π : PMF ((z : Z) → V z)) : Prop :=
  ∀ z F, mean π F = mean (ν z) fun v => mean π fun g => F (update g z v)
def lay (T : Tab V) (g : (z : Z) → V z) (z : Z) : V z := (T z).getD (g z)
theorem lay_update {T : Tab V} {z} (h : T z = none) (g v) : lay T (update g z v) = lay (update T z (some v)) g := by
  funext y; by_cases e : y = z
  · subst e; simp [lay, h]
  · simp [lay, update_of_ne e]
variable {ν : (z : Z) → PMF (V z)} {π : PMF ((z : Z) → V z)}
theorem keeps_whole (r : Redraw ν π) (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog (Q ⊕ Z) (Two R V) α) (T s φ) :
    mean (lawWith h (Prod.fst <$> p.serve (keeps ν) T) s) φ = mean π fun g => mean (lawWith h (p.via (fixer (lay T g))) s) φ := by
  induction p generalizing T s with
  | ret a => exact (mean_const _ _).symm
  | draw l k ih => exact (mean_bind ..).trans (((mean_congr _ fun b _ => ih b T s).trans (mean_comm ..)).trans
      (mean_congr _ fun g _ => (mean_bind ..).symm))
  | ask x k ih =>
    rcases x with x | z
    · exact (mean_bind ..).trans (((mean_congr _ fun b _ => ih b.1 T b.2).trans (mean_comm ..)).trans
        (mean_congr _ fun g _ => (mean_bind ..).symm))
    · have e (g) : (Prog.ask (.inr z) k).via (fixer g) = (k (g z)).via (fixer g) := rfl
      simp only [e, Prog.serve, keeps]
      cases hT : T z with
      | some v => simp only [lay, hT]; exact ih v T s
      | none =>
        rw [r z]
        refine (mean_bind ..).trans (mean_congr _ fun v _ => (ih v _ s).trans (mean_congr _ fun g _ => ?_))
        rw [lay_update hT]; simp [lay]
theorem lazy_whole (r : Redraw ν π) (p : Prog Z V α) (T φ) : mean (lazy ν p T) φ = mean π fun g => mean (fixed (lay T g) p) φ := by
  induction p generalizing T with
  | ret a => exact (mean_const _ _).symm
  | draw l k ih => simp only [lazy, fixed, mean_bind, ih]; exact mean_comm ..
  | ask z k ih =>
    simp only [lazy, fixed]
    cases hT : T z with
    | some v => simp only [lay, hT]; exact ih v T
    | none =>
      rw [r z]
      refine (mean_bind ..).trans (mean_congr _ fun v _ => (ih v _).trans (mean_congr _ fun g _ => ?_))
      rw [lay_update hT]; simp [lay]
theorem random_whole (r : Redraw ν π) (p : Prog Z V Prop) : (Env.random ν).law p True = mean π fun g => fixed g p True := by
  simp only [Env.law_random, ← mean_ind_true, lazy_whole r]; rfl
theorem fixed_aside (r : Redraw ν π) (g₀ : (x : Q) → R x) (p : Prog (Q ⊕ Z) (Two R V) Prop) :
    fixed g₀ (aside ν p) True = mean π fun g => fixed g₀ (p.via (fixer g)) True := by
  simp only [fixed_eq_lawWith, ← mean_ind_true, mean_map]; exact keeps_whole r _ p _ _ _

/-- An involution on pairs keeps the first part uniform. -/
theorem swap_mean {A B : Type} {_ : Fintype A} [Nonempty A] {_ : Fintype B} [Nonempty B] (f : A × B → A × B) (h : Involutive f)
    (F : A → ℝ≥0∞) : mean (unif A) F = mean (unif A) fun a => mean (unif B) fun b => F (f (a, b)).1 := by
  rw [← mean_unif_prod fun u => F (f u).1, show (fun u => F (f u).1) = fun u => (F ∘ Prod.fst) (h.toPerm f u) from rfl,
    mean_unif_equiv, mean_unif_prod]
  simp
variable [Nonempty C] [Nonempty Y]
theorem plant {_ : Fintype (Z → C)} {_ : Fintype (X → C)} {e : X → Z} (he : Injective e) (F : (Z → C) → ℝ≥0∞) :
    mean (unif (Z → C)) F = mean (unif (X → C)) fun c => mean (unif (Z → C)) fun g => F (extend e c g) := by
  rw [mean_comm]
  refine swap_mean (fun u => (extend e u.2 u.1, u.1 ∘ e)) (fun u => Prod.ext (funext fun z => ?_) (funext fun x => he.extend_apply ..)) F
  by_cases h : ∃ x, e x = z
  · obtain ⟨x, rfl⟩ := h; exact he.extend_apply ..
  · simp only [extend_apply' _ _ _ h]
def merge (O : X → Prop) (t s : X → C) (x : X) : C := if O x then t x else s x
theorem mix {_ : Fintype (X → C)} (O : X → Prop) (F : (X → C) → ℝ≥0∞) :
    mean (unif (X → C)) F = mean (unif (X → C)) fun t => mean (unif (X → C)) fun s => F (merge O t s) :=
  swap_mean (fun u => (merge O u.1 u.2, merge O u.2 u.1)) (fun u => Prod.ext (funext fun x => by simp only [merge]; split_ifs <;> rfl)
    (funext fun x => by simp only [merge]; split_ifs <;> rfl)) F
theorem redraw {_ : Fintype C} {_ : Fintype (Z → C)} (z : Z) (F : (Z → C) → ℝ≥0∞) :
    mean (unif (Z → C)) F = mean (unif C) fun v => mean (unif (Z → C)) fun g => F (update g z v) := by
  rw [mean_comm]
  exact swap_mean (fun u => (update u.1 z u.2, u.1 z)) (fun u => by simp) F
def join (g : Z → C) (g' : Z' → Y) : (z : Z ⊕ Z') → Two (fun _ => C) (fun _ => Y) z | .inl z => g z | .inr z => g' z
theorem redraw_join {_ : Fintype C} {_ : Fintype Y} {_ : Fintype (Z → C)} {_ : Fintype (Z' → Y)}
    {ν : (z : Z ⊕ Z') → PMF (Two (fun _ => C) (fun _ => Y) z)} (h : ∀ z, ν (.inl z) = unif C) (h' : ∀ z, ν (.inr z) = unif Y) :
    Redraw ν ((unif (Z → C)).bind fun g => (unif (Z' → Y)).map (join g)) := by
  rintro (z | z) F <;> simp only [mean_bind, mean_map, h, h']
  · rw [redraw z]
    refine mean_congr _ fun v _ => mean_congr _ fun g _ => mean_congr _ fun g' _ => congrArg F (funext ?_)
    rintro (y | y)
    · by_cases e : y = z
      · subst e; simp [join]
      · simp [join, update_of_ne e, update_of_ne fun u => e (Sum.inl.inj u)]
    · simp [join]
  · rw [mean_comm (unif Y)]
    refine mean_congr _ fun g _ => ?_
    rw [redraw z]
    refine mean_congr _ fun v _ => mean_congr _ fun g' _ => congrArg F (funext ?_)
    rintro (y | y)
    · simp [join]
    · by_cases e : y = z
      · subst e; simp [join]
      · simp [join, update_of_ne e, update_of_ne fun u => e (Sum.inr.inj u)]
end Vrf.Core.Table
