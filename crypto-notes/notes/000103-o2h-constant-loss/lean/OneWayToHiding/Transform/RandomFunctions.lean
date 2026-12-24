import Shared.Probability.Basic

/-! # Three ways to draw a random function

One value may be drawn first. Some values may be taken from another random function. And the function may be drawn as a
function with only good values, which is then spoilt in independent places. -/

noncomputable section
namespace OneWayToHiding.RandomFunctions
open Function
variable {X Y C : Type}

/-- For rewriting: draw from `ν` as early as possible. -/
theorem ex_outward (ν : Law Y) {X : Type} (μ : Law X) (f : X → Y → ℝ) :
    (μ.ex fun x => ν.ex fun y => f x y) = ν.ex fun y => μ.ex fun x => f x y := μ.ex_comm ν f

/-- For rewriting: draw from `μ` as late as possible. -/
theorem ex_inward (μ : Law X) {Y : Type} (ν : Law Y) (f : X → Y → ℝ) :
    (μ.ex fun x => ν.ex fun y => f x y) = ν.ex fun y => μ.ex fun x => f x y := μ.ex_comm ν f

open Classical in
/-- The function `H`, except that it has the value `F c` at a point that `r` relates to `c`. -/
def patch (r : X → C → Prop) (F : C → Y) (H : X → Y) (x : X) : Y := if h : ∃ c, r x c then F h.choose else H x

section Patch
variable {r r' : X → C → Prop} {F : C → Y} {H : X → Y} {x : X}

theorem patch_of_not (h : ∀ c, ¬r x c) : patch r F H x = H x := dite_eq_right (not_exists.2 h)

theorem patch_of {c : C} (h : r x c) (unique : ∀ c', r x c' → c' = c) : patch r F H x = F c :=
  (dite_eq_left ⟨c, h⟩).trans (congrArg F (unique _ (Exists.choose_spec (p := r x) _)))

open Classical in
theorem patch_congr (h : ∀ c, r x c ↔ r' x c) : patch r F H x = patch r' F H x :=
  congrArg (fun p : C → Prop => if h : ∃ c, p c then F h.choose else H x) (funext fun c => propext (h c))

end Patch

open Classical in
/-- The function `G`, except where `trial` has a value that is not good. -/
def spoil (Good : X → Y → Prop) (G trial : X → Y) (x : X) : Y := if Good x (trial x) then G x else trial x

variable [Finite X] [Finite Y] [Nonempty Y]

theorem ex_update [DecidableEq X] (x : X) (φ : (X → Y) → ℝ) :
    (unif (X → Y)).ex φ = (unif Y).ex fun y => (unif (X → Y)).ex fun H => φ (update H x y) := by
  rw [Law.ex_comm, unif_fun]; exact Law.ex_pi_update _ x φ

theorem ex_patch [Finite C] {r : X → C → Prop} (once : ∀ x x' c, r x c → r x' c → x = x') (φ : (X → Y) → ℝ) :
    (unif (X → Y)).ex φ = (unif (X → Y)).ex fun H => (unif (C → Y)).ex fun F => φ (patch r F H) := by
  have distinct : Injective (patch r Sum.inr Sum.inl) := fun x x' e => by
    by_cases h : ∃ c, r x c <;> by_cases h' : ∃ c, r x' c <;> simp [patch, h, h'] at e
    exacts [once x x' _ h.choose_spec (e ▸ h'.choose_spec), e]
  have restricted := Law.pi_map_comp (fun _ : X ⊕ C => unif Y) distinct
  rw [Law.pi_sumElim] at restricted
  simp only [unif_fun]
  refine (congrArg (·.ex φ) restricted).symm.trans ?_
  simp only [Law.ex_map, Law.ex_bind]
  exact Law.ex_congr _ fun H => Law.ex_congr _ fun F => congrArg φ (funext fun x => by unfold patch; split_ifs <;> rfl)

/-- To compare two means over a random function, fix a function that is good wherever it can be, and spoil it at random. -/
theorem abs_ex_sub_le_of_spoil (Good : X → Y → Prop) {φ ψ : (X → Y) → ℝ} {ε : ℝ}
    (h : ∀ G : X → Y, (∀ x y, Good x y → Good x (G x)) →
      |((unif (X → Y)).ex fun trial => φ (spoil Good G trial)) - (unif (X → Y)).ex fun trial => ψ (spoil Good G trial)| ≤ ε) :
    |(unif (X → Y)).ex φ - (unif (X → Y)).ex ψ| ≤ ε := by
  classical
  have one (x : X) : (((unif Y).cond (Good x)).bind fun g => (unif Y).map fun y => if Good x y then g else y) = unif Y :=
    Law.ext' fun f => by
      have split (g : Y) : ((unif Y).ex fun y => f (if Good x y then g else y)) =
          (unif Y).pr (Good x) * f g + (unif Y).ex fun y => if Good x y then 0 else f y := by
        rw [Law.pr, ← Law.ex_mul_const, ← Law.ex_add]
        exact Law.ex_congr _ fun y => by by_cases h : Good x y <;> simp [h]
      simp only [Law.ex_bind, Law.ex_map, split, Law.ex_add, Law.ex_const_mul, Law.ex_const]
      rw [Law.pr_mul_ex_cond, ← Law.ex_add]
      exact Law.ex_congr _ fun y => by by_cases h : Good x y <;> simp [h]
  have all := Law.pi_bind (fun x => (unif Y).cond (Good x)) fun x g => (unif Y).map fun y => if Good x y then g else y
  simp only [one, Law.pi_map] at all
  have draw (φ : (X → Y) → ℝ) : (unif (X → Y)).ex φ =
      (Law.pi fun x => (unif Y).cond (Good x)).ex fun G => (unif (X → Y)).ex fun trial => φ (spoil Good G trial) := by
    rw [unif_fun]; exact congrArg (·.ex φ) all
  rw [draw φ, draw ψ, ← Law.ex_sub]
  exact (Law.abs_ex_le ..).trans (Law.ex_le_const_support _ fun G hG => h G fun x y good =>
    ((Law.mem_support_cond (pr_unif_pos ⟨y, good⟩)).1 (Law.mem_support_pi.1 hG x)).2)

end OneWayToHiding.RandomFunctions
