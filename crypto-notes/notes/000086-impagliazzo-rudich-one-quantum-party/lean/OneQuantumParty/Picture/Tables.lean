import Shared.Probability.Basic

/-! # Partial tables -/

noncomputable section
namespace OneQuantumParty
open Finset Function
variable {X Y : Type}

/-- A table with values at some of the points. -/
abbrev PartialTable (X Y : Type) := X → Option Y

/-- The table `G` overwritten with `D`, which the paper writes G[D]. -/
def overwrite (G : X → Y) (D : PartialTable X Y) : X → Y := fun x => (D x).getD (G x)

/-- The points at which `D` has a value. -/
def domain [Fintype X] (D : PartialTable X Y) : Finset X := univ.filter fun x => (D x).isSome

theorem overwrite_of_none {D : PartialTable X Y} {x : X} (h : D x = none) (G : X → Y) : overwrite G D x = G x := by
  simp [overwrite, h]

theorem overwrite_of_some {D : PartialTable X Y} {x : X} {y : Y} (h : D x = some y) (G : X → Y) :
    overwrite G D x = y := by
  simp [overwrite, h]

@[simp] theorem overwrite_empty (G : X → Y) : overwrite G (fun _ => none) = G := rfl

@[simp] theorem overwrite_overwrite (G : X → Y) (D : PartialTable X Y) :
    overwrite (overwrite G D) D = overwrite G D := by
  funext x
  cases h : D x <;> simp [overwrite, h]

variable [Fintype X]

@[simp] theorem mem_domain {D : PartialTable X Y} {x : X} : x ∈ domain D ↔ D x ≠ none := by
  simp [domain, Option.isSome_iff_ne_none]

@[simp] theorem domain_empty : domain (fun _ => none : PartialTable X Y) = ∅ := by
  ext x
  simp

variable [DecidableEq X]

@[simp] theorem domain_update (D : PartialTable X Y) (x : X) (y : Y) :
    domain (update D x (some y)) = insert x (domain D) := by
  ext z
  by_cases h : z = x <;> simp [h]

/-- A uniform table stays uniform when one of its values is drawn again. -/
theorem ex_resample [Fintype Y] [Nonempty Y] (x : X) (φ : (X → Y) → ℝ) :
    ((unif (X → Y)).ex fun G => (unif Y).ex fun y => φ (update G x y)) = (unif (X → Y)).ex φ := by
  rw [unif_fun, Law.ex_pi_update _ x φ]

end OneQuantumParty
