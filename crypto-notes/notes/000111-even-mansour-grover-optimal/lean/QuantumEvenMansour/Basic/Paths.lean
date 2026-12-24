import QuantumEvenMansour.Basic.Points

/-! # Paths, swaps and Laplacians

A segment has the rounds 0, …, ℓ − 1, and the key `k c` is added just before round `c`.

For a fixed key we describe a segment by its paths. Give the N paths distinct labels in `X`, and let the *layer* `H i` map
each label to the block that its path has reached after `i` rounds. Uniform layers amount to uniform rounds together with a
uniform labelling. In these coordinates a swap does not depend on the key: it exchanges two labels in all later layers. -/

noncomputable section
namespace QuantumEvenMansour
open Equiv Finset
open scoped BigOperators
variable {X α : Type} {ℓ : ℕ}

/-- The blocks that one path visits. -/
abbrev Path (ℓ : ℕ) (X : Type) : Type := Fin (ℓ + 1) → X

/-- All the paths of a segment. -/
abbrev Layers (ℓ : ℕ) (X : Type) : Type := Fin (ℓ + 1) → Perm X

/-- The path with the label `a`. -/
def path (H : Layers ℓ X) (a : X) : Path ℓ X := fun i => H i a

/-- The map from the first point of each path to its last point. -/
def endToEnd (H : Layers ℓ X) : Perm X := H (Fin.last ℓ) * (H 0)⁻¹

/-- Reconnects the paths in round `c`, so that path `a` goes on as path `σ a` did. For a transposition this is a swap. -/
def twist (c : Fin ℓ) (σ : Perm X) (H : Layers ℓ X) : Layers ℓ X := fun i => if (c : ℕ) < i then H i * σ else H i

@[simp] theorem twist_one (c : Fin ℓ) (H : Layers ℓ X) : twist c 1 H = H := by funext i; simp [twist]

theorem twist_twist (c : Fin ℓ) (σ τ : Perm X) (H : Layers ℓ X) : twist c σ (twist c τ H) = twist c (τ * σ) H := by
  funext i; by_cases h : (c : ℕ) < i <;> simp [twist, h, mul_assoc]

theorem twist_comm (c c' : Fin ℓ) {σ τ : Perm X} (h : σ * τ = τ * σ) (H : Layers ℓ X) :
    twist c σ (twist c' τ H) = twist c' τ (twist c σ H) := by
  funext i; by_cases hc : (c : ℕ) < i <;> by_cases hc' : (c' : ℕ) < i <;> simp [twist, hc, hc', mul_assoc, h]

/-! ## From paths to rounds -/

section Keys
variable [AddCommGroup X]

/-- The permutation that a segment computes. -/
def segment : {ℓ : ℕ} → (k : ℕ → X) → (Fin ℓ → Perm X) → Perm X
  | 0, _, _ => 1
  | _ + 1, k, P => segment (fun c => k (c + 1)) (Fin.tail P) * P 0 * Equiv.addRight (k 0)

/-- The round permutations that have these paths. -/
def rounds (k : ℕ → X) (H : Layers ℓ X) : Fin ℓ → Perm X :=
  fun c => H c.succ * (H c.castSucc)⁻¹ * (Equiv.addRight (k c))⁻¹

/-- The entry that a path uses in round `c`. -/
def entryAt (k : ℕ → X) (z : Path ℓ X) (c : Fin ℓ) : X × X := (z c.castSucc + k c, z c.succ)

/-- The point `x` lies on the path `z`. -/
abbrev Passes (k : ℕ → X) (z : Path ℓ X) (x : Point (Fin ℓ) X) : Prop := side x.2.1 (entryAt k z x.1) = x.2.2

theorem rounds_apply (k : ℕ → X) (H : Layers ℓ X) (c : Fin ℓ) (a : X) :
    rounds k H c (H c.castSucc a + k c) = H c.succ a := by
  simp [rounds, Perm.inv_def]

theorem segment_rounds (k : ℕ → X) (H : Layers ℓ X) : segment k (rounds k H) = endToEnd H := by
  induction ℓ generalizing k with
  | zero => simp [segment, endToEnd]
  | succ ℓ ih =>
    have tail : Fin.tail (rounds k H) = rounds (fun c => k (c + 1)) (Fin.tail H) := rfl
    rw [segment, tail, ih]
    simp only [endToEnd, rounds, Fin.tail, mul_assoc, inv_mul_cancel_left, Fin.val_zero, inv_mul_cancel, mul_one]
    rfl

/-- The rounds and the labelling determine each path. -/
theorem path_eq_iff (k : ℕ → X) (H : Layers ℓ X) (a : X) (z : Path ℓ X) :
    path H a = z ↔ H 0 a = z 0 ∧ ∀ c, rounds k H c (entryAt k z c).1 = (entryAt k z c).2 := by
  refine ⟨fun h => h ▸ ⟨rfl, fun c => rounds_apply k H c a⟩, fun ⟨start, next⟩ => funext fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact start
  | succ c ih => exact (rounds_apply k H c a).symm.trans ((congrArg (fun u => rounds k H c (u + k c)) ih).trans (next c))

/-- Uniform layers are uniform rounds with an independent uniform labelling. -/
theorem expect_layers [Fintype X] [DecidableEq X] (k : ℕ → X) (f : Perm X → (Fin ℓ → Perm X) → ℝ) :
    𝔼 H : Layers ℓ X, f (H 0) (rounds k H) = 𝔼 σ : Perm X, 𝔼 P : Fin ℓ → Perm X, f σ P := by
  have injective : Function.Injective fun H : Layers ℓ X => (H 0, rounds k H) := by
    intro H H' h
    obtain ⟨start, same⟩ := Prod.mk.inj h
    have (a : X) : path H a = path H' a := by
      rw [path_eq_iff k, start, same, ← path_eq_iff]
    exact funext fun i => Equiv.ext fun a => congrFun (this a) i
  have bijective := (Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp [pow_succ']⟩
  exact (expect_comp (.ofBijective _ bijective) fun p => f p.1 p.2).trans (expect_prod_type _)

theorem expect_rounds [Fintype X] [DecidableEq X] (k : ℕ → X) (f : (Fin ℓ → Perm X) → ℝ) :
    𝔼 H : Layers ℓ X, f (rounds k H) = 𝔼 P : Fin ℓ → Perm X, f P := by
  simpa using expect_layers k fun _ => f

end Keys

/-! ## Laplacians -/

variable [Fintype X] [DecidableEq X]

/-- The part of `f` that depends on how round `c` matches up the paths with labels in `U`. -/
def laplacian (U : Finset X) (c : Fin ℓ) (f : Layers ℓ X → ℝ) : Layers ℓ X → ℝ :=
  fun H => f H - 𝔼 σ ∈ permsOfFinset U, f (twist c σ H)

/-- The part of `f` that has seen these paths in every round of `A`. The order does not matter. -/
def laplacians (U : Finset X) (A : Finset (Fin ℓ)) (f : Layers ℓ X → ℝ) : Layers ℓ X → ℝ :=
  A.toList.foldr (laplacian U) f

/-- The squared length of the part of `f` in which the point `x` lies on one of the paths `U`, and these paths have been
seen in every round of `A`. In the paper's notation it is (m / N) V_K(f; x, A, m), where m = |U|. -/
def influence [AddCommGroup X] (k : ℕ → X) (f : (Fin ℓ → Perm X) → ℝ) (x : Point (Fin ℓ) X) (A : Finset (Fin ℓ))
    (U : Finset X) : ℝ :=
  𝔼 H : Layers ℓ X, if ∃ a ∈ U, Passes k (path H a) x then laplacians U A (fun H => f (rounds k H)) H ^ 2 else 0

/-! ## Two segments

Their rounds are `Bool × Fin ℓ`, and `false` is the first segment. -/

/-- Puts `own` in the rounds of segment `b`, and `other` in those of the other segment. -/
def join (b : Bool) (own other : Fin ℓ → α) : Bool × Fin ℓ → α := fun c => if c.1 = b then own c.2 else other c.2

/-- `join` as a bijection. -/
def joinEquiv (b : Bool) : (Fin ℓ → α) × (Fin ℓ → α) ≃ (Bool × Fin ℓ → α) where
  toFun p := join b p.1 p.2
  invFun P := (fun c => P (b, c), fun c => P (!b, c))
  left_inv p := by simp [join]
  right_inv P := by funext ⟨b', c⟩; cases b <;> cases b' <;> rfl

/-- The permutation that the two segments compute together. -/
def twoSegments [AddCommGroup X] (k : Bool → ℕ → X) (P : Bool × Fin ℓ → Perm X) : Perm X :=
  segment (k true) (fun c => P (true, c)) * segment (k false) fun c => P (false, c)

end QuantumEvenMansour
