import DeterminantPCP.Verifier.Identity
import DeterminantPCP.Verifier.Constraints

/-!
# The verifier

The proof is one function `f` of a pair `(M, v)`, where `M` is a triple of points and `v` is a vector. The honest proof is

  `f (M, v) = (A M₁, A M₂, A M₃, ⟨v, G M⟩)`.

The verifier runs one of eight tests (Section 8.1). They check that `f` has this form for some `A` and `G`, that these
have low degree, and that `Φ_A = ⟨Z, G⟩`. Blocks and coordinates are numbered from zero.
-/

noncomputable section

namespace DeterminantPCP.Verifier

open QuadraticConstraint

/-- The places `(M, v)` of the proof. -/
abbrev Place (F V ρ : Type) : Type := (Fin 3 → V) × (ρ → F)

variable {F V ρ : Type}

/-- The place `x`, with its first block replaced by `m`. -/
def withFirst (x : Place F V ρ) (m : V) : Place F V ρ := (Function.update x.1 0 m, x.2)

variable [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V] [Fintype ρ]

variable (F V ρ) in
/-- A test is a random constraint. -/
abbrev Test : Type := Law (QuadraticConstraint F (Place F V ρ))

/-- The first three coordinates are one function, applied to the three blocks. -/
def consistency (b : Fin 3) : Test F V ρ :=
  law fun ((x, y) : Place F V ρ × Place F V ρ) => proportional x b.castSucc 1 (withFirst y (x.1 b)) 0

/-- The last coordinate is additive in `v`. -/
def additivity : Test F V ρ :=
  law fun ((M, v, w) : (Fin 3 → V) × (ρ → F) × (ρ → F)) =>
    three (M, v) (multiple 1 3) (M, w) (multiple 1 3) (M, v + w) (multiple (-1) 3)

/-- The last coordinate is homogeneous in `v`. -/
def homogeneity : Test F V ρ :=
  law fun ((M, a, v) : (Fin 3 → V) × Fˣ × (ρ → F)) => proportional (M, a.val • v) 3 a.val (M, v) 3

/-- The directions of the degree test move each block in its own direction of `H`, and leave `v` alone. -/
def testDirections (H : Law V) : Law (Place F V ρ) := (H.iid (Fin 3)).map fun h => (h, 0)

/-- Coordinate `b` has degree at most 9 as a function of `M`. -/
def degree (H : Law V) (b : Fin 4) : Test F V ρ :=
  (((testDirections H).prod (offsets F 9)).prod (unif (Place F V ρ))).map fun ((h, t), x) => predicted h t x b

/-- The value `Φ_A(M)` as a polynomial in the symbol at `(M, v)`, where `P` holds the coefficients at `M`. -/
def leftSide (P : Fin 5 → F) : Quadratic F :=
  ⟨fun z => ∑ T, P T * ∏ b ∈ term T, z b.castSucc, HasDegreeLEIn.sum fun T _ =>
    ((HasDegreeLEIn.prod fun (b : Fin 3) _ => HasDegreeLEIn.coord b.castSucc).const_mul _).mono <|
      (by decide : ∀ T, ∑ _ ∈ term T, 1 ≤ 2) T⟩

/-- The identity holds at `M`. Its right side is read as a difference of two entries, each at a uniform place. -/
def vanishing (I : Identity F V ρ) : Test F V ρ :=
  law fun ((M, v) : Place F V ρ) =>
    three (M, v) (leftSide (I.P M)) (M, v + I.Z M) (multiple (-1) 3) (M, v) (multiple 1 3)

/-- The eight tests. -/
def tests (I : Identity F V ρ) (H : Law V) : Fin 8 → Test F V ρ :=
  ![consistency 0, consistency 1, consistency 2, additivity, homogeneity, degree H 0, degree H 3, vanishing I]

/-- **The verifier** runs a random one of the eight tests. -/
def verifier (I : Identity F V ρ) (H : Law V) : Test F V ρ := (unif (Fin 8)).bind (tests I H)

theorem forall_tests {I : Identity F V ρ} {H : Law V} (p : Test F V ρ → Prop) (h₁ : ∀ b, p (consistency b))
    (h₂ : p additivity) (h₃ : p homogeneity) (h₄ : ∀ b, p (degree H b)) (h₅ : p (vanishing I)) :
    ∀ τ, p (tests I H τ)
  | 0 => h₁ 0 | 1 => h₁ 1 | 2 => h₁ 2 | 3 => h₂ | 4 => h₃ | 5 => h₄ 0 | 6 => h₄ 3 | 7 => h₅

/-! ## What each test checks -/

variable (f : Place F V ρ → Fin 4 → F)

section
omit [Module F V]

theorem violation_consistency (b : Fin 3) : violation (consistency b) f =
    (unif (Place F V ρ × Place F V ρ)).pr fun p => f p.1 b.castSucc ≠ f (withFirst p.2 (p.1.1 b)) 0 := by
  simp only [violation, consistency, pr_law, holds_proportional, one_mul]

theorem violation_additivity : violation additivity f = (unif (Fin 3 → V)).ex fun M =>
    (unif ((ρ → F) × (ρ → F))).pr fun p => f (M, p.1) 3 + f (M, p.2) 3 ≠ f (M, p.1 + p.2) 3 := by
  rw [violation, additivity, pr_law, pr_unif_prod]
  simp only [holds_three, multiple_apply, one_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero]

theorem violation_homogeneity : violation homogeneity f = (unif (Fin 3 → V)).ex fun M =>
    (unif (Fˣ × (ρ → F))).pr fun p => f (M, p.1.val • p.2) 3 ≠ p.1.val * f (M, p.2) 3 := by
  rw [violation, homogeneity, pr_law, pr_unif_prod]
  simp only [holds_proportional]

theorem violation_vanishing (I : Identity F V ρ) : violation (vanishing I) f = (unif (Place F V ρ)).pr fun x =>
    ∑ T, I.P x.1 T * ∏ b ∈ term T, f x b.castSucc ≠ f (x.1, x.2 + I.Z x.1) 3 - f x 3 := by
  rw [violation, vanishing, pr_law]
  refine Law.pr_congr _ fun (M, v) => not_congr ?_
  simp only [holds_three, multiple_apply, leftSide]
  constructor <;> intro h <;> linear_combination h

end

theorem violation_degree (H : Law V) (b : Fin 4) :
    violation (degree H b) f = rejection F (testDirections H) 9 (f · b) := by
  simp only [violation, degree, rejection, Law.pr_map, holds_predicted]

end DeterminantPCP.Verifier
