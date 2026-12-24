import DecodingToLWE.SmallErrors.LargeErrors

/-! # Drawing the lines (Section 2.2, and Step 1 of Proposition 11.1)

The reduction gives each line a uniform unknown and adds it to the equations on that line, after negating them. That is all it
does. By `two_explanations`, the result is a system with more unknowns and small errors. -/

noncomputable section
namespace DecodingToLWE.Lines
open Classical Matrix
local prefix:max "#" => Fintype.card

section
variable {M κ Λ R : Type} [Fintype M] [Fintype κ] [Fintype Λ] [CommRing R] [Finite R]

/-- If new unknowns with the coefficients `L` explain the errors `ν` equally well as `f ν`, then we may exchange the errors. -/
theorem add_unknowns {B : Prims} [Arith B R] {L : Matrix M Λ R} {f : (M → R) → M → R} {χ : Law (M → R)}
    (explanations : ∀ ν, (law fun g : Λ → R => L *ᵥ g - ν) = law fun g : Λ → R => L *ᵥ g + f ν) :
    Tight B (uniformEquations R M κ χ).adv (noisyEquations ((fromCols · L) <$> unif (Matrix M κ R)) (unif _) (f <$> χ)).adv
      (10 * (#M + 1) * (#κ + #Λ + 1)) := by
  refine Reduces.of_maps (f := fun p => unif (Λ → R) >>= fun g => pure (fromCols p.1 L, L *ᵥ g - p.2))
    (by unfold fromCols; wire; cost) (ext_ex fun F => ?real) (ext_ex fun F => ?uniform)
  case real =>
    -- L g - (A x + ν) has the law of A (-x) + L g + f ν.
    simp only [uniformEquations, noisyEquations, ex_bind, ex_pure, ex_map, ex_unif_elim]
    refine ex_congr fun A => ?_
    rw [← ex_unif_equiv (Equiv.neg (κ → R))]
    refine ex_congr fun x => (ex_congr fun ν => ?_).trans (ex_comm _ _ _)
    have same := congrArg (Law.ex · fun y => F (fromCols A L, A *ᵥ x + y)) (explanations ν)
    simp only [ex_law] at same
    simp only [fromCols_mulVec_sumElim, add_assoc, ← same, Equiv.neg_apply, mulVec_neg]
    exact ex_congr fun g => congrArg (fun y => F (fromCols A L, y)) (by abel)
  case uniform =>
    simp only [uniformEquations, noisyEquations, ex_bind, ex_pure, ex_map]
    refine ex_congr fun A => ?_
    rw [ex_comm]
    exact (ex_congr fun g => ex_unif_equiv (Equiv.subLeft (L *ᵥ g)) fun b => F (fromCols A L, b)).trans (ex_const _ _)

end

/-- The same equations with an unknown on every line, and with each large error spread over its pencil. -/
abbrev withLines (s : Sizes) :=
  noisyEquations ((fromCols · lines) <$> unif (Matrix s.Equation (Fin s.k) (ZMod s.Q))) (unif _)
    (spread <$> iid s.largeError s.Equation)

/-- **Step 1.** An attacker could have drawn the lines, so they cannot have made the problem easier. -/
theorem draw_lines [Subroutines] (h : IsHard withLargeErrors) : IsHard withLines := by
  refine Asymptotically.step h 20 fun s K below hard => ?_
  cases below
  have := Gates.arith (L := K ^ 20) s.Q (by poly) (by poly)
  exact ProgramHard.tight hard (add_unknowns two_explanations) (by omega) (by poly)

end DecodingToLWE.Lines
