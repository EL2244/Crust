import OneHardCode.WorstCase.RandomCircuits
import OneHardCode.Definitions
import OneHardCode.Rules.Circuits
import OneHardCode.Rules.Draws
import Shared.Probability.Duality.Minimax

/-!
# One distinguisher for all matrices

If no distribution of matrices has pseudorandom syndromes, then by the minimax theorem one random circuit distinguishes the
syndromes of every single matrix. For later use, the rows are arranged in `ν` blocks of `t`.
-/

noncomputable section
namespace OneHardCode.WorstCase
open Complexity Cryptography Matrix

variable {n t ν : ℕ}

/-- How much better `f` likes the syndromes of `G`, with errors from `χ`, than uniform strings. -/
def preference (f : (Fin ν → Fin t → Str n) × (Fin ν → Str t) → ℝ) (χ : Law (Str n)) (G : Fin ν → Fin t → Str n) : ℝ :=
  (χ.ex fun v => f (G, fun β j => G β j ⬝ᵥ v)) - (unif _).ex fun U => f (G, U)

/-- **Lemma 20.4.** -/
theorem hard_code_or_distinguisher (χ : Law (Str n)) (ν t S : ℕ) (ε : ℝ) :
    (∃ code : Law (Mat (ν * t) n), syndromes code χ ≈[S, ε] code.prod (unif _)) ∨
      ∃ f, IsBias f S ∧ ∀ G : Fin ν → Fin t → Str n, 2 * ε < preference f χ G := by
  classical
  rcases minimax_on (Finset.univ : Finset (Mat (ν * t) n)) Finset.univ_nonempty
    (fun D : Mat (ν * t) n × Str (ν * t) → F2 => Ands D S)
    (fun G D => (χ.ex fun v => bitSign (D (G, G *ᵥ v))) - (unif _).ex fun U => bitSign (D (G, U))) (2 * ε)
    with ⟨code, -, hard⟩ | ⟨μ, small, wins⟩
  · -- The distribution beats each circuit and its negation.
    refine .inl ⟨code, fun D circuit => ?_⟩
    have both (c : F2) : ((syndromes code χ).ex fun x => bitSign (D x + c)) -
        ((code.prod (unif _)).ex fun x => bitSign (D x + c)) ≤ 2 * ε :=
      (code.ex_sub _ _).symm.trans_le (hard _ ((Ands.of_hasCirc circuit).post (· + c)))
    simp only [bitSign_add, Law.ex_mul_const, Law.ex_bitSign] at both
    exact abs_le.2 ⟨by linarith [bitSign_zero ▸ both 0], by linarith [bitSign_one ▸ both 1]⟩
  · let flat {V : Type} (x : Fin ν → Fin t → V) (i : Fin (ν * t)) := x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have uniform : law (flat (V := F2)) = unif _ := law_onto
      (fun y => ⟨fun β j => y (finProdFinEquiv (β, j)), funext fun i => congrArg y (finProdFinEquiv.apply_symm_apply i)⟩)
      (by unfold flat; affine)
    refine .inr ⟨_, IsBias.pre ⟨μ, small, fun _ => rfl⟩ (fun x => (Matrix.of (flat x.1), flat x.2))
      ((AffineIn.refl _).additive _ fun _ _ => rfl), fun G => (wins (.of (flat G)) (by simp)).trans_eq ?_⟩
    rw [Law.ex_sub, Law.ex_comm, μ.ex_comm (unif _), ← ex_unif_comp uniform]
    rfl

end OneHardCode.WorstCase
