import EKEM.Background.RandomCodes

/-! # Scrambling hides the masks and isometries that came before it -/

noncomputable section
namespace EKEM

/-- The probability that the test `B` accepts the four codes `X` after they are scrambled. -/
def scrambled (B : Square → ℝ) (X : Square) : ℝ := (unif Scrambler).ex fun s => B (scramble s X)

theorem scrambled_mem {B : Square → ℝ} (hB : ∀ X, B X ∈ Set.Icc 0 1) (X : Square) : scrambled B X ∈ Set.Icc 0 1 :=
  ⟨Law.ex_nonneg _ _ fun _ => (hB _).1, Law.ex_le_const _ fun _ => (hB _).2⟩

theorem scramble_scramble (s t : Scrambler) (X : Square) : scramble s (scramble t X) = scramble (s * t) X :=
  funext₂ fun _ _ => move_move ..

theorem scrambled_scramble (B : Square → ℝ) (t : Scrambler) (X : Square) :
    scrambled B (scramble t X) = scrambled B X := by
  simp only [scrambled, scramble_scramble]
  exact ex_unif_comp (law_mul_right t) fun s => B (scramble s X)

theorem ex_hybrid (B : Square → ℝ) (l : Fin 3) : (hybrid l).ex B = (randomSelfDual Word).ex fun C =>
    (unif (Fin 3 → Word)).ex fun θ => scrambled B fun i j => withPad C (θ (padIndex l i j)) := by
  simp only [hybrid, Law.ex_bind, ex_law, scrambled]

end EKEM
