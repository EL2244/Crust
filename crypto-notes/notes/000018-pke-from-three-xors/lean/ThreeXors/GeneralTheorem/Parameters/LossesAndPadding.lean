import Mathlib
import ThreeXors.IndependentFactors.Rows.RowsAndTheirWindows
import ThreeXors.IndependentFactors.ShallowCircuit.PrescribedCircuitShape
import Foundations.Bits.DegreeSmul
import Foundations.Circuit.Bilinear
import Foundations.Circuit.Degree
import Foundations.Math.Binomial
import Foundations.Math.BorderedDet
import Foundations.Math.Codes
import Foundations.Math.Hasse
import Foundations.Math.PolyFun
import Foundations.Math.ReedSolomon
import Foundations.Math.Span
import Foundations.Math.Triangular
import Foundations.Math.TwoPow
import Foundations.PolyTime.Circuit.Advice
import Foundations.PolyTime.Circuit.LevelsClassW
import Foundations.PolyTime.Program.Small
import Foundations.PolyTime.Search.Interpolation
import Foundations.PolyTime.Search.Kernel
import Foundations.Prob.Hits
import Foundations.Prob.Predict
import Foundations.Prob.Sample
import Foundations.Prob.Transpose

/-! # Two side conditions of the reductions

The proof of Lemma 29.6 needs a bound on the loss in the reduction for the row schemes, and a hint problem with exactly
2^u hidden bits. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.Split
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors

/-- The points of a table and the rows, names, columns and masks of a row scheme number at most 2^(7n) together. The
reduction for the row schemes loses a power of this count. -/
theorem count_le {n idx : ℕ} (T : PadTree (Fin n)) {V Jx : Type} [Fintype V] [Fintype Jx] (hn : 3 ≤ n) (hidx : idx ≤ n)
    (item : Fintype.card (Item T V) ≤ 2 ^ n) (hNode : Fintype.card T.Node ≤ 2 ^ n)
    (hLeaf : Fintype.card T.Leaf ≤ 2 ^ n) (hV : Fintype.card V ≤ 2 ^ n) (hJx : Fintype.card Jx ≤ 2 ^ n) :
    2 ^ Fintype.card (Fin n) + 2 ^ idx + Fintype.card (RowName T V Jx) + Fintype.card (RowCol T V Jx) +
      Fintype.card (RowMask T V) + 2 ≤ 2 ^ (7 * n) := by
  have hM : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (i := 3) two_pos hn
  have := Nat.pow_le_pow_right two_pos hidx
  simp only [Fintype.card_sum, Fintype.card_prod (Item T V × Jx), Fintype.card_prod (Item T V), Fintype.card_prod V,
    Fintype.card_prod T.Leaf, Fintype.card_option, Fintype.card_fin, pow_mul' 2 7]
  generalize 2 ^ n = M at *
  monomial_bound hM

/-- A generalized hint problem can be given further hidden bits, whose labels are 0. Its branching programs keep their
size, and the problem becomes no easier. -/
theorem exists_padded_progs {r v v' l B : ℕ} {φ : V r × V v → Fin v → V l} (v₀ : Fin v) (le : v ≤ v')
    (pos : 0 < B) (progs : HasProgs φ B) : ∃ (φ' : V r × V v' → Fin v' → V l) (v₀' : Fin v'), HasProgs φ' B ∧
      ∀ Z η, Solved φ' v₀' Z η → Solved φ v₀ Z η := by
  have inj := Fin.castLE_injective le
  refine ⟨fun p => Function.extend (Fin.castLE le) (φ (p.1, fun i => p.2 (i.castLE le))) fun _ => 0, v₀.castLE le,
    .pi fun i => ?_, fun Z η => .of_extend (r := id) .id inj 0 fun ρ c => by simp only [inj.extend_apply, id]⟩
  by_cases hi : ∃ a, Fin.castLE le a = i
  · obtain ⟨a, rfl⟩ := hi
    simp only [inj.extend_apply]
    exact HasProgs.comp_affine (g := (φ · a)) (fun j => progs ⟨a, j⟩) (IsProj.isAffine (by fun_prop))
  · simp only [Function.extend_apply' _ _ _ hi]
    exact (IsAffine.const _).hasProgs.mono pos

end Pke.Split
