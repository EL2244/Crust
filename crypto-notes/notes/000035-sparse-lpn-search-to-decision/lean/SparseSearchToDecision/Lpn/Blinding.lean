import SparseSearchToDecision.Estimator.Predictor
import SparseSearchToDecision.Lpn.Symmetries

/-!
# A predictor whose success does not depend on the key

In every run the predictor adds a uniform vector to the key, and corrects its guess accordingly. This keeps its edge.
Adding a fixed vector `Δ` to the key can then only change the sign of the guess, which is equation (6.1).

The paper shifts the input of the distinguisher. Shifting the input of the predictor comes to the same.
-/

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset Function

variable {ι K : Type} {n k : ℕ}

/-- The predictor `A` for the target `a`, run on the key shifted by a uniform vector. -/
def blind (a : Tuple n k) (A : (ι → Sample n k) → Law F2) (z : ι → Sample n k) : Law F2 :=
  (unif (Str n)).bind fun Δ => (A fun i => shift Δ (z i)).map (· + parity Δ a)

theorem meanSign_blind (a : Tuple n k) (A : (ι → Sample n k) → Law F2) (z : ι → Sample n k) :
    meanSign (blind a A z) =
      (unif (Str n)).ex fun Δ => bitSign (parity Δ a) * meanSign (A fun i => shift Δ (z i)) := by
  simp only [blind, meanSign_bind, meanSign_map_add]

/-- **Equation (6.1).** -/
theorem meanSign_blind_shift (a : Tuple n k) (A : (ι → Sample n k) → Law F2) (z : ι → Sample n k) (Δ : Str n) :
    meanSign (blind a A fun i => shift Δ (z i)) = bitSign (parity Δ a) * meanSign (blind a A z) := by
  rw [meanSign_blind, meanSign_blind, ← Law.ex_const_mul]
  refine (Law.ex_congr _ fun Δ' => ?_).trans (ex_unif_comp (law_add_left Δ) _)
  simp only [shift_shift, parity_add, bitSign_add, ← mul_assoc, bitSign_mul_self, one_mul]

variable [Fintype ι]

/-- A shift of the lists that fixes the written samples can only change the sign of the estimator. -/
theorem meanSign_estimate_shift [DecidableEq ι] [Fintype K] [Nonempty K] (a : Tuple n k)
    (A : (ι → Sample n k) → Law F2) {S : Finset ι} {z : ι → Sample n k} {Δ : Str n}
    (fixes : ∀ i ∈ S, parity Δ (z i).1 = 0) (W : ι → K → Sample n k) :
    meanSign (estimate (blind a A) S z fun i j => shift Δ (W i j)) =
      bitSign (parity Δ a) * meanSign (estimate (blind a A) S z W) := by
  simp only [estimate, meanSign_bind, meanSign_map_add, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun drop => Law.ex_congr _ fun pick => ?_
  have all_shifted (i : ι) : (if i ∈ S ∧ drop i = 0 then z i else shift Δ (W i (pick i))) =
      shift Δ (if i ∈ S ∧ drop i = 0 then z i else W i (pick i)) := by
    split_ifs with written
    · rw [shift, fixes i written.1, add_zero]
    · rfl
  rw [funext all_shifted, meanSign_blind_shift, mul_left_comm]

variable [NeZero n] {model : Positions} {η : ℝ} {t b L : ℕ} {A : Tuple n k → (ι → Sample n k) → Law F2}

/-- On every key, the blinded predictor has the edge that the original one has on a uniform key. -/
theorem edge_blind (k_pos : 0 < k) (nonneg : 0 ≤ η) (le_one : η ≤ 1) :
    (model.edge (noisyXor η) fun a z => meanSign (blind a (A a) z)) =
      model.edge (noisyXor η) fun a z => meanSign (A a z) := by
  have shifted_key (x Δ : Str n) (a : Tuple n k) :
      (((model.sample (noisyXor η) (x + Δ)).iid ι).ex fun z => excess (noisyXor η) ((x + Δ) ∘ a) * meanSign (A a z)) =
      ((model.sample (noisyXor η) x).iid ι).ex fun z =>
        excess (noisyXor η) (x ∘ a) * (bitSign (parity Δ a) * meanSign (A a fun i => shift Δ (z i))) := by
    rw [← sample_map_shift, Law.iid, Law.pi_map, Law.ex_map]
    simp only [excess_noisyXor k_pos nonneg le_one, comp_apply, Pi.add_apply, sum_add_distrib, bitSign_add, parity,
      mul_assoc]
  refine ((unif (Str n)).ex_congr fun x => ?_).trans (Law.ex_const _ _)
  rw [Positions.edge, Positions.mean, ← ex_unif_comp (law_add_left x)]
  simp only [shifted_key, meanSign_blind, ← Law.ex_const_mul, Law.ex_comm _ (unif (Str n))]

theorem isPredictor_blind (k_pos : 0 < k) (nonneg : 0 ≤ η) (le_one : η ≤ 1)
    (h : IsPredictor model (noisyXor η) t b L fun a z => meanSign (A a z)) :
    IsPredictor model (noisyXor η) t b L fun a z => meanSign (blind a (A a) z) where
  vanishes a z cover := by
    have same_tuples (Δ : Str n) : meanSign (A a fun i => shift Δ (z i)) = 0 := h.vanishes a _ cover
    simp [meanSign_blind, same_tuples]
  norm_le := Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ =>
    (sq_le_one_iff_abs_le_one _).2 (abs_meanSign_le _)
  edge := by
    rw [edge_blind k_pos nonneg le_one]
    exact h.edge

end SparseSearchToDecision.Lpn
