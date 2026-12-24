import PlantedClique.Companion.Numerals
import PlantedClique.Companion.Hypergraphs
import PlantedClique.TensorPca.Solvers
import CliqueToHypergraph.Sanity.Numerals
import CliqueToHypergraph.Theorems.TensorPca

/-!
# From planted clique to tensor PCA

The reduction is Theorem 1.3 of the companion note, and is proved in the project `planted-clique-to-tensor-pca`. Here we only
check that the two papers speak of the same problem, although their circuits write negative numbers differently.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Companion Complexity Filter Finset MeasureTheory

variable {P n S : ℕ}

/-- Almost surely no entry of an instance is a multiple of `1 / c`. -/
theorem Companion.ae_endless (σ : ℝ) (x : Fin n → ℝ) {c : ℝ} (nonzero : c ≠ 0) :
    ∀ᵐ G ∂stdGaussian (Fin P → Fin n), ∀ I (z : ℤ), spiked σ x G I * c ≠ z := by
  refine ae_all_iff.2 fun I => ae_all_iff.2 fun z => ?_
  filter_upwards [Measure.ae_eval_ne (fun _ => stdNormal) I (z / c - σ * ∏ j, x (I j))] with G other hit
  exact other (eq_sub_of_add_eq' (eq_div_of_mul_eq nonzero hit))

/-- A circuit in two's complement, with its inputs and outputs translated. -/
def Companion.translated (A : ((Fin P → Fin n) → Numeral S) → Fin n → Numeral S)
    (T : (Fin P → Fin n) → CliqueToHypergraph.Numeral (S + 1)) (v : Fin n) : CliqueToHypergraph.Numeral (S + 1) :=
  toMagnitude (A (fun I => toComplement (T I)) v)

/-- Its size is that of writing `n` numbers, running the circuit, and reading `n ^ P` numbers. -/
theorem Companion.hasCirc_translated {A : ((Fin P → Fin n) → Numeral S) → Fin n → Numeral S} (circ : HasCirc A S) :
    HasCirc (translated A) (n * (2 * (S + 1) * (2 * S + 4)) + (S + n ^ P * (2 * S))) := by
  have read : HasCirc (fun (T : (Fin P → Fin n) → CliqueToHypergraph.Numeral (S + 1)) I => toComplement (T I)) _ :=
    .pi_const fun I => hasCirc_toComplement.comp_proj (.apply I)
  have write : HasCirc (fun (y : Fin n → Numeral S) v => toMagnitude (y v)) _ :=
    .pi_const fun v => hasCirc_toMagnitude.comp_proj (.apply v)
  exact (write.comp (circ.comp read)).mono (by simp)

/-- A solver in two's complement gives a polynomially larger one that reads and writes signs and absolute values. -/
theorem Companion.solvable {σ : ℝ} {W : ℕ} (h : PcaSolvable P n σ S)
    (size : n * (2 * (S + 1) * (2 * S + 4)) + (S + n ^ P * (2 * S)) + 1 ≤ W) :
    CliqueToHypergraph.PcaSolvable P n σ W 0.95 := by
  obtain ⟨f, circ, often⟩ := h
  have measurable := circ.measurable
  obtain ⟨A, small, computes⟩ := circ
  -- For every secret, the translated circuit almost surely gives the same answer as `f`.
  have same (x : Fin n → ℝ) : ∀ᵐ G ∂stdGaussian (Fin P → Fin n),
      f (spiked σ x G) = fun v => (translated A (fun I => .of (S + 1) (spiked σ x G I)) v).value := by
    filter_upwards [ae_endless σ x (c := 2 ^ (S + 1)) (by positivity)] with G endless
    simp only [translated, value_toMagnitude, fun I => toComplement_of (endless I), ← computes]
  refine pcaSolvable_of_fewer_digits (by omega) ((hasCirc_translated small).mono (by omega)) (often.trans_eq ?_)
  -- So, by Fubini's theorem, it succeeds with the same probability.
  rw [pcaSuccess, measureReal_prod (by measurable_set), measureReal_prod (measurableSet_overlaps σ (translated A))]
  exact integral_congr fun x => measureReal_congr ((same x).mono fun _ => congrArg (Aligned x))

/-- **Theorem 1.3 of the companion note,** in the words of this paper. -/
theorem tensor_pca_from_planted_clique : TensorPcaFromPlantedClique := fun assumption P order σ nonneg small C => by
  obtain ⟨K, size⟩ : ∃ K, ∀ n, 2 ≤ n →
      n * (2 * (n ^ C + 1) * (2 * n ^ C + 4)) + (n ^ C + n ^ P * (2 * n ^ C)) + 1 ≤ n ^ K := by
    apply Exists.intro
    intro n large
    poly_size
  filter_upwards [clique_to_tensor_pca (same_assumption assumption) P order σ nonneg small K, eventually_ge_atTop 2]
    with n hard large found
  exact hard (solvable found (size n large))

end PlantedClique
