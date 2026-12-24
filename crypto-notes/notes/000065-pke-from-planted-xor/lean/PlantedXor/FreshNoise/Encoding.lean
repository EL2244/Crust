import PlantedXor.FreshNoise.Codewords
import PlantedXor.Variants.Enlarging
import Shared.Cryptography.Noise.UniformMatrices
import Shared.LinearAlgebra.RankNormalForm
import Shared.Probability.Triangular

/-!
# Encoding an instance of planted XOR (Lemma 16.1, Step 1)

Encode each string of the instance as a noisy codeword. If the last string is uniform, the results are independent noisy
codewords. If it is the sum of a few of the others, then by linearity its encoding is the sum of theirs, plus a little
more noise. This file has the identities between laws that say so.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Finset

variable {K K' V : Type} [Fintype K] [Fintype K'] [AddCommGroup V] [Module F2 V] {M t : ℕ}

/-- Draws a code from `𝓛`, and encodes every string with fresh noise from `χ`. -/
def encodeInstance (𝓛 : Law (K → V)) (χ : Law V) (x : (Fin M → K → F2) × (K → F2)) : Law ((Fin M → V) × V) :=
  𝓛.bind fun L => χ.bind fun E₀ => (χ.iid (Fin M)).map fun E => (fun i => codeword L (x.1 i) + E i, codeword L x.2 + E₀)

/-- Rows `T`, and the sum of `t` secret rows plus the sum of `t + 1` samples of noise. The rows may depend on the secret `z`
and on the noise `E`. -/
def withNoisySum (χ : Law V) (t : ℕ) (rows : Str M → (Fin M → V) → Law (Fin M → V)) : Law ((Fin M → V) × V) :=
  χ.bind fun E₀ => (fixedWeight M t).bind fun z => (χ.iid (Fin M)).bind fun E =>
    (rows z E).map fun T => (T, codeword T z + (codeword E z + E₀))

/-- The rows that `z` chooses are uniform codewords with the noise `E`, and the others are those of `W`. -/
def chosenRows (L : K → V) (W : Fin M → V) (z : Str M) (E : Fin M → V) : Law (Fin M → V) :=
  law fun (H : Fin M → K → F2) i => if z i = 0 then W i else codeword L (H i) + E i

/-- A uniform instance gives independent noisy codewords. -/
theorem unif_bind_encodeInstance (𝓛 : Law (K → V)) (χ : Law V) : (unif _).bind (encodeInstance (M := M) 𝓛 χ) =
    𝓛.bind fun L => ((noisyCodeword χ L).iid (Fin M)).bind fun W => (noisyCodeword χ L).map fun y => (W, y) := by
  refine Law.ext' fun φ => ?_
  simp only [iid_noisyCodeword]
  simp only [encodeInstance, noisyCodeword, Law.ex_bind, Law.ex_map, ex_law, ex_unif_pair]
  simp only [Law.ex_comm (unif (K → F2))]
  simp only [Law.ex_comm (unif (Fin M → K → F2))]
  exact Law.ex_congr _ fun L => Law.ex_comm _ _ _

theorem ex_redraw {J A : Type} [Finite J] (μ : Law A) (P : J → Prop) [DecidablePred P] (φ : (J → A) → ℝ) :
    ((μ.iid J).ex fun y => (μ.iid J).ex fun x => φ fun i => if P i then y i else x i) = (μ.iid J).ex φ :=
  (Law.ex_comm _ _ _).trans (congrArg (Law.ex · φ) (Law.pi_resample (fun _ => μ) P))

/-- The string and the noise of a row that is not chosen occur nowhere else, so that row may be drawn separately. -/
theorem ex_chosenRows (L : K → V) (χ : Law V) (z : Str M) (E₀ : V) (φ : (Fin M → V) × V → ℝ) :
    (((noisyCodeword χ L).iid (Fin M)).ex fun W => (χ.iid (Fin M)).ex fun E =>
      (chosenRows L W z E).ex fun T => φ (T, codeword T z + (codeword E z + E₀))) =
    (χ.iid (Fin M)).ex fun E => (unif (Fin M → K → F2)).ex fun H =>
      φ (fun i => codeword L (H i) + E i, codeword L (∑ i, z i • H i) + E₀) := by
  simp only [iid_noisyCodeword, chosenRows, Law.ex_bind, ex_law, unif_fun (Fin M) (K → F2)]
  refine Eq.trans (Law.ex_congr _ fun E' => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun E => ?_))
    (ex_redraw χ (z · = 0) _)
  refine Eq.trans (Law.ex_congr _ fun H' => Law.ex_congr _ fun H => ?_) (ex_redraw (unif (K → F2)) (z · = 0) _)
  refine congrArg φ (Prod.ext (funext fun i => by by_cases h : z i = 0 <;> simp [h]) ?_)
  simp only [← add_assoc, add_left_inj, codeword_apply _ z, map_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases h : z i = 0 <;> simp [h, add_add_cancel_right]

/-- A planted instance gives noisy codewords and a noisy sum of a few of them. -/
theorem plantedSum_bind_encodeInstance (𝓛 : Law (K → V)) (χ : Law V) :
    (plantedSum (K → F2) M t).bind (encodeInstance 𝓛 χ) =
      𝓛.bind fun L => ((noisyCodeword χ L).iid (Fin M)).bind fun W => withNoisySum χ t (chosenRows L W) := by
  refine Law.ext' fun φ => ?_
  simp only [plantedSum, encodeInstance, withNoisySum, Law.ex_bind, Law.ex_map]
  simp only [Law.ex_comm (unif (Fin M → K → F2))]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun L => ?_)
  simp only [Law.ex_comm ((noisyCodeword χ L).iid (Fin M)) χ,
    Law.ex_comm ((noisyCodeword χ L).iid (Fin M)) (fixedWeight M t), ex_chosenRows]
  exact Law.ex_comm _ _ _

/-! ## The chosen rows

The noise of a chosen row occurs again in the sum, so the code does not hide that row. The uniform generators `K'` do. -/

/-- The coefficients of the uniform generators in the rows that `z` chooses. -/
def chosenBlock (z : Str M) (H : Fin M → K ⊕ K' → F2) : Matrix {i // z i ≠ 0} K' F2 := Matrix.of fun i k => H i.1 (.inr k)

/-- These coefficients are nearly always linearly independent. -/
theorem pr_chosenBlock_dependent (z : Str M) :
    ((unif (Fin M → K ⊕ K' → F2)).pr fun H => ¬LinearIndependent F2 (chosenBlock z H).row) ≤
      2 ^ hammingNorm z / 2 ^ Fintype.card K' := by
  classical
  have uniform : law (chosenBlock (K := K) (K' := K') z) = unif (Matrix {i // z i ≠ 0} K' F2) :=
    law_restrict₂ Subtype.val_injective Sum.inr_injective
  have rare := Noise.pr_dependent_rows (F := F2) (ι := {i // z i ≠ 0}) (κ := K')
  have rows : Fintype.card {i // z i ≠ 0} = hammingNorm z := Fintype.card_subtype _
  rw [← uniform, pr_law, rows, ZMod.card, Nat.cast_ofNat] at rare
  refine le_trans (Law.pr_mono _ fun H => mt fun independent => ?_) rare
  exact Fintype.linearIndependent_iff.2 fun s zero =>
    congrFun (independent s (by rwa [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]))

variable [Finite V]

/-- Then the uniform generators give the chosen rows independent uniform values. -/
theorem law_of_chosenBlock {z : Str M} {H : Fin M → K ⊕ K' → F2} (independent : LinearIndependent F2 (chosenBlock z H).row)
    (L : K → V) (E : Fin M → V) :
    (law fun (p : (K' → V) × (Fin M → V)) i => if z i = 0 then p.2 i else codeword (Sum.elim L p.1) (H i) + E i) =
      unif (Fin M → V) := by
  classical
  let linear (p : (K' → V) × (Fin M → V)) (i : Fin M) : V := if z i = 0 then p.2 i else codeword p.1 fun k => H i (.inr k)
  let constant (i : Fin M) : V := if z i = 0 then 0 else codeword L (fun k => H i (.inl k)) + E i
  have onto : Function.Surjective linear := by
    intro T
    obtain ⟨f, hf⟩ := independent.exists_linearMap_apply_eq fun i => T i
    refine ⟨(fun k => f (Pi.single k 1), T), funext fun i => ite_eq_left_iff.2 fun chosen => ?_⟩
    have value := hf ⟨i, chosen⟩
    rw [pi_eq_sum_univ' ((chosenBlock z H).row _)] at value
    simpa [codeword_apply, chosenBlock] using value
  have uniform : law linear = unif (Fin M → V) :=
    Noise.law_additive (fun p p' => funext fun i => by by_cases h : z i = 0 <;> simp [linear, h, add_codeword]) onto
  rw [← law_add_right constant, ← law_comp uniform (· + constant)]
  refine law_congr fun p => funext fun i => ?_
  by_cases h : z i = 0
  · simp [constant, linear, h]
  · simp only [constant, linear, Pi.add_apply, h, ite_false, codeword_sumElim]
    abel

/-- So the chosen rows are nearly uniform, whatever their noise is. -/
theorem close_chosenRows (𝓛 : Law (K → V)) (z : Str M) (E : Fin M → V) :
    Close (2 ^ hammingNorm z / 2 ^ Fintype.card K')
      (((appendUniform K' 𝓛).prod (unif (Fin M → V))).bind fun p => chosenRows p.1 p.2 z E) (unif (Fin M → V)) := by
  have reorder : (((appendUniform K' 𝓛).prod (unif (Fin M → V))).bind fun p => chosenRows p.1 p.2 z E) =
      𝓛.bind fun L => (unif (Fin M → K ⊕ K' → F2)).bind fun H => law fun (p : (K' → V) × (Fin M → V)) i =>
        if z i = 0 then p.2 i else codeword (Sum.elim L p.1) (H i) + E i := by
    refine Law.ext' fun φ => ?_
    simp only [appendUniform, chosenRows, Law.ex_bind, Law.ex_prod, ex_law, ex_unif_pair]
    simp only [Law.ex_comm (unif (Fin M → K ⊕ K' → F2))]
  rw [reorder, ← Law.bind_const 𝓛 (unif (Fin M → V)), ← Law.bind_const (unif (Fin M → K ⊕ K' → F2)) (unif (Fin M → V))]
  refine Close.bind _ fun L => Close.mono ?_ (pr_chosenBlock_dependent (K := K) (K' := K') z)
  exact Close.of_bad _ fun H good => law_of_chosenBlock (not_not.1 good) L E

theorem close_withNoisySum (𝓛 : Law (K → V)) (χ : Law V) (le : t ≤ M) : Close (2 ^ t / 2 ^ Fintype.card K')
    (((appendUniform K' 𝓛).prod (unif (Fin M → V))).bind fun p => withNoisySum χ t (chosenRows p.1 p.2))
    (withNoisySum χ t fun _ _ => unif _) := by
  have inside (μ : Law ((K ⊕ K' → V) × (Fin M → V))) : (μ.bind fun p => withNoisySum χ t (chosenRows p.1 p.2)) =
      withNoisySum χ t fun z E => μ.bind fun p => chosenRows p.1 p.2 z E := by
    refine Law.ext' fun φ => ?_
    simp only [withNoisySum, Law.ex_bind, Law.ex_map]
    simp only [Law.ex_comm μ]
  rw [inside]
  refine Close.bind _ fun E₀ => Close.bind_support _ fun z mem => Close.bind _ fun E => Close.map ?_ _
  exact (mem_support_fixedWeight le).1 mem ▸ close_chosenRows 𝓛 z E

end PlantedXor
