import AddingPhases.Circuits.Coins
import AddingPhases.Definitions.Decoding
import Shared.Cryptography.Noise.FixedWeight

/-!
# Tests of the definitions behind Theorem 3.1

That the output probabilities of a circuit add up to one is `Circuit.sum_prob`.
-/

noncomputable section
namespace AddingPhases
open Complexity Cryptography Matrix Shared.Quantum

/-- Without queries, our depth is the library's. -/
theorem fitsInLayers_iff_depthAtMost {N ι : Type} {kind : N → OracleKind} (C : QCircuit (gatesOn 3) ι) (d : ℕ) :
    FitsInLayers (kind := kind) (C.map .gate) d ↔ C.DepthAtMost d := by
  let e : Fin C.length ≃ Fin (C.map (β := Gate kind ι) .gate).length := finCongr (List.length_map _).symm
  have get (i) : (C.map (β := Gate kind ι) .gate).get (e i) = .gate (C.get i) := List.getElem_map ..
  have overlap (g h : PlacedGate (gatesOn 3) ι) :
      (Gate.qubits (kind := kind) (.gate g) ∩ Gate.qubits (kind := kind) (.gate h)).Nonempty ↔ ∃ a b, g.wires a = h.wires b :=
    ⟨fun ⟨_, ⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha.trans hb.symm⟩, fun ⟨a, b, same⟩ => ⟨_, ⟨a, same⟩, b, rfl⟩⟩
  simp only [FitsInLayers, e.surjective.forall, get, overlap, Gate.layers]
  exact ⟨fun ⟨start, ends, order⟩ => ⟨fun i => ⟨start (e i), ends i⟩, order⟩,
    fun ⟨layer, order⟩ => ⟨fun i => layer (e.symm i), fun i => (layer i).2, order⟩⟩

/-- The hypotheses of Theorem 3.1 can be met, without oracles. With one position, one check and one error, the syndrome is the
matrix itself, and one gate notices this. -/
theorem exists_distinguisher : ∃ D : Circuit ∅ (Instance 1 1) F2, D.Within 5 2 ∧ advantage 1 (D.prob · 1) = 1 / 2 := by
  obtain ⟨D, within, prob⟩ := exists_circuit (K := ∅) (kind := Empty.elim) (·.elim) (.pure ())
    fun _ _ => Computes.gate fun I : Instance 1 1 => if I.2 = I.1 0 then 1 else 0
  have accepts (I : Instance 1 1) : D.prob I 1 = if I.2 = I.1 0 then 1 else 0 := (prob I 1).trans (by simp [Law.mass_pure])
  have syndromes (A : Matrix (Fin 1) (Fin 1) F2) : (fixedWeight 1 1).pr (fun e => A *ᵥ e = A 0) = 1 :=
    Law.pr_eq_one_iff.2 fun e he => by
      rw [mem_support_fixedWeight le_rfl] at he
      revert A e; decide
  refine ⟨D, by simpa using within, ?_⟩
  simp only [advantage, syndromeDecoding, Law.ex_bind, Law.ex_map, ex_unif_pair, accepts]
  simp only [← Law.pr_eq, syndromes, pr_unif_eq]
  norm_num

/-- A distinguisher that reads only the matrix has no advantage. -/
theorem advantage_of_ignoring_syndrome {n r t : ℕ} (accepts : Matrix (Fin r) (Fin n) F2 → ℝ) :
    advantage t (fun I : Instance n r => accepts I.1) = 0 := by
  simp only [advantage, syndromeDecoding, Law.ex_bind, Law.ex_map, ex_unif_pair, Law.ex_const, sub_self, abs_zero]

/-- A decoder that ignores its input does no better than guessing. -/
theorem success_of_blind_guess {n r t : ℕ} (htn : t ≤ n) (guess : Law (Str n)) :
    success (r := r) t (fun _ => guess.mass) ≤ 1 / n.choose t := by
  simp only [success, syndromeDecoding, Law.ex_bind, Law.ex_map, Law.ex_const]
  rw [Law.ex_eq_sum_mass]
  simp only [mul_comm _ (guess.mass _), ← Law.ex_eq_sum_mass]
  exact guess.ex_le_const fun e => by rw [mass_fixedWeight htn]; split_ifs <;> simp

/-- A decoder sees only the matrix and the syndrome, so it fails if there are many more error vectors than syndromes. -/
theorem success_le_of_few_checks {K : Set OracleKind} {n r t : ℕ} (htn : t ≤ n) (R : Circuit K (Instance n r) (Str n)) :
    success t R.prob ≤ 2 ^ r / n.choose t := by
  have nonneg (I y) : 0 ≤ R.prob I y := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => outcomeProb_nonneg ..
  simp only [success, syndromeDecoding, Law.ex_bind, Law.ex_map]
  refine Law.ex_le_const _ fun A => ?_
  calc _ ≤ ∑ e, 1 / (n.choose t : ℝ) * ∑ s, R.prob (A, s) e := by
        rw [Law.ex_eq_sum_mass]
        refine Finset.sum_le_sum fun e _ => mul_le_mul ?_ (Finset.single_le_sum (f := fun s => R.prob (A, s) e)
          (fun s _ => nonneg _ _) (Finset.mem_univ _)) (nonneg _ _) (by positivity)
        rw [mass_fixedWeight htn]; split_ifs <;> simp
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp [Circuit.sum_prob, div_eq_inv_mul]

end AddingPhases
