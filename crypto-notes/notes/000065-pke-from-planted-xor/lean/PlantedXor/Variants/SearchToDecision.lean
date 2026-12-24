import PlantedXor.Statements
import PlantedXor.Variants.Basic
import Shared.Cryptography.Noise.SearchToDecision

/-!
# Finding the summands, given a distinguisher (Lemma 9.3(c))

A distinguisher predicts random parities of the solution, and the Goldreich–Levin algorithm then finds it. The library has
this reduction for any law of the solution. What remains is to bound its cost.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix

variable {L M t S k : ℕ} {ε : ℝ}

/-- The reduction with its exact size and advantage. -/
theorem SearchHard.decisionHard (h : SearchHard L M t (glSize M (S + 2 * L * (M + 1)) k) ε) (pos : 0 < k) :
    DecisionHard L M t S (2 * glError M k ε) := by
  have decision := Noise.search_to_decision (ι := Fin L) (κ := Fin M) (ρ := fixedWeight M t) (z := fun _ => ())
    (s := fun z => z) (e := fun _ => 0) (S := S) (ε := ε) (fun A small => by
      simp only [Fintype.card_fin] at small
      simp only [add_zero]
      exact le_of_eq_of_le (Law.ex_comm (fixedWeight M t) (unif (Matrix (Fin L) (Fin M) F2)) _)
        (h (fun x => A ((), x)) (small.comp_proj ((IsProj.const ()).prodMk .id)))) pos
  simp only [add_zero, Fintype.card_fin] at decision
  have forget := decision.map_proj (f := Prod.snd) IsProj.id.snd
  rw [Law.prod_map_snd] at forget
  rw [DecisionHard, Variants.planted_eq]
  exact forget

/-- **Lemma 9.3(c).** -/
theorem search_to_decision : SearchToDecision := by
  refine ⟨25, fun L M t S k two _ pos hard => ?_⟩
  rcases L.eq_zero_or_pos with rfl | long
  · exact (Indist.of_eq (Subsingleton.elim _ _)).mono le_rfl (by positivity)
  have strings : M ≤ M * k := Nat.le_mul_of_pos_right _ pos
  have precision : k ≤ M * k := Nat.le_mul_of_pos_left _ (by omega)
  have large : 2 ≤ M * k := two.trans strings
  -- The number of parities that are tried for each bit of the solution.
  have parities : M * (4 * k) ^ 2 + 3 ≤ (M * k) ^ 7 :=
    calc _ ≤ 2 ^ 5 * (M * k) ^ 2 := by nlinarith only [precision, large]
      _ ≤ (M * k) ^ 5 * (M * k) ^ 2 := by gcongr
      _ = _ := by ring
  have size : glSize M (S + 2 * L * (M + 1)) (4 * k) ≤ (S + L * M) * (M * k) ^ 25 :=
    calc _ ≤ M * k * ((M * k) ^ 21 * (7 * (S + L * M)) + ((M * k) ^ 7) ^ 3 * (S + L * M)) := by
          unfold glSize
          gcongr ?_ * (?_ * ?_ + ?_)
          · exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 7 ≤ 21))
          · nlinarith only [long, two]
          · grw [parities]
            exact Nat.le_mul_of_pos_right _ (by positivity)
      _ = (S + L * M) * (M * k) ^ 22 * 2 ^ 3 := by ring
      _ ≤ (S + L * M) * (M * k) ^ 22 * (M * k) ^ 3 := by gcongr
      _ = _ := by ring
  have error : (2 ^ 3 * k * (M * (4 * k) ^ 2 + 1) : ℝ) ≤ (M * k) ^ 25 := mod_cast
    calc 2 ^ 3 * k * (M * (4 * k) ^ 2 + 1) ≤ (M * k) ^ 17 * (M * k) * (M * k) ^ 7 := by gcongr <;> omega
      _ = (M * k) ^ 25 := by ring
  refine Indist.mono (SearchHard.decisionHard (Unpredictable.mono hard size le_rfl) (by omega)) le_rfl ?_
  have second : 2 * (M * (4 * k : ℝ) ^ 2 + 1) * (1 / (M * k : ℝ) ^ 25) ≤ 1 / (4 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have quarter : (1 / k : ℝ) = 4 * (1 / (4 * k)) := by field_simp
  rw [glError, quarter]
  push_cast
  linarith

end PlantedXor
