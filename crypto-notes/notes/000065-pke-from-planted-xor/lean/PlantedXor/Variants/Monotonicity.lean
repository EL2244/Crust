import PlantedXor.Variants.Basic
import PlantedXor.Variants.Enlarging

/-! # Monotonicity (Lemma 9.3(a)) -/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Matrix

variable {L L' M M' t k S : ℕ} {ε : ℝ}

namespace Variants

/-- An instance as the list of its strings, and their sum. -/
def asStrings (L M : ℕ) : Instance L M ≃ (Fin M → Str L) × Str L := (of.symm.trans (.piComm _)).prodCongr (.refl _)

theorem planted_map_asStrings : (planted L M t).map (asStrings L M) = plantedSum (Str L) M t := by
  have columns : law (col : Matrix (Fin L) (Fin M) F2 → _) = unif (Fin M → Str L) :=
    law_bijective (of.symm.trans (.piComm _)).bijective
  rw [plantedSum, ← columns, law_bind]
  simp only [planted, withSolution, syndromeDecoding, Law.bind_map, Law.map_map]
  refine Law.bind_congr _ fun H => Law.map_congr _ fun z => Prod.ext rfl ?_
  simp [asStrings, mulVec_eq_sum, col]

/-- The problem does not depend on how the table is written down. -/
theorem decisionHard_iff : DecisionHard L M t S ε ↔ plantedSum (Str L) M t ≈[S, ε] unif _ := by
  have free {m n : ℕ} : IsProj fun x : Matrix (Fin m) (Fin n) F2 × Str L => (x.1ᵀ, x.2) := by fun_prop
  rw [← planted_map_asStrings, ← law_bijective (asStrings L M).bijective]
  exact ⟨fun h => Indist.map_proj h free, fun h => h.map_proj (f := (asStrings L M).symm) free⟩

theorem isShift_enlargeWith (new : Fin M' → Str L) (σ : Equiv.Perm (Fin M')) :
    IsShift fun x : (Fin M → Str L) × Str L => enlargeWith k new σ x :=
  (IsProj.isShift (by unfold overlay; fun_prop)).prodMk (by fun_prop)

end Variants

open Variants in
/-- **Lemma 9.3(a).** The problem stays hard with shorter strings, with more strings, and with one more summand for each
new string. -/
theorem DecisionHard.larger (h : DecisionHard L M t S ε) (weight : t ≤ M) (short : L' ≤ L) (room : M + k ≤ M') :
    DecisionHard L' M' (t + k) S ε := by
  let coins := (unif (Fin M' → Str L')).prod (unif (Equiv.Perm (Fin M')))
  have enlarged := indist_of_shifts (decisionHard_iff.1 (h.shorter short)) coins (f := fun x ω => enlargeWith k ω.1 ω.2 x)
    fun ω => isShift_enlargeWith ω.1 ω.2
  have eq : (fun x : (Fin M → Str L') × Str L' => coins.map fun ω => enlargeWith k ω.1 ω.2 x) = enlarge M' k := rfl
  rw [eq, plantedSum_bind_enlarge weight room, unif_bind_enlarge (by omega)] at enlarged
  exact decisionHard_iff.2 enlarged

end PlantedXor
