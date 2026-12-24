import EkexMemory.Run.Model
import EKEX.Run.RoundCircuits

/-! # Circuits for the pieces of the final phase -/

noncomputable section
namespace EkexMemory
open Complexity Matrix EKEX EKEX.Run Schedule

set_option synthInstance.maxSize 2048

@[circuit] theorem onValue_apply {n : ℕ} (M) (z : Fin 8 ⊕ Fin n → 𝔽) :
    onValue M z = Sum.elim (M *ᵥ fun i => z (.inl i)) fun k => z (.inr k) := rfl

@[circuit] theorem circuit_withForms : HasCirc (fun x : Values => withForms x) (2 ^ 26) := by circuit [withForms]

@[circuit] theorem circuit_block (j : Bool) : HasCirc (fun x : Values => block j x) (2 ^ 10) := by circuit [block.eq_unfold]

@[circuit] theorem circuit_threeBlocks (j : Bool) :
    HasCirc (fun x : (Fin 4 → 𝔽) × (Fin 4 → 𝔽) × (Fin 4 → 𝔽) => threeBlocks j x.1 x.2.1 x.2.2) (2 ^ 12) := by
  have entries (x y z : Fin 4 → 𝔽) : threeBlocks j x y z = if j then ![y 0, y 1, y 2, y 3, x 0, x 1, x 2, x 3, z 0, z 1, z 2, z 3]
      else ![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3, z 0, z 1, z 2, z 3] := by
    funext k; cases j <;> fin_cases k <;> rfl
  circuit [entries]

/-- Two distances are compared by comparing one sum with a constant. -/
theorem circuit_closer {ν : ℕ} (few : ν ≤ 2 ^ 16) : HasCirc (fun x : (Fin ν → (Fin 4 → 𝔽) × 𝔽) × (Fin 4 → 𝔽) × (Fin 4 → 𝔽) =>
    leeDistance x.1 x.2.1 < leeDistance x.1 x.2.2) (2 ^ 58) := by
  choose rest total using (by decide +kernel : ∀ x : 𝔽, ∃ y : 𝔽, lee x + lee y = 26)
  have sum (u v : Fin ν → 𝔽) : ∑ i, lee (u i) < ∑ i, lee (v i) ↔ ¬∑ k : Fin ν × Bool, lee (if k.2 then v k.1 else rest (u k.1)) ≤ ν * 26 := by
    have : ∑ i, lee (u i) + ∑ i, lee (rest (u i)) = ν * 26 := by simp [← Finset.sum_add_distrib, total]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, Finset.sum_add_distrib]
    omega
  circuit [leeDistance, sum]

namespace Parameters
variable {P : Parameters} (valid : P.Valid)
include valid

theorem Valid.final_sizes : P.schedule.Sized P.last ∧ P.n P.last ≤ 6000 ∧ P.samples ≤ 2 ^ 16 ∧ P.last ≤ 127 ∧
    P.schedule.hullDim P.last ≤ 3004 ∧ P.schedule.bodyLength P.last ≤ 2 ^ 24 ∧ len (P.schedule.Past 53 P.last) ≤ 2 ^ 38 ∧
    P.schedule.marked ≤ 8 ∧ P.schedule.n P.last ≤ 6000 :=
  have sized := valid.schedule.2.1 P.last le_rfl
  ⟨sized, valid.short, valid.samples, valid.schedule.1, by have := valid.short; simp only [hullDim, Schedule.length]; omega,
    sized.bounds.2.2.2, valid.schedule.len_past le_rfl, le_rfl, valid.short⟩

/-- Whether samples can be decoded is decided by trying all 53⁴ vectors. -/
@[circuit] theorem Valid.circuit_decodable : HasCirc (fun y : Fin P.samples → (Fin 4 → 𝔽) × 𝔽 => Decodable y) (2 ^ 82) := by
  have := valid.samples
  have : Fintype.card (Fin 4 → 𝔽) ≤ 2 ^ 23 := by simp
  obtain ⟨Closer, iff⟩ : ∃ R : _ → _ → _ → Prop, ∀ (e : Fin P.samples → (Fin 4 → 𝔽) × 𝔽) y z, leeDistance e y < leeDistance e z ↔ R e y z :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have closer := circuit_closer valid.samples
  simp only [iff] at closer
  circuit [Decodable, iff]

@[circuit] theorem Valid.circuit_signsOf : HasCirc (fun z : Fin 8 ⊕ Fin (P.n P.last) → 𝔽 => signsOf z) (2 ^ 30) := by
  have := valid.short
  circuit [signsOf.eq_unfold]

@[circuit] theorem Valid.samples_answer : Samples (fun x : Matrix (Fin 8) (Fin 8) 𝔽 × Code 53 (Fin 8 ⊕ Fin (P.n P.last)) ×
    (Fin (P.n P.last) → Bool) => answerLaw x.1 x.2.1 x.2.2) (2 ^ 76) := by
  have := valid.short
  circuit [answerLaw, carrying]

@[circuit] theorem Valid.samples_extended : Samples (fun x : Bool × Code 53 (Fin 8 ⊕ Fin (P.n P.last)) => extended x.1 x.2) (2 ^ 74) := by
  have := valid.short
  circuit [extended]

@[circuit] theorem Valid.samples_finalCode :
    Samples (fun x : Bool × (Fin (P.n P.last) → Bool) × Answer (P.n P.last) => finalCode x.1 x.2.1 x.2.2) (2 ^ 76) := by
  have := valid.short
  circuit [finalCode, carrying]

@[circuit] theorem Valid.samples_idealCodes : Samples (fun stage => idealCodes (P := P) stage) (2 ^ 80) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  have : Samples (fun _ : Unit => P.freshAnswer) (2 ^ 78) := by circuit [freshAnswer, roundLaw, codeLaw, ofHull]
  circuit [idealCodes, lastLaw]

@[circuit] theorem Valid.circuit_member :
    HasCirc (fun x : (Bool → Values) × (Bool → Fin (P.n P.last) → Bool) => member x.1 x.2) (2 ^ 32) := by
  have := valid.short
  circuit [member.eq_unfold]

@[circuit] theorem Valid.circuit_viewOf : HasCirc (fun x : P.Answered × Code 53 (Twelve (P.n P.last)) × Closing ×
    (Bool → Fin (P.n P.last) → Bool) × (Fin P.samples → Sample (P.n P.last)) × Spoken P.last × Bool =>
      viewOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) (2 ^ 64) := by
  obtain ⟨sized, _, _, _, _, _, _, _, _⟩ := valid.final_sizes
  circuit [viewOf, cosetsOf, sampleOf]

end Parameters
end EkexMemory
