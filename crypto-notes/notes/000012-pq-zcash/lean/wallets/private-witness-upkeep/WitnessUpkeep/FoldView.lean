import WitnessUpkeep.FoldLookup
import Mathlib.FieldTheory.Finite.GaloisField
/-! Theorem 12(c) as one statement about the whole view, and provers that leak. -/
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace WitnessUpkeep.PaddedFoldLookup
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
/-- What the verifier sees: the messages, the last entry and the verdict of the proof system on the hidden claims. -/
noncomputable def view {K : Type} {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool) (β : F) (V : VStrat (K → F) F m) (p : Fin m → K → F) :
    (Fin m → K → F) × F × Prop :=
  let e := padRun (honest (comb T0 T1 β) z) V p
  (e, foldAll (V.chal e) (comb T0 T1 β), ∀ k, Hidden (T0 (z k)) (T1 (z k)) (∑ i, bit (z k i) * p i k) (fun i => bit (z k i))
    (fun i => p i k) β (V.chal e) (fun i => e i k) (foldAll (V.chal e) (comb T0 T1 β)))
/-- The simulator reads the table only: uniform messages, the public value, and "true". -/
noncomputable def sim {K : Type} {m : ℕ} (T0 T1 : Tab F m) (β : F) (V : VStrat (K → F) F m) (e : Fin m → K → F) :
    (Fin m → K → F) × F × Prop := (e, mle (comb T0 T1 β) (V.chal e), True)
theorem view_sim {K : Type} [Fintype K] {m : ℕ} (T0 T1 : Tab F m) (z : K → Fin m → Bool) (β : F) (V : VStrat (K → F) F m)
    (G : (Fin m → K → F) × F × Prop → Prop) : #{p | G (view T0 T1 z β V p)} = #{e | G (sim T0 T1 β V e)} := by
  refine card_bijective _ (hides T0 T1 z β V) fun p => ?_
  have : view T0 T1 z β V p = sim T0 T1 β V (padRun (honest (comb T0 T1 β) z) V p) := by
    simp only [view, sim, foldAll_eq_mle, Prod.mk.injEq, true_and, eq_iff_iff, iff_true]
    exact fun k => complete_adaptive T0 T1 z p β V k
  simp [this]
/-- The first slope depends on the index, so it leaks unpadded, or under a pad shared by two inputs. -/
theorem slope_leaks : ∃ (f : Tab F 2) (z z' : Fin 2 → Bool), delta1 f z ≠ delta1 f z' ∧
    ∀ p p' : F, (delta1 f z + p) + (delta1 f z + p) ≠ (delta1 f z + p') + (delta1 f z' + p') := by
  refine ⟨fun x => if x 0 && x 1 then 1 else 0, ![false, false], ![false, true], ?_⟩
  have a : delta1 (fun x : Fin 2 → Bool => if x 0 && x 1 then (1:F) else 0) ![false, false] = 0 := by simp [delta1, Fin.tail]
  have b : delta1 (fun x : Fin 2 → Bool => if x 0 && x 1 then (1:F) else 0) ![false, true] = 1 := by simp [delta1, Fin.tail]
  rw [a, b]
  have d : ∀ p : F, ¬ 0 = p + (1 + p) := fun p => by rw [add_left_comm, CharTwo.add_self_eq_zero]; simp
  simp [d, add_assoc, CharTwo.add_self_eq_zero]
/-- Two runs on one table and one pad, with challenges β ≠ β': the sum of the first messages tells apart any two indices
whose slopes in T1 differ. -/
theorem reuse_leaks {m : ℕ} (T0 T1 : Tab F (m+1)) (z z' : Fin (m+1) → Bool) (β β' p p' : F) (hβ : β ≠ β')
    (h : delta1 T1 z ≠ delta1 T1 z') : (delta1 (comb T0 T1 β) z + p) + (delta1 (comb T0 T1 β') z + p)
      ≠ (delta1 (comb T0 T1 β) z' + p') + (delta1 (comb T0 T1 β') z' + p') := fun e => by
  have : (β - β') * (delta1 T1 z - delta1 T1 z') = 0 := by
    simp only [delta1, comb] at e ⊢
    linear_combination e + (-(T0 (Fin.cons false (Fin.tail z)) + T0 (Fin.cons true (Fin.tail z)) + p
      + β' * (T1 (Fin.cons false (Fin.tail z)) + T1 (Fin.cons true (Fin.tail z))))
      + (T0 (Fin.cons false (Fin.tail z')) + T0 (Fin.cons true (Fin.tail z')) + p'
      + β' * (T1 (Fin.cons false (Fin.tail z')) + T1 (Fin.cons true (Fin.tail z'))))) * (two : (2:F) = 0)
  exact h (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hβ)))
/-- Without the public claim any value passes: the prover picks v. -/
theorem public_needed {m : ℕ} (R0 R1 σ : F) (z p : Fin m → F) (β : F) (r e : Fin m → F) : ∃ v, Hidden R0 R1 σ z p β r e v :=
  ⟨R0 + β * R1 + σ + ∑ i, r i * p i + ∑ i, e i * z i - ∑ i, r i * e i, by unfold Hidden; ring⟩
/-- On the table (0, 1), an index ζ outside {0, 1} passes a value that is no entry, for all challenges. -/
theorem boolean_attack (ζ p β : F) (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) :
    let T0 : Tab F 1 := fun x => bit (x 0)
    let T1 : Tab F 1 := fun _ => 0
    ∃ R0 R1 e, (∀ z, (R0, R1) ≠ (T0 z, T1 z)) ∧ ∀ r, Hidden R0 R1 (ζ * p) ![ζ] ![p] β ![r] ![e] (mle (comb T0 T1 β) ![r]) := by
  intro T0 T1
  obtain ⟨e, he⟩ := boolean_needed T0 T1 ζ p β
  refine ⟨_, _, e, fun z h => ?_, he⟩
  have h := (Prod.mk.inj h).1
  rw [← foldAll_eq_mle] at h
  revert h
  cases hz : z 0 <;> simp [T0, foldAll, fold1, bit, h0, h1, hz]
/-- The field of the page has characteristic 2 and 2^192 elements, so at m = 14 the error is 15/2^192. -/
theorem field192 : Nat.card (GaloisField 2 192) = 2 ^ 192 ∧ CharP (GaloisField 2 192) 2 := ⟨GaloisField.card 2 192 (by norm_num), inferInstance⟩
end WitnessUpkeep.PaddedFoldLookup
#print axioms WitnessUpkeep.PaddedFoldLookup.view_sim
#print axioms WitnessUpkeep.PaddedFoldLookup.slope_leaks
#print axioms WitnessUpkeep.PaddedFoldLookup.reuse_leaks
#print axioms WitnessUpkeep.PaddedFoldLookup.public_needed
#print axioms WitnessUpkeep.PaddedFoldLookup.boolean_attack
