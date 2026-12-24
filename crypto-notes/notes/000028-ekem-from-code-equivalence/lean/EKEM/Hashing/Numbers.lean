import EKEM.Hashing.Oracle

/-! # Integers read from a uniform string -/

noncomputable section
namespace EKEM
open Function

/-- Integers that are read from disjoint places of a uniform string are uniform and independent. -/
theorem ex_numbers {L k a M : ℕ} [NeZero M] (hM : M = 2 ^ k) (place : ℕ → ℕ → ℕ)
    (fits : ∀ i < a, ∀ b < k, place i b < L)
    (inj : ∀ i < a, ∀ b < k, ∀ i' < a, ∀ b' < k, place i b = place i' b' → i = i' ∧ b = b') (φ : (Fin a → ℕ) → ℝ) :
    (unif (Chunk L)).ex (fun c => φ fun i => number (first k fun b => padded c.toList (place i b))) =
      (unif (Fin a → Fin M)).ex fun v => φ fun i => v i := by
  let e (p : Fin a × Fin k) : Fin L := ⟨place p.1 p.2, fits _ p.1.2 _ p.2.2⟩
  have he : Injective e := fun p q h => by
    simpa only [Prod.ext_iff, Fin.ext_iff] using inj _ p.1.2 _ p.2.2 _ q.1.2 _ q.2.2 (congrArg Fin.val h)
  let read (c : Fin a × Fin k → Bool) (i : Fin a) : Fin M :=
    ⟨number (Chunk.toList fun b => c (i, b)), (number_lt _).trans_eq (by rw [Chunk.length_toList, hM])⟩
  have bij : Bijective read := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun c c' h => funext fun p => ?_, by simp [hM, pow_mul']⟩
    exact congrFun (Chunk.toList_inj.1 (number_inj (by simp) (congrArg Fin.val (congrFun h p.1)))) p.2
  rw [← ex_unif_comp (law_bijective bij), ← ex_unif_comp (law_restrict (Ω := Bool) he)]
  exact Law.ex_congr _ fun c => congrArg φ <| funext fun i => congrArg number <|
    Chunk.first_eq_toList fun b => Chunk.padded_toList c _

end EKEM
