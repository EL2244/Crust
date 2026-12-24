import OneUnknown.Statements
import OneUnknown.Rounding.Repair

/-!
# LWR has always had a dither (Proposition 4.1)

If an LWR secret ends in 1, then the last column of the matrix is a dither for the others. Subtracting it from the
labels leaves LWE samples with interval errors.
-/

noncomputable section
namespace OneUnknown
open Matrix

variable {n q k p : ℕ} [NeZero q] [NeZero k] [NeZero p] {ι : Type} [Fintype ι]

/-- Add a uniform `c`, round, and subtract `c` again. The effect is to add interval errors, whatever the signal `y`. -/
theorem dither (hq : q = k * p) (o : ℤ) (y : ι → ZMod q) (F : (ι → ZMod q) → ℝ) :
    𝔼 c : ι → ZMod q, F (lift q k ∘ roundTo p o ∘ (y + c) - c) =
      𝔼 e ← (modulo q (roundingError k p o)).iid ι, F (y + e) :=
  calc _ = 𝔼 x : ι → ZMod q, F (lift q k ∘ roundTo p o ∘ x - (x - y)) := by
        rw [← ex_sub_right y]
        simp only [add_sub_cancel]
    _ = _ := by
      rw [← labels_first hq o fun x w => F (lift q k ∘ w - (x - y))]
      fix e w
      congr 1
      abel

/-- Take the last column off the matrix, and subtract it from the labels. -/
def removeDither (k : ℕ) (x : Matrix ι (Fin (n + 1)) (ZMod q) × (ι → ZMod p)) : Samples ι (Fin n) q :=
  (of fun i => Fin.init (x.1 i), lift q k ∘ x.2 - fun i => x.1 i (Fin.last n))

theorem removeDither_real (hq : q = k * p) (o : ℤ) (s : Fin n → ZMod q) :
    (rounded p o (.pure (0 : ι → ZMod q)) (Fin.snoc s 1)).map (removeDither k) =
      samples ((modulo q (roundingError k p o)).iid ι) s := by
  refine Law.ext' fun F => ?_
  show 𝔼 A' : _, F (removeDither k (A', roundTo p o ∘ (A' *ᵥ Fin.snoc s 1 + 0))) = 𝔼 A : _, 𝔼 e ← _, F (A, A *ᵥ s + e)
  rw [← ex_widen 0]
  fix A
  rw [← dither hq o (A *ᵥ s) fun b => F (A, b)]
  fix c
  rw [widen_mulVec]
  congr 1
  ext <;> simp [removeDither, widen, Fin.init]

/-- **Proposition 4.1.** -/
theorem converse : Converse := by
  intro n m q k p _ _ _ o hq
  have := fact_le_of_eq_mul hq
  rw [searchLWR_eq, searchLWE_eq]
  refine .intro (fun D x => (D (removeDither k x)).map (Fin.snoc · 1)) (by program; cost) fun D ε h => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h q.cast_nonneg)
  rw [search, search, unif_snoc, Law.ex_bind, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun s => ?_
  -- Count only the secrets that end in 1.
  rw [Law.ex_map, ex_unif, ZMod.card, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne q)), ← removeDither_real hq]
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Law.mass_nonneg _ _) (Finset.mem_univ 1))
  exact mass_le_mass_map _ (fun y => (Fin.snoc y 1 : Fin (n + 1) → ZMod q)) rfl

end OneUnknown
