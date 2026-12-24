import CliqueCounting.Batching.Grid
import CliqueCounting.Model

/-!
# Computing the kept pairs and the batches

Everything is computed directly from its definition. No care is taken, since time `n ^ 4` is within every budget that occurs.
Instead of adding vertices until their number is a power of `q`, we place the given ones at different points of the grid.
-/

namespace CliqueCounting

open Complexity.WordRAM Finset Grid
open Fintype (card)
open scoped Classical

variable {α j : ℝ} {δ : ℚ} {U L : ℕ → Type} [∀ n, Stored (U n)] [∀ n, Stored (L n)] [∀ n, Fintype (U n)] [∀ n, Fintype (L n)]

/-- The batching keeps `O(n ^ a)` pairs, has `O(n ^ b)` batches, and can be computed within the budget. -/
structure Computed (α : ℝ) (P : ∀ n, Batching (U n) (L n)) (a b : ℝ) : Prop where
  kept : Dim α (fun n => {p // (P n).Kept p}) a
  batches : Dim α L b
  isKept : Testable (time α) fun n => (P n).Kept
  label : Lookup (time α) fun n => (P n).label

namespace Grid

variable {T m : ℕ → ℕ} (hm : Short T m)

private theorem radius_le (lt : δ < 1) (m : ℕ) : ⌊(κ δ * m : ℝ)⌋₊ ≤ m :=
  Nat.floor_le_of_le (mul_le_of_le_one_left m.cast_nonneg (by exact_mod_cast show δ / 2 ≤ 1 by linarith))

include hm

theorem lookup_sqDist : Lookup T fun n (p : Point δ (m n) × Point δ (m n)) => sqDist p.1 p.2 :=
  Lookup.self.map_short hm fun hm h => hm.sum _ (by fast)

theorem testable_kept : Testable T fun n (p : Point δ (m n) × Point δ (m n)) => Kept p := by
  refine ((Testable.rat_le (.const hm.fast) (lookup_sqDist hm) (μ δ + κ δ / 2) 1).not.and
    (Testable.rat_le (lookup_sqDist hm) (.const hm.fast) 1 (μ δ - κ δ / 2)).not).not.congr fun n p => ?_
  rw [Kept, le_abs, ← not_or, not_not]
  constructor <;> refine Or.imp (fun _ => ?_) fun _ => ?_ <;> linarith

theorem lookup_label {χ : ∀ n, Point δ (m n) → Fin (colors δ (m n))} (hχ : Lookup T χ) : Lookup T fun n => label (χ n) :=
  .pair (Lookup.self.map_short hm fun hm h => hm.array _ (by fast))
    (.pair (.of_finVal (lookup_sqDist hm)) (hχ.comp Lookup.self.fst))

theorem fast_colors (hδ : 0 < δ) (lt : δ < 1) : Fast T fun n => colors δ (m n) := by
  obtain ⟨a, b, ratio⟩ : ∃ a b : ℕ, κ δ = a / b :=
    let ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (half_pos hδ).le)
    ⟨a, (κ δ).den, by rw [← Int.cast_natCast a, ← ha]; exact (Rat.num_div_den _).symm⟩
  have radius : Fast T fun n => ⌊(κ δ * m n : ℝ)⌋₊ := (((Fast.const a).mulNat hm.fast).divNat (.const b)).congr fun n => by
    rw [← Nat.floor_div_eq_div (K := ℝ), ratio]
    push_cast
    rw [div_mul_eq_mul_div]
  exact (hm.fast_pow 2).mulNat ((hm.of_le radius fun _ => radius_le lt _).fast_pow _)

omit hm in
/-- The greedy coloring. -/
theorem exists_coloring (hδ : 0 < δ) (lt : δ < 1) (hm : Short (time α) m) (grid : Dim α (fun n => Point δ (m n)) j)
    (budget : 4 * j ≤ α) : ∃ χ : ∀ n, (near δ (m n)).Coloring (Fin (colors δ (m n))), Lookup (time α) fun n u => χ n u := by
  have hj := grid.nonneg
  have few : IsBigOPow (fun n => colors δ (m n)) (j + j) := (grid.order.mul grid.order).of_nat_le fun n => by
    simpa [colors] using Nat.mul_le_mul (Nat.pow_le_pow_left (one_lt_q hδ) (m n))
      (Nat.pow_le_pow_right (one_lt_q hδ).le (radius_le lt (m n)))
  exact grid.listed.exists_coloring (fun n => near δ (m n))
    ((grid.listed.eq Lookup.self.fst Lookup.self.snd).not.and
      ((Testable.rat_le (.const hm.fast) (lookup_sqDist hm) (κ δ) 1).not.congr (by simp)))
    (fast_colors hm hδ lt) (fun _ => degree_near_lt hδ)
    ((((grid.order.add (.const 1 hj)).pow 2).mul (few.add (.const 1 (by linarith)))).mono (by push_cast; linarith)).within

end Grid

/-- **Lemma 3.2, ready for use.** On `N = n ^ j` vertices there is a batching with `O(N ^ (2 - η))` kept pairs and `O(N ^ (1 + δ))`
batches, and it can be computed in time `N ^ 4`. -/
theorem exists_batching (hδ : 0 < δ) (lt : δ < 1) (hU : Dim α U j) (budget : 4 * j ≤ α) :
    ∃ (m : ℕ → ℕ) (P : ∀ n, Batching (U n) (Label δ (m n))), Computed α P (j * (2 - η δ)) (j * (1 + δ)) := by
  have hj := hU.nonneg
  have hδ' : (0 : ℝ) ≤ 1 + δ := by exact_mod_cast show 0 ≤ 1 + δ by linarith
  have hη : 0 ≤ 2 - η δ := by linarith [η_lt_half hδ lt]
  let m (n : ℕ) := Nat.log (q δ) (card (U n)) + 1
  have hm : Short (time α) m := (Short.log (one_lt_q hδ) hU.listed.fast_card).succ
  have points : IsBigOPow (fun n => (q δ ^ m n : ℕ)) j := ((hU.order.add (.const 1 hj)).const_mul (q δ)).of_nat_le fun n =>
    (pow_succ' ..).trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_add_one ..))
  have grid : Dim α (fun n => Point δ (m n)) j := ⟨.words hm _, by simpa using points, hj⟩
  obtain ⟨place, _, hplace, -, inverse⟩ :=
    hU.listed.embeds grid.listed fun n => by simpa using (Nat.lt_pow_succ_log_self (one_lt_q hδ) _).le
  have injective (n) := (inverse n).injective
  obtain ⟨χ, hχ⟩ := exists_coloring hδ lt hm grid budget
  have ends := (hplace.comp (Lookup.self (I := fun n => U n × U n)).fst).pair (hplace.comp Lookup.self.snd)
  have isKept := (testable_kept hm).comp ends
  have pairs := hU.prod hU
  refine ⟨m, fun n => (batching (χ n)).restrict ⟨place n, injective n⟩,
    ⟨pairs.listed.subtype isKept ((pairs.order.mul pairs.order).mono (by linarith)).within, ?_, mul_nonneg hj hη⟩,
    ⟨?_, (points.rpow hδ').of_le_mul _ fun n => card_label_le hδ, mul_nonneg hj hδ'⟩,
    isKept, (lookup_label hm hχ).comp ends⟩
  · refine (points.rpow hη).of_le_mul 2 fun n => le_trans (Nat.cast_le.2 ?_) (card_kept_le hδ (Nat.succ_pos _))
    rw [Fintype.card_subtype]
    exact card_le_card_of_injOn (Prod.map (place n) (place n)) (fun p kept => mem_filter.2 ⟨mem_univ _, (mem_filter.1 kept).2⟩)
      ((injective n).prodMap (injective n)).injOn
  · exact (Listed.words hm _).prod
      ((Listed.fin (((Fast.const _).mulNat hm.fast).addNat (.const 1))).prod (.fin (fast_colors hm hδ lt)))

end CliqueCounting
