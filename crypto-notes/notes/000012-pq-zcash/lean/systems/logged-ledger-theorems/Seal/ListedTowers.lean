import InnerStageCompleteness
import Seal.GroundBits
import Seal.EntryChecker
/-! Pieces for the listed towers: bounds for draws, with a point taken as a word modulo the number of columns (near uniform), 1/|F| at most 2^5/2^133, and F of rank 4 over B;
and the listed bits of the levels. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels FoldTowerTests BlockRowFolds StageTowerChecks
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] (hB : Fintype.card B = 2 ^ 32)
  (hF : Fintype.card F = 2 ^ 128) {Ω : Type} [Fintype Ω] (draw : Ω → B)
theorem near_q {n : ℕ} (hp : ∀ y, Pr (fun o => draw o = y) ≤ 1 / n + 1 / 2 ^ 64) (t A : ℕ) (T : Finset B) (hT : #T < A) :
    Pr (fun q : Fin t → Ω => ∀ i, draw (q i) ∈ T) ≤ (((A - 1 : ℕ) * (1 / n + 1 / 2 ^ 64) : ℝ≥0) ^ t : ℝ≥0) :=
  (BlockRowFolds.points_near draw (by positivity) hp t A T hT).trans_eq (by generalize A - 1 = a; push_cast; rfl)
/-- A point is a word modulo the number of columns. -/
noncomputable def word {N : ℕ} (D : Finset B) (h : 0 < #D) (o : Fin N) : D := D.equivFin.symm ⟨o % #D, Nat.mod_lt _ h⟩
theorem near_word {N : ℕ} (D : Finset B) (h : 0 < #D) (y) : Pr (fun o : Fin N => (word D h o).1 = y) ≤ 1 / #D + 1 / N := by
  have c : #{o : Fin N | (word D h o).1 = y} ≤ #(range (N / #D + 1)) := card_le_card_of_injOn (·.1 / #D)
    (fun o _ => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right o.2.le)))) fun a ha b hb e => Fin.ext (by
      have := Fin.mk.inj (D.equivFin.symm.injective (Subtype.ext ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)))
      rw [← Nat.div_add_mod a #D, this, show a.1 / #D = _ from e, Nat.div_add_mod])
  rcases N.eq_zero_or_pos with rfl | p
  · simp [Pr]
  rw [Pr, Fintype.card_fin, div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity), one_div_mul_eq_div]
  exact (Nat.cast_le.2 (c.trans_eq (card_range _))).trans (by push_cast; gcongr; exact Nat.cast_div_le)
theorem near64 {N n : ℕ} (hN : N = 2 ^ 64) (D : Finset B) (hn : #D = n) (h : 0 < #D) (y) :
    Pr (fun o : Fin N => (word D h o).1 = y) ≤ 1 / n + 1 / 2 ^ 64 :=
  (near_word D h y).trans_eq (by rw [hN, hn, Nat.cast_pow, Nat.cast_ofNat])
include hF in
theorem one_q : (1 / Fintype.card F : ℝ≥0) ≤ 2 ^ 5 / 2 ^ 133 := by rw [hF]; norm_num
include hB hF
theorem rank4 : finrank B F = 4 := Nat.pow_right_injective Fintype.one_lt_card
  ((Module.card_eq_pow_finrank (K := B) (V := F)).symm.trans (by simp only [hB, hF, ← pow_mul]))

omit hB hF in
/-- The bits after the claim on the lowest level: folds, merge, sums, the second tail test; samples above; points, switch; and so on up. -/
def bits (top : Lv) : List (Lv × AdI) → List ℕ
  | [] => List.replicate top.R 6 ++ (List.replicate top.lm 6 ++ [top.gz, top.gg, top.gq])
  | v :: l => (List.replicate 4 v.1.gf ++ 5 :: (List.replicate v.1.lm 6 ++ [v.1.gz])) ++
      (low l top).gf :: (v.1.gq :: List.replicate 2 5 ++ bits top l)
end Seal
