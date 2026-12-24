import Vrf.Vole.Rounds.Proof.Poly
import Vrf.Math.Frac
/-! # The shares of lucky challenges -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Finset Vrf.Math
open Fintype (card)

theorem portion_eq {α : Type} [Fintype α] (E : α → Prop) : portion E = frac E := by
  rw [frac_eq_card, portion, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem frac_inst {α : Type} (i j : Fintype α) (E : α → Prop) : @frac α i E = @frac α j E := by congr; exact Subsingleton.elim _ _
theorem frac_le_ncard {α : Type} [Fintype α] {E : α → Prop} {n : ℝ} (h : ({a | E a} : Set α).ncard ≤ n) : frac E ≤ n / card α := by
  rw [← portion_eq, portion]; exact div_le_div_of_nonneg_right h (by positivity)
/-- A nonzero affine form vanishes on a share 1/|K|. -/
theorem frac_dot {K ι : Type} [Field K] [Fintype K] [Fintype ι] [Fintype (ι → K)] {d : ι → K} {k : ι} (h : d k ≠ 0) (b : K) :
    frac (fun x : ι → K => ∑ j, x j * d j + b = 0) ≤ 1 / card K := by
  have : frac (fun x : ι → K => ∑ j, x j * d j + b = 0) =
      frac fun y : (ι → K) × K => ∑ j, (y.1 + Pi.single k y.2 : ι → K) j * d j + b = 0 := by
    rw [frac_prod']
    exact (Fintype.expect_const (ι := K) _).symm.trans (expect_congr rfl fun t _ =>
      (frac_equiv (Equiv.addRight (Pi.single k t : ι → K)) (fun x : ι → K => ∑ j, x j * d j + b = 0)).symm)
  rw [this]
  refine frac_prod_le fun x => frac_le_ncard ?_
  rw [Nat.cast_le_one, Set.ncard_le_one_iff_subsingleton]
  intro t ht t' ht'
  simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true] at ht ht'
  exact mul_right_cancel₀ h (by linear_combination ht - ht')
theorem frac_rows {K ι ρ : Type} [Field K] [Fintype K] [Fintype ι] [Fintype ρ] [j : Fintype (ρ → ι → K)] {d : ι → K} {k : ι} (h : d k ≠ 0) (b : ρ → K) :
    frac (fun M : ρ → ι → K => ∀ r, ∑ j, M r j * d j + b r = 0) ≤ 1 / card K ^ card ρ := by
  rw [frac_inst j Pi.instFintype, frac_pi fun r (x : ι → K) => ∑ j, x j * d j + b r = 0, ← one_div_pow, ← card_univ (α := ρ), ← prod_const]
  exact prod_le_prod₀ (fun _ _ => frac_nonneg _) fun r _ => frac_dot h _
theorem choose_three_le (n : ℕ) : (n.choose 3 : ℝ) ≤ n ^ 3 / 6 := by
  simpa [Nat.factorial] using Nat.choose_le_pow_div (α := ℝ) 3 n

variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {s : R.St} {m : R.M0}
theorem line_le {P : Set (Point S)} {n : ℝ} (h : P.ncard ≤ n) : portion (R.LuckyLine s m P) ≤ n ^ 3 / 6 / card S.K ^ S.ln := by
  let B := (powersetCard 3 (Set.toFinite P).toFinset).filter fun T => ∃ k, cancel T (R.column s m · k) ≠ 0
  calc portion (R.LuckyLine s m P)
      ≤ frac fun M : R.Mat => ∃ T ∈ B, ∀ r, ∑ k, M r k * cancel T (R.column s m · k) + cancel T (·.2.2 (.inr r)) = 0 := by
        rw [portion_eq]
        refine frac_mono fun M ⟨T, c, sub, ne, z⟩ => ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx => (Set.Finite.mem_toFinset _).2 (sub hx), c⟩, ne⟩, fun r => ?_⟩
        rw [← z r]
        simp only [cancel, mul_add, sum_add_distrib, mul_sum]
        rw [sum_comm]
        congr 1
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _T ∈ B, 1 / (card S.K : ℝ) ^ S.ln := (frac_exists_le _ _).trans (sum_le_sum fun T hT => by
        obtain ⟨k, hk⟩ := (mem_filter.1 hT).2
        exact (frac_rows (d := fun k => cancel T (R.column s m · k)) hk _).trans_eq (by rw [Fintype.card_fin]))
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc (#B : ℝ) ≤ (P.ncard.choose 3 : ℕ) := by
              rw [Set.ncard_eq_toFinset_card P, ← card_powersetCard]; exact Nat.cast_le.2 (card_filter_le _ _)
          _ ≤ (P.ncard : ℝ) ^ 3 / 6 := choose_three_le _
          _ ≤ _ := by gcongr
theorem ask_le {ε : ℝ} (D : R.Doom ε) (A : Set (Point S)) (l) : portion (D.LuckyAsk s m A l) ≤ max 0 ε := by
  by_cases h : 0 < l.length ∧ l.length ≤ R.more ∧ D.doomed s m (slope A) l
  · refine le_max_of_le_right ?_
    have := D.step s m _ l h.2.2 h.1 h.2.1
    rw [← div_le_iff₀ (by exact_mod_cast Fintype.card_pos)] at this
    refine le_trans ?_ this
    rw [← portion, portion_eq, portion_eq]
    exact frac_mono fun c hc => hc.2.2.2
  · rw [portion_eq, frac_eq_zero fun c hc => h ⟨hc.1, hc.2.1, hc.2.2.1⟩]; exact le_max_left _ _
theorem chi_le (A : Set (Point S)) (l) : portion (R.LuckyChi s m A l) ≤ 1 / card S.K := by
  rw [portion_eq]
  by_cases h : ∃ k, R.high s m l k (slope A) ≠ 0
  · obtain ⟨k, hk⟩ := h
    exact (frac_mono fun χ hχ => (add_zero _).trans hχ.2).trans (frac_dot (d := fun k => R.high s m l k (slope A)) hk 0)
  · rw [frac_eq_zero fun χ hχ => h hχ.1]; positivity
theorem last_le (A : Set (Point S)) (φ a a0) : portion (LuckyLast A φ a a0) ≤ max 2 (S.dm + 1) / card S.Chal := by
  rw [portion_eq]
  by_cases h : (passLast A φ a a0).ncard ≤ max 2 (S.dm + 1)
  · exact (frac_mono fun c hc => hc.1).trans (frac_le_ncard (by exact_mod_cast h))
  · rw [frac_eq_zero fun c hc => h hc.2]; positivity
theorem grind_le (num den : ℕ) : frac (fun y : Fin den => y.val < num) ≤ num / den := by
  refine (frac_le_ncard (n := num) ?_).trans_eq (by simp)
  exact_mod_cast (Set.ncard_le_ncard_of_injOn (t := Set.Iio num) Fin.val (fun _ h => h) Fin.val_injective.injOn
    (Set.finite_Iio _)).trans_eq (by simp)
theorem both_le (z : Sizes) (A : Set (Point S)) (φ a a0) : portion (fun y : Fin z.den × S.Chal => y.1.val < z.num ∧
    LuckyLast A φ a a0 y.2) ≤ max 2 (S.dm + 1) / card S.Chal * (z.num / z.den) := by
  have : ∀ y : Fin z.den, frac (fun c => y.val < z.num ∧ LuckyLast A φ a a0 c) =
      frac (LuckyLast A φ a a0) * if y.val < z.num then 1 else 0 := fun y => by
    by_cases h : y.val < z.num <;> simp [h, frac_eq_zero]
  rw [portion_eq, frac_prod, funext this, ← mul_expect]
  refine mul_le_mul ((portion_eq _).symm.trans_le (last_le A φ a a0)) (le_of_eq_of_le ?_ (grind_le z.num z.den))
    (expect_nonneg fun _ _ => by positivity) (by positivity)
  exact expect_congr rfl fun _ _ => by congr
end Vrf.Vole
