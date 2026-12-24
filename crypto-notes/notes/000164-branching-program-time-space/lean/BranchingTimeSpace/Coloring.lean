import BranchingTimeSpace.Flips
import Shared.Probability.Concentration.McDiarmid

/-!
# A coloring for which most inputs are good (Step 1 of Proposition 3.3)

Each of `r` segments reads a small set of positions and gets a random color. By convexity a color is expected to miss a
fraction `2p` of a block, and by McDiarmid's inequality it rarely misses less than `p`.
-/

noncomputable section

namespace BranchingTimeSpace

open Finset Function Real

variable {N r : ℕ}

/-- The positions of a block that no segment of color `c` reads, if segment `s` reads `B s` and has the color `χ s`. -/
def missed (B : Fin r → Finset (Fin N)) (c : Color) (χ : Fin r → Color) : Finset (Fin N) := {i | ∀ s, χ s = c → i ∉ B s}

/-- Recoloring one segment affects only the positions that it reads. -/
theorem card_missed_le (B : Fin r → Finset (Fin N)) (c : Color) {χ χ' : Fin r → Color} {s : Fin r}
    (agree : ∀ s' ≠ s, χ s' = χ' s') : (#(missed B c χ) : ℝ) ≤ #(missed B c χ') + #(B s) := by
  have : missed B c χ ⊆ missed B c χ' ∪ B s := fun i => by
    simp only [missed, mem_union, mem_filter, mem_univ, true_and]
    grind
  exact_mod_cast (card_le_card this).trans (card_union_le ..)

section OneBlock

variable [NeZero N] {κ : ℝ} {B : Fin r → Finset (Fin N)}

/-- If a position is read by `κ` segments on average, a color is expected to miss at least a fraction `2 ^ (-κ)`. -/
theorem le_ex_missed (hr : 1 ≤ r) (small : ∀ s, (#(B s) / N : ℝ) ≤ κ / r) (c : Color) :
    (2 : ℝ) ^ (-κ) ≤ ((unif Color).iid (Fin r)).ex fun χ => #(missed B c χ) / N := by
  let readers (i : Fin N) : Finset (Fin r) := {s | i ∈ B s}
  have mean : ((unif (Fin N)).ex fun i => #(readers i)) ≤ κ := by
    have : (r : ℝ) ≠ 0 := by positivity
    rw [Law.ex_card_filter]
    simp only [pr_unif_mem, Fintype.card_fin]
    exact (sum_le_sum fun s _ => small s).trans_eq (by simp [mul_div_cancel₀ _ this])
  have miss (i) : (((unif Color).iid (Fin r)).pr fun χ => ∀ s, χ s = c → i ∉ B s) = (2 : ℝ) ^ (-#(readers i) : ℝ) := by
    have half : (unif Color).pr (· ≠ c) = 2⁻¹ := by rw [Law.pr_not, pr_unif_eq]; norm_num
    rw [Law.pr_congr _ (F := fun χ : Fin r → Color => ∀ s ∈ readers i, χ s ≠ c) fun χ => by simp [readers, imp_not_comm],
      Law.pr_pi_forall_mem _ _ fun _ => (· ≠ c), half, prod_const, rpow_neg zero_le_two, rpow_natCast, inv_pow]
  calc (2 : ℝ) ^ (-κ) ≤ 2 ^ (unif (Fin N)).ex fun i => -#(readers i) :=
        rpow_le_rpow_of_exponent_le one_le_two (by rw [Law.ex_neg]; exact neg_le_neg mean)
    _ ≤ (unif (Fin N)).ex fun i => 2 ^ (-#(readers i) : ℝ) := Law.jensen_const_rpow _ two_pos _
    _ = _ := by simp only [Law.ex_div_const, missed, Law.ex_card_filter, miss, ex_unif, Fintype.card_fin]

theorem pr_few_missed_le (hr : 1 ≤ r) (small : ∀ s, (#(B s) / N : ℝ) ≤ κ / r) (c : Color) {p : ℝ} (hp : p = 2 ^ (-κ - 1)) :
    (((unif Color).iid (Fin r)).pr fun χ => #(missed B c χ) / N < p) ≤ exp (-(2 * r * p ^ 2 / κ ^ 2)) := by
  have mean := le_ex_missed hr small c
  have twice : (2 : ℝ) ^ (-κ) = 2 * p := by rw [hp, rpow_sub two_pos, rpow_one]; ring
  have differences (s χ a) : |(#(missed B c (update χ s a)) / N - #(missed B c χ) / N : ℝ)| ≤ κ / r := by
    have up := card_missed_le B c (χ := update χ s a) (χ' := χ) fun _ ne => update_of_ne ne ..
    have down := card_missed_le B c (χ := χ) (χ' := update χ s a) fun _ ne => (update_of_ne ne ..).symm
    rw [← sub_div, abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) N.cast_nonneg).trans (small s)
  have mcdiarmid := Law.mcdiarmid_lower (fun _ : Fin r => unif Color) (fun χ => (#(missed B c χ) / N : ℝ)) differences
    (t := p) (by rw [hp]; positivity)
  refine (Law.pr_mono _ fun χ few => by linarith).trans (mcdiarmid.trans_eq ?_)
  have : (r : ℝ) ≠ 0 := by positivity
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, show r * (κ / r) ^ 2 = κ ^ 2 / r by field_simp, div_div_eq_mul_div,
    mul_right_comm]

end OneBlock

/-- The positions in block `j` that its owner does not read, if segment `s` reads `R s`. -/
def unread (χ : Fin r → Color) (R : Fin r → Finset (Position N)) (j : Fin 4) : Finset (Fin N) :=
  missed (fun s => {i | (j.castSucc, i) ∈ R s}) (owner j) χ

theorem mem_unread {χ : Fin r → Color} {R : Fin r → Finset (Position N)} {j : Fin 4} {i : Fin N} :
    i ∈ unread χ R j ↔ ∀ s, χ s = owner j → (j.castSucc, i) ∉ R s := by
  simp [unread, missed]

/-- Each player leaves a fraction `p` of both its blocks unread. -/
def Good (p : ℝ) (χ : Fin r → Color) (R : Fin r → Finset (Position N)) : Prop := ∀ j, p ≤ #(unread χ R j) / N

/-- **Step 1.** Let segment `s` read the positions `R x s` on the input `x`. Some coloring makes most inputs good. -/
theorem exists_coloring [NeZero N] (hr : 1 ≤ r) {κ p : ℝ} (hp : p = 2 ^ (-κ - 1)) (R : Input N → Fin r → Finset (Position N))
    (small : ∀ x s, (#(R x s) / N : ℝ) ≤ κ / r) :
    ∃ χ, ((unif (Input N)).pr fun x => ¬Good p χ (R x)) ≤ 4 * exp (-(2 * r * p ^ 2 / κ ^ 2)) := by
  classical
  let colorings := (unif Color).iid (Fin r)
  have each (x) : (colorings.pr fun χ => ¬Good p χ (R x)) ≤ Fintype.card (Fin 4) * exp (-(2 * r * p ^ 2 / κ ^ 2)) := by
    simp only [Good, not_forall, not_le]
    refine Law.pr_exists_le_card_mul_const _ fun j => pr_few_missed_le hr (fun s => le_trans ?_ (small x s)) _ hp
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) N.cast_nonneg
    exact card_le_card_of_injOn (j.castSucc, ·) (fun i h => (mem_filter.1 h).2) fun _ _ _ _ e => congrArg Prod.snd e
  obtain ⟨χ, average⟩ := colorings.exists_le_ex fun χ => (unif (Input N)).pr fun x => ¬Good p χ (R x)
  refine ⟨χ, average.trans ?_⟩
  simp only [Law.pr_eq] at each ⊢
  rw [Law.ex_comm]
  exact Law.ex_le_const _ fun x => (each x).trans_eq (by simp)

end BranchingTimeSpace
