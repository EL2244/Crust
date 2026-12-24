import CliqueToHypergraph.Forgery.Weights

/-!
# Reflecting a weighted row (in place of the Gaussian regression in Lemma 5.4)

Outside the clique, a weighted row is made of `n` fair signs for each entry. Mirroring all these signs negates the inner
product with a given vector `w`, and hardly moves the inner product with any vector that is nearly orthogonal to `w`.
The entries on the clique stay as they are.
-/

noncomputable section

namespace CliqueToHypergraph.Forgery

open Finset

variable {n : ℕ} {Y : Finset (Fin n)} {w : Fin n → ℝ}

/-- The positions of the signs that make up the entries outside `Y`. -/
abbrev Balls (Y : Finset (Fin n)) := {q // q ∉ Y} × Fin n

/-- The row `ξ` with its entries outside `Y` rebuilt from the signs `e`, which are counted in the direction of `w`. -/
def rebuilt (w ξ : Fin n → ℝ) (e : Balls Y → Bool) (q : Fin n) : ℝ :=
  if h : q ∈ Y then ξ q else w q * ((∑ j, sgn (e (⟨q, h⟩, j))) / n)

/-- Rebuilding from fair signs does not change the law of the row. -/
theorem ex_rebuilt (hw : ∀ q, |w q| = 1) (φ : (Fin n → ℝ) → ℝ) :
    ((weightedRow Y).ex fun ξ => (unif (Balls Y → Bool)).ex fun e => φ (rebuilt w ξ e)) = (weightedRow Y).ex φ := by
  have outside : ((weightedRow Y).map fun ξ (q : {q // q ∉ Y}) => ξ q)
      = (unif (Balls Y → Bool)).map fun e q => w q.1 * ((∑ j, sgn (e (q, j))) / n) := by
    rw [weightedRow_eq, Law.pi_map_comp _ Subtype.val_injective, unif_fun, Law.iid, Law.pi_uncurry, Law.map_map]
    refine .trans (congrArg _ (funext fun q => ?_))
      (Law.pi_map _ fun (q : {q // q ∉ Y}) (e : Fin n → Bool) => w q.1 * ((∑ j, sgn (e j)) / n))
    rw [ite_eq_right q.2, weightedSign_zero (hw q), law, unif_fun]
  refine .trans (Law.ex_congr _ fun ξ => ?_) (congrArg (·.ex φ) (Law.pi_resample _ (· ∉ Y)))
  refine (congrArg (·.ex fun z => φ fun q => if h : q ∈ Y then ξ q else z ⟨q, h⟩) outside).symm.trans ?_
  simp only [Law.ex_map, dite_eq_ite, ite_not, weightedRow]

private theorem sum_compl_eq (f : Fin n → ℝ) : ∑ q ∈ Yᶜ, f q = ∑ q : {q // q ∉ Y}, f q :=
  sum_subtype _ (fun _ => mem_compl) f

theorem inner_rebuilt (w w' ξ : Fin n → ℝ) (e : Balls Y → Bool) : ∑ q, rebuilt w ξ e q * w' q
    = ∑ q ∈ Y, ξ q * w' q + (∑ b : Balls Y, sgn (e b) * (w b.1 * w' b.1)) / n := by
  rw [← sum_add_sum_compl Y, sum_compl_eq, Fintype.sum_prod_type, sum_div]
  refine congrArg₂ _ (sum_congr rfl fun q hq => by rw [rebuilt, dite_eq_left hq]) (sum_congr rfl fun q _ => ?_)
  simp only [rebuilt, dite_eq_right q.2, ← sum_mul]
  ring

/-- Leaving out the positions of the clique changes a sum of signs by at most `2 √n`. -/
theorem sum_sub_sum_compl_sq_le (sparse : Y.card ≤ 2 * √n) {a : Fin n → ℝ} (ha : ∀ q, |a q| = 1) :
    (∑ q, a q - ∑ q ∈ Yᶜ, a q) ^ 2 ≤ 4 * n := by
  rw [← sum_add_sum_compl Y, add_sub_cancel_right, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (le_trans (by simp [ha]) sparse)) 2).trans ?_
  linarith [Real.sq_sqrt n.cast_nonneg]

/-- The part of an inner product that comes from the clique. -/
theorem ex_inner_clique_sq_le (hw : ∀ q, |w q| = 1) :
    ((weightedRow Y).ex fun ξ => (∑ q ∈ Y, ξ q * w q) ^ 2) ≤ (Y.card + (∑ q ∈ Y, w q) ^ 2) / n := by
  have variance := variance_inner Y fun q => if q ∈ Y then w q else 0
  rw [Law.variance_eq, ex_inner] at variance
  simp only [mul_ite, mul_zero, ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter, inter_self, ← sq_abs (w _), hw,
    one_pow, sum_const, nsmul_eq_mul, mul_one] at variance
  rw [add_div, ← one_div_mul_eq_div _ (_ ^ 2)]
  linarith [mul_le_mul_of_nonneg_right (meanWeight_sq_le (n := n)) (sq_nonneg (∑ q ∈ Y, w q)),
    mul_nonneg (sq_nonneg (meanWeight n)) Y.card.cast_nonneg]

/-- The reflection, as it acts on inner products. -/
theorem exists_linear_reflection (large : 16 ≤ n) (sparse : Y.card ≤ 2 * √n) (hw : ∀ q, |w q| = 1) :
    ∃ π : Law ((Fin n → ℝ) × (Fin n → ℝ)), π.IsCoupling (weightedRow Y) (weightedRow Y) ∧
      (π.ex fun ξ => (∑ q, ξ.2 q * w q + ∑ q, ξ.1 q * w q) ^ 2) ≤ 4 * ((Y.card + (∑ q ∈ Y, w q) ^ 2) / n) ∧
      ∀ w' : Fin n → ℝ, (∀ q, |w' q| = 1) → (π.ex fun ξ => (∑ q, ξ.2 q * w' q - ∑ q, ξ.1 q * w' q) ^ 2)
        ≤ 4 * ((4 * (∑ q, w q * w' q) ^ 2 / n + 18) / n) := by
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast large
  have balls : (Fintype.card (Balls Y) : ℝ) = (n - Y.card) * n := by
    rw [Fintype.card_prod, Fintype.card_subtype_compl, Nat.cast_mul, Nat.cast_sub (Fintype.card_subtype_le _)]
    simp
  have many : (n : ℝ) ^ 2 / 2 ≤ Fintype.card (Balls Y) := by
    have root : 4 ≤ √n := Real.le_sqrt_of_sq_le (by linarith)
    have half : Y.card ≤ (n : ℝ) / 2 := by
      linarith [mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg n), Real.mul_self_sqrt n.cast_nonneg]
    linarith [mul_le_mul_of_nonneg_right half n.cast_nonneg]
  have square : 16 ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
  have : Nontrivial (Balls Y) := Fintype.one_lt_card_iff_nontrivial.1 (Nat.one_lt_cast (α := ℝ) |>.1 (by linarith))
  obtain ⟨π, ⟨left, right⟩, negated, steady⟩ := exists_mirror (Balls Y)
  refine ⟨(weightedRow Y).bind fun ξ => π.map fun e => (rebuilt w ξ e.1, rebuilt w ξ e.2),
    ⟨Law.ext' fun φ => ?_, Law.ext' fun φ => ?_⟩, ?_, fun w' hw' => ?_⟩
  · rw [← ex_rebuilt hw φ, ← left]; rfl
  · rw [← ex_rebuilt hw φ, ← right]; rfl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ex_inner_clique_sq_le hw) (by norm_num))
    rw [← Law.ex_const_mul]
    refine Law.ex_mono (weightedRow Y) fun ξ => π.ex_le_const_support fun e he => ?_
    simp only [Law.ex_pure, inner_rebuilt, ← abs_mul_abs_self (w _), hw, mul_one, negated e he]
    exact le_of_eq (by ring)
  have sign (q : Fin n) : |w q * w' q| = 1 := by rw [abs_mul, hw, hw', mul_one]
  have steady := steady (fun b => w b.1 * w' b.1) fun _ => sign _
  have total : ∑ b : Balls Y, w b.1 * w' b.1 = n * ∑ q ∈ Yᶜ, w q * w' q := by
    rw [sum_compl_eq, Fintype.sum_prod_type, mul_sum]
    simp
  have drift : 4 * (∑ b : Balls Y, w b.1 * w' b.1) ^ 2 / Fintype.card (Balls Y) ≤ 8 * (∑ q ∈ Yᶜ, w q * w' q) ^ 2 := by
    rw [total, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left many (sq_nonneg (∑ q ∈ Yᶜ, w q * w' q))]
  have noise : √(Fintype.card (Balls Y)) ≤ n := Real.sqrt_le_iff.2
    ⟨n.cast_nonneg, by linarith [mul_nonneg (Y.card.cast_nonneg (α := ℝ)) n.cast_nonneg]⟩
  simp only [Law.ex_bind, Law.ex_map, inner_rebuilt, add_sub_add_left_eq_sub, ← sub_div, div_pow, Law.ex_div_const,
    Law.ex_const]
  simp only [sub_mul, sum_sub_distrib] at steady
  calc _ ≤ (16 * (∑ q, w q * w' q) ^ 2 + 72 * n) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (by
        linarith [sum_sub_sum_compl_sq_le sparse sign, sq_nonneg (2 * ∑ q, w q * w' q - ∑ q ∈ Yᶜ, w q * w' q)])
        (sq_nonneg _)
    _ = _ := by field_simp; ring

private theorem ex_half_clip_sub_sq_le {Ω : Type} {μ : Law Ω} {X X' : Ω → ℝ} {c : ℝ} (α : ℝ)
    (near : (μ.ex fun ω => (X ω - X' ω) ^ 2) ≤ 4 * c) :
    (μ.ex fun ω => (clip (α * X ω) / 2 - clip (α * X' ω) / 2) ^ 2) ≤ α ^ 2 * c := by
  refine (μ.ex_mono (ψ := fun ω => α ^ 2 / 4 * (X ω - X' ω) ^ 2) fun ω => ?_).trans ?_
  · linarith [sq_le_sq.2 (abs_clip_sub_clip_le (α * X ω) (α * X' ω))]
  · rw [μ.ex_const_mul]; linarith [mul_le_mul_of_nonneg_left near (sq_nonneg α)]

/-- **The reflection.** A weighted row can be coupled with another so that the mean for `w` is negated, up to the
part that comes from the clique, while the mean for a nearly orthogonal `w'` moves by about `α / √n`. -/
theorem exists_reflection (α : ℝ) (large : 16 ≤ n) (sparse : Y.card ≤ 2 * √n) (hw : ∀ q, |w q| = 1) :
    ∃ π : Law ((Fin n → ℝ) × (Fin n → ℝ)), π.IsCoupling (weightedRow Y) (weightedRow Y) ∧
      (π.ex fun ξ => (rowMean α ξ.2 w + rowMean α ξ.1 w) ^ 2) ≤ α ^ 2 * ((Y.card + (∑ q ∈ Y, w q) ^ 2) / n) ∧
      ∀ w' : Fin n → ℝ, (∀ q, |w' q| = 1) → (π.ex fun ξ => (rowMean α ξ.2 w' - rowMean α ξ.1 w') ^ 2)
        ≤ α ^ 2 * ((4 * (∑ q, w q * w' q) ^ 2 / n + 18) / n) := by
  obtain ⟨π, coupling, negated, steady⟩ := exists_linear_reflection large sparse hw
  refine ⟨π, coupling, ?_, fun w' hw' => ex_half_clip_sub_sq_le α (steady w' hw')⟩
  simpa only [mul_neg, clip_neg, neg_div, sub_neg_eq_add, rowMean] using
    ex_half_clip_sub_sq_le (μ := π) (X := fun ξ => ∑ q, ξ.2 q * w q) (X' := fun ξ => -∑ q, ξ.1 q * w q) α
      (by simpa only [sub_neg_eq_add] using negated)

end CliqueToHypergraph.Forgery
