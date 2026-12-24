import AndGates.Average.GoodPositions
import AndGates.Average.SquareRoot
import Shared.Probability.Fourier.Binary

/-!
# The correlation on a block (Section 5.6)

The circuit is constant on each column of a table. We fix a position `z` and keep the cells for which it is good. The
Cauchy–Schwarz inequality removes the circuit and leaves pairs of rows. Few pairs have the same symbol, and the others give
a derivative of `Tr(x⁷)`, which is nearly balanced on every overlap.
-/

noncomputable section

namespace AndGates.Average

open Classical Complexity Finset LinearMap Module
open scoped fwdDiff

variable {q m χ e s γ τ A i : ℕ} (P : Construction q m χ e) {T : Table q (e * χ) s} {B : Finset (Vec q)}

/-- The output of the construction if the position `z` is chosen. -/
def outputAt (z : P.K) (x : Vec q) : 𝔽₂ := Algebra.trace 𝔽₂ P.L (P.join (P.symbol z x) ^ 7)

/-- The Cauchy–Schwarz inequality over the columns `V`, which leaves a sum over pairs of rows. -/
theorem sq_sum_rows_le {ι X : Type} [DecidableEq X] (B : Finset ι) {R : ι → Finset X} {V : Finset X} (sub : ∀ y, R y ⊆ V)
    (φ : ι → X → ℝ) :
    (∑ y ∈ B, ∑ t ∈ R y, φ y t) ^ 2 ≤ #V * ∑ y ∈ B, ∑ y' ∈ B, ∑ t ∈ R y ∩ R y', φ y t * φ y' t := by
  have spread {S : Finset X} (h : S ⊆ V) (f : X → ℝ) : ∑ t ∈ S, f t = ∑ t ∈ V, if t ∈ S then f t else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 h]
  rw [sum_congr rfl fun y _ => spread (sub y) _, sum_comm]
  refine sq_sum_le_card_mul_sum_sq.trans_eq (congrArg _ ?_)
  simp only [sq, sum_mul_sum, ite_zero_mul_ite_zero, ← mem_inter]
  exact sum_comm.trans <| sum_congr rfl fun y _ => sum_comm.trans <| sum_congr rfl fun y' _ =>
    (spread (inter_subset_left.trans (sub y)) _).symm

/-- Two rows with different symbols are nearly uncorrelated on an overlap `t₀ + V`, by the square-root bound. -/
theorem sum_overlap_le (adm : Admissible q m χ e s γ τ A) {z : P.K} {U V : Submodule 𝔽₂ (Vec q)}
    (injective : NearlyInjective P γ U z) (le : V ≤ U) (t₀ : Vec q) {y y' : Vec q} (differ : P.symbol z y' ≠ P.symbol z y)
    (c : 𝔽₂) :
    ∑ t ∈ cell t₀ V, bitSign (outputAt P z (y + t) + outputAt P z (y' + t) + c) ≤ 2 ^ (e * χ) / 2 ^ (s + eta χ τ) := by
  obtain ⟨b, total, half⟩ : ∃ b, e * χ = γ * e + χ + b + (s + eta χ τ) ∧ e * χ + 4 ≤ b * 2 := by
    have := adm.rank
    rw [Nat.mul_sub, show e * (2 * γ) = 2 * (γ * e) by ring] at this
    exact ⟨e * χ - (γ * e + χ + (s + eta χ τ)), by omega⟩
  let ev : Vec q →ₗ[𝔽₂] P.L := P.join.toLinearMap ∘ₗ P.symbolMap z
  have nonzero : ev y' - ev y ≠ 0 := sub_ne_zero.2 (P.join.injective.ne differ)
  let φ (a : P.L) := bitSign (Δ_[ev y' - ev y] (fun a => Algebra.trace 𝔽₂ P.L (a ^ 7)) (ev y + a) + c)
  have derivative (t) : bitSign (outputAt P z (y + t) + outputAt P z (y' + t) + c) = φ (ev t) := by
    refine congrArg (bitSign <| · + c) ?_
    rw [fwdDiff, add_right_comm, add_sub_cancel, ← map_add ev, ← map_add ev, CharTwo.sub_eq_add]
    exact add_comm ..
  have fibers : finrank 𝔽₂ ↥(V ⊓ ker ev) ≤ γ * e + χ :=
    (Submodule.finrank_mono (inf_le_inf le (P.join.ker_comp _).le)).trans injective
  have balanced : ∑ a : V.map ev, φ (ev t₀ + a) ≤ 2 ^ b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    simp only [φ, bitSign_add _ c, ← sum_mul, mul_pow, bitSign_sq, mul_one, ← pow_mul, ← add_assoc]
    exact (square_root_bound P.L nonzero _ _).trans (pow_le_pow_right₀ one_le_two half)
  calc _ = 2 ^ finrank 𝔽₂ ↥(V ⊓ ker ev) * ∑ a : V.map ev, φ (ev t₀ + a) := by simp only [derivative, ← sum_cell_comp]
    _ ≤ 2 ^ (γ * e + χ) * 2 ^ b := by grw [balanced, fibers]; exact one_le_two
    _ = _ := by rw [eq_div_iff (by positivity), total]; ring

/-- The entries of a row for whose cells the position `z` is good. -/
def goodPart (T : Table q (e * χ) s) (γ τ : ℕ) (B : Finset (Vec q)) (z : P.K) (y : Vec q) : Finset (Vec q) :=
  {t ∈ T.row y | Good P s γ τ B y (T.dir y t) z}

/-- The correlation of one row with all the rows of its block. The rows with the same symbol and those with another
symbol each contribute half of the bound. -/
theorem sum_pairs_le (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) (z : P.K) (y : Vec q)
    (c : Vec q → 𝔽₂) :
    ∑ y' ∈ B, ∑ t ∈ goodPart P T γ τ B z y ∩ goodPart P T γ τ B z y',
        bitSign (outputAt P z (y + t) + outputAt P z (y' + t) + c y') ≤
      #(T.row y) * (2 * (T.size B / 2 ^ (e * χ + s + eta χ τ))) := by
  by_cases separates : Separates P (xi χ s γ τ) (eta χ τ) B y z; swap
  · simp only [goodPart, Good, separates, and_false, filter_false, empty_inter, sum_empty, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have card (y) : #(goodPart P T γ τ B z y) ≤ #(T.row y) := card_filter_le ..
  have tiled (y) : Tiled (e * χ) (T.dir y) (goodPart P T γ τ B z y) := (T.tiled y).filter (Good P s γ τ B y · z)
  have same : (#{y' ∈ B | P.symbol z y' = P.symbol z y} : ℝ) ≤ T.size B / 2 ^ (e * χ + s + eta χ τ) := by
    have := (Nat.mul_le_mul_right (2 ^ (e * χ + s)) separates).trans (pow_add 2 .. ▸ block.large)
    rw [le_div_iff₀ (by positivity), add_comm _ (eta χ τ), pow_add, ← mul_assoc]
    exact_mod_cast this
  rw [← sum_filter_add_sum_filter_not B fun y' => P.symbol z y' = P.symbol z y, two_mul, mul_add]
  refine add_le_add ?_ ?_
  · grw [← same, mul_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y' _ => (sum_le_card_nsmul _ _ 1 fun t _ => le_of_abs_le (abs_bitSign _).le).trans ?_
    simpa using (card_le_card inter_subset_left).trans (card y)
  · rw [Table.size, Nat.cast_sum, sum_div, mul_sum]
    refine le_trans (sum_le_sum fun y' hy' => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by positivity)))
    refine ((tiled y).sum_overlaps_le (tiled y') (by positivity) fun t ht V le t₀ =>
      sum_overlap_le P adm (mem_filter.1 ht).2.1 le t₀ (mem_filter.1 hy').2 _).trans ?_
    refine le_of_eq_of_le (b := #(goodPart P T γ τ B z y) * (#(goodPart P T γ τ B z y') / 2 ^ (e * χ + s + eta χ τ) : ℝ))
      (by field_simp; ring) ?_
    exact mul_le_mul (Nat.cast_le.2 (card y)) (div_le_div_of_nonneg_right (Nat.cast_le.2 (card y')) (by positivity))
      (div_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _)

/-- **Lemma 5.12.** On the cells for which `z` is good, the output at the position `z` has correlation at most
`2^(-χ) ε` with any sum of a function `a` of the row and a function `c` of the column. -/
theorem sum_goodPart_le (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) (z : P.K)
    (a c : Vec q → 𝔽₂) :
    ∑ y ∈ B, ∑ t ∈ goodPart P T γ τ B z y, bitSign (outputAt P z (y + t) + a y + c t) ≤ T.size B / 2 ^ (χ + τ) := by
  refine le_of_sq_le_sq ((sq_sum_rows_le B (fun y => (filter_subset ..).trans (T.row_subset y)) _).trans ?_) (by positivity)
  have cancel (y y' t) : bitSign (outputAt P z (y + t) + a y + c t) * bitSign (outputAt P z (y' + t) + a y' + c t) =
      bitSign (outputAt P z (y + t) + outputAt P z (y' + t) + (a y + a y')) :=
    (bitSign_add ..).symm.trans (congrArg _ (by linear_combination F2.module_add_self (c t)))
  simp only [cancel]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => sum_pairs_le P adm block z y _) (Nat.cast_nonneg _)).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, ← Table.size, T.card_columns, eta]
  push_cast
  field_simp
  ring

/-- The indicator of `Λ_ω(x) = z` is an average of characters, so the same bound holds for the entries that choose `z`. -/
theorem sum_chosen_le (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) (ω : P.E × P.E) (z : P.K)
    (c : Vec q → 𝔽₂) :
    ∑ y ∈ B, ∑ t ∈ goodPart P T γ τ B z y, (if P.hash ω (y + t) = z then bitSign (outputAt P z (y + t) + c t) else 0) ≤
      T.size B / 2 ^ (χ + τ) := by
  refine le_of_eq_of_le ?_ ((unif (Vec χ)).ex_le_const fun l => sum_goodPart_le P adm block z
    (fun y => P.K.ofBits.symm (P.hashMap ω y - z) ⬝ᵥ l) fun t => c t + P.K.ofBits.symm (P.hashMap ω t) ⬝ᵥ l)
  simp only [Law.ex_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun t _ => ?_
  have indicator := Cube.ex_bitSign_dotProduct (P.K.ofBits.symm (P.hash ω (y + t) - z))
  simp only [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at indicator
  rw [← boole_mul, ← indicator, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun l => (bitSign_add ..).symm.trans (congrArg _ ?_)
  simp only [← P.hashMap_apply, map_add, map_sub, add_dotProduct, sub_dotProduct]
  ring

/-- What the input `(ω, x)`, in a cell with the directions `U`, adds to the correlation with a circuit that outputs `guess`,
less an allowance for the errors: 1 if the hash fails on the cell, and `4 ε` in any case. -/
def excess (τ : ℕ) (ω : P.E × P.E) (x : Vec q) (U : Submodule 𝔽₂ (Vec q)) (guess : 𝔽₂) : ℝ :=
  bitSign (P.output ω x + guess) - hashFails P ω U - 4 / 2 ^ τ

theorem excess_le_one (ω : P.E × P.E) (x : Vec q) (U : Submodule 𝔽₂ (Vec q)) (guess : 𝔽₂) : excess P τ ω x U guess ≤ 1 := by
  have : (0 : ℝ) ≤ 4 / 2 ^ τ := by positivity
  rw [excess]
  linarith [le_of_abs_le (abs_bitSign (P.output ω x + guess)).le, hashFails_nonneg P ω U]

/-- On a block, no function `c` of the column predicts the output beyond the allowance. -/
theorem sum_block_le (adm : Admissible q m χ e s γ τ A) (block : T.IsBlock (xi χ s γ τ) i B) (ω : P.E × P.E)
    (c : Vec q → 𝔽₂) : ∑ y ∈ B, ∑ t ∈ T.row y, excess P τ ω (y + t) (T.dir y t) (c t) ≤ 0 := by
  -- The entries that choose a good position, sorted by that position.
  have good : ∑ y ∈ B, ∑ t ∈ T.row y,
      (if Good P s γ τ B y (T.dir y t) (P.hash ω (y + t)) then bitSign (P.output ω (y + t) + c t) else 0) ≤
      T.size B / 2 ^ τ := by
    refine le_of_eq_of_le ?_ ((sum_le_card_nsmul univ _ _ fun z _ => sum_chosen_le P adm block ω z c).trans_eq ?_)
    · simp only [goodPart, sum_filter]
      refine (sum_comm.trans <| sum_congr rfl fun y _ => sum_comm.trans <| sum_congr rfl fun t _ => ?_).symm
      rw [Fintype.sum_eq_single (P.hash ω (y + t)) fun z hz => by simp [hz.symm], ite_eq_left rfl]
      rfl
    · rw [card_univ, P.K.card_eq, nsmul_eq_mul, pow_add]
      push_cast
      field_simp
  have bad := sum_not_good P adm block ω
  have all := le_trans (a := ∑ y ∈ B, ∑ t ∈ T.row y, bitSign (P.output ω (y + t) + c t)) ?_ (add_le_add good bad)
  · simp only [excess, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
    rw [← Nat.cast_sum, ← Table.size, mul_div_left_comm]
    linarith
  · simp only [← sum_add_distrib]
    refine sum_le_sum fun y _ => sum_le_sum fun t _ => ?_
    have := le_of_abs_le (abs_bitSign (P.output ω (y + t) + c t)).le
    split_ifs <;> linarith

end AndGates.Average
