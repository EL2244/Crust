import OneUnknown.Rounding.Tiling

/-!
# Correct and nearly correct labels (Step 1 of Theorem 6.2)

The solver expects the pair `(⌊v⌉, v)` of labels and inner products, and will be given `(⌊v⌉, v - e)`. If the errors are
narrow, then the Rényi divergence between the two is at most 4. We prove this in the form in which it is used, as an
inequality for every function of the pair. Here `p` need not divide `q`.
-/

noncomputable section
namespace OneUnknown

variable {m q p η : ℕ} [NeZero q] {o : ℤ} {ψ : Law ℤ}

/-- The paper's `P(x)`: the probability that adding an error leaves the rounding of `x` unchanged. -/
def stays (p : ℕ) (o : ℤ) (ψ : Law ℤ) (x : ZMod q) : ℝ := ψ.pr fun e => roundTo p o (x + (e : ZMod q)) = roundTo p o x

/-- A residue cannot be near both ends of its interval, so at least the errors of one sign leave it there. -/
theorem half_le_stays (narrow : Narrow η ψ) (median : MedianZero ψ) (wide : 2 * η * p ≤ q) (x : ZMod q) :
    1 / 2 ≤ stays p o ψ x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  have positive : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
  have wide : 2 * η * p ≤ (q : ℤ) := by exact_mod_cast wide
  have low := Int.emod_nonneg (p * x + o) positive.ne'
  have high := Int.emod_lt_of_pos (p * x + o) positive
  have same (e : ℤ) (low : 0 ≤ (p * x + o) % q + p * e) (high : (p * x + o) % q + p * e < q) :
      roundTo p o (x + e : ZMod q) = roundTo p o (x : ZMod q) := by
    rw [← Int.cast_add, roundTo_intCast, roundTo_intCast,
      show p * (x + e) + o = (p * x + o) % q + p * e + q * ((p * x + o) / q) by rw [Int.emod_def]; ring,
      Int.add_mul_ediv_left _ _ positive.ne', Int.ediv_eq_zero_of_lt low high, zero_add]
  have scale {a b : ℤ} (h : a ≤ b) : p * a ≤ p * b := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
  rcases lt_or_ge ((p * x + o) % q) (p * η) with near | far
  · exact median.1.trans (ψ.pr_mono_support fun e mem sign =>
      same e (by linarith [scale sign]) (by linarith [scale (abs_le.1 (narrow e mem)).2]))
  · exact median.2.trans (ψ.pr_mono_support fun e mem sign =>
      same e (by linarith [scale (abs_le.1 (narrow e mem)).1]) (by linarith [scale sign]))

/-- At most `p` residues are the last of their interval. -/
theorem pr_boundary : (unif (ZMod q)).pr (fun x => roundTo p o (x + 1) ≠ roundTo p o x) ≤ p / q := by
  have positive : (0 : ℤ) < q := Int.natCast_pos.2 (NeZero.pos q)
  let level (x : ℕ) : ℤ := (p * x + o) / q
  have rises (x : ℕ) : level x ≤ level (x + 1) :=
    Int.ediv_le_ediv positive (by push_cast; linarith [Int.natCast_nonneg p])
  have total : level q = level 0 + p := by
    simp only [level, Nat.cast_zero, mul_zero, zero_add, add_comm _ o, Int.add_mul_ediv_right _ _ positive.ne',
      add_zero]
  have listed : Function.Bijective fun i : Fin q => (i.val : ZMod q) :=
    (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ⟨⟨x.val, x.val_lt⟩, x.natCast_zmod_val⟩, by simp⟩
  rw [← pr_unif_comp (law_bijective listed)]
  calc _ ≤ 𝔼 i : Fin q, ((level (i + 1) : ℝ) - level i) := by
        refine Law.pr_le_ex _ (fun i => sub_nonneg.2 (Int.cast_le.2 (rises i))) fun i differ => ?_
        rw [← Nat.cast_succ, ← Int.cast_natCast, ← Int.cast_natCast i.val, roundTo_intCast, roundTo_intCast] at differ
        have : 1 ≤ level (i + 1) - level i := by
          have := (rises i).lt_of_ne fun same => differ (congrArg _ same.symm)
          omega
        exact_mod_cast this
    _ = p / q := by
      rw [ex_unif, ← Finset.sum_range fun i => (level (i + 1) : ℝ) - level i,
        Finset.sum_range_sub fun i => (level i : ℝ), total]
      simp

theorem pr_moves (e : ℤ) :
    (unif (ZMod q)).pr (fun x => roundTo p o (x + (e : ZMod q)) ≠ roundTo p o x) ≤ e.natAbs * (p / q) := by
  have forward (d : ℕ) : (unif (ZMod q)).pr (fun x => roundTo p o (x + (d : ZMod q)) ≠ roundTo p o x) ≤
      d * (p / q) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have last := (pr_unif_comp (law_add_right (d : ZMod q)) _).trans_le (pr_boundary (p := p) (o := o))
      refine ((Law.pr_le_add _ fun x => ?_).trans (add_le_add ih last)).trans_eq (by push_cast; ring)
      rw [Nat.cast_succ, ← add_assoc]
      grind
  obtain ⟨d, rfl | rfl⟩ := e.eq_nat_or_neg
  · simpa using forward d
  · rw [← pr_unif_comp (law_add_right (d : ZMod q))]
    simpa [eq_comm] using forward d

theorem ex_not_stays (narrow : Narrow η ψ) : 𝔼 x : ZMod q, (1 - stays p o ψ x) ≤ η * (p / q) := by
  simp only [stays, ← Law.pr_not]
  refine (Law.ex_comm _ ψ _).trans_le (ψ.ex_le_const_support fun e mem => (pr_moves e).trans ?_)
  have := abs_le.1 (narrow e mem)
  gcongr
  omega

/-- The divergence of `m` samples, `E[1 / P(x)] ^ m`. -/
theorem divergence_le (narrow : Narrow η ψ) (median : MedianZero ψ) (some : 1 ≤ m) (coarse : 2 * m * η * p ≤ q) :
    (𝔼 x : ZMod q, (stays p o ψ x)⁻¹) ^ m ≤ 4 := by
  have half := half_le_stays (q := q) (p := p) (o := o) narrow median (le_trans (by gcongr; omega) coarse)
  have one : 𝔼 x : ZMod q, (stays p o ψ x)⁻¹ ≤ 2 * (η * (p / q)) + 1 :=
    calc _ ≤ 𝔼 x : ZMod q, (2 * (1 - stays p o ψ x) + 1) := by
          fix x
          rw [inv_le_iff_one_le_mul₀ (by linarith [half x])]
          linarith [mul_nonneg (sub_nonneg.2 (half x)) (sub_nonneg.2 (show stays p o ψ x ≤ 1 from ψ.pr_le_one _))]
      _ ≤ _ := by
        rw [Law.ex_add, Law.ex_const_mul, Law.ex_const]
        linarith [ex_not_stays (q := q) (p := p) (o := o) narrow]
  have small : m * (2 * (η * (p / q))) ≤ (1 : ℝ) := by
    rw [show (m * (2 * (η * (p / q))) : ℝ) = 2 * m * η * p / q by ring, div_le_one (Nat.cast_pos.2 (NeZero.pos q))]
    exact_mod_cast coarse
  calc _ ≤ Real.exp (2 * (η * (p / q))) ^ m :=
        pow_le_pow_left₀ (Law.ex_nonneg _ _ fun x => inv_nonneg.2 (ψ.pr_nonneg _)) (one.trans (Real.add_one_le_exp _)) m
    _ ≤ Real.exp 1 := by rwa [← Real.exp_nat_mul, Real.exp_le_exp]
    _ ≤ 4 := by linarith [Real.exp_one_lt_three]

/-- What the divergence is for: a mean over correct labels is bounded by a mean square over nearly correct ones. -/
theorem sq_ex_correct_le (narrow : Narrow η ψ) (median : MedianZero ψ) (some : 1 ≤ m) (coarse : 2 * m * η * p ≤ q)
    (H : (Fin m → ZMod p) → (Fin m → ZMod q) → ℝ) :
    (𝔼 v : _, H (roundTo p o ∘ v) v) ^ 2 ≤
      4 * 𝔼 v : _, 𝔼 e ← (modulo q ψ).iid (Fin m), H (roundTo p o ∘ v) (v - e) ^ 2 := by
  let P (v : Fin m → ZMod q) := ∏ i, stays p o ψ (v i)
  have positive (v) : 0 < P v := Finset.prod_pos fun i _ =>
    one_half_pos.trans_le (half_le_stays narrow median (le_trans (by gcongr; omega) coarse) _)
  have cauchySchwarz := (unif _).ex_mul_sq_le (fun v => (√(P v))⁻¹) fun v => √(P v) * H (roundTo p o ∘ v) v
  simp only [inv_mul_cancel_left₀ (Real.sqrt_pos.2 (positive _)).ne', inv_pow, mul_pow, Real.sq_sqrt (positive _).le]
    at cauchySchwarz
  refine cauchySchwarz.trans
    (mul_le_mul ?_ ?_ (Law.ex_nonneg _ _ fun v => mul_nonneg (positive v).le (sq_nonneg _)) (by norm_num))
  · simp only [P, ← Finset.prod_inv_distrib]
    rw [ex_unif_prod fun _ x => (stays p o ψ x)⁻¹]
    simpa using divergence_le narrow median some coarse
  -- Keep only the terms in which the error changes no label.
  · calc _ = 𝔼 v : _, 𝔼 e ← (modulo q ψ).iid (Fin m),
            (if ∀ i, roundTo p o (v i + e i) = roundTo p o (v i) then 1 else 0) * H (roundTo p o ∘ v) v ^ 2 := by
          refine Law.ex_congr _ fun v => ?_
          rw [Law.ex_mul_const, ← Law.pr_eq, Law.pr_pi_forall _ fun i e => roundTo p o (v i + e) = roundTo p o (v i)]
          rfl
      _ ≤ _ := by
        fix e
        refine le_of_le_of_eq (Law.ex_mono _ fun v => ?_) (ex_add_right e _)
        split_ifs with same
        · rw [one_mul, add_sub_cancel_right, show roundTo p o ∘ (v + e) = roundTo p o ∘ v from funext same]
        · rw [zero_mul]
          exact sq_nonneg _

end OneUnknown
