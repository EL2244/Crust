import Mathlib
import CircuitMinimization.Identity.Differences
import Foundations.Math.Counting

/-! # A shift of the grid is sparse plus low rank

This is Step 1 in the proof of Theorem 10.3. Cut Taylor's formula for the shift at the order w. The terms of low order hop in at most w
directions. The others lower the degree of a polynomial by more than w. Almost all monomials have about half the largest degree, so
only few coefficients of the argument and of the value matter. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset Classical

variable {Q J : ℕ} (γ : Cell Q J) (w : ℕ)

/-- The coefficient of the hop T in the sparse part. -/
def weight (T : Finset (Fin Q)) : F2 := ∑ R : Finset (Fin Q) with #R ≤ w, if T ∈ R.powerset then 1 else 0

theorem weight_eq_zero {T : Finset (Fin Q)} (long : w < #T) : weight w T = 0 :=
  sum_eq_zero fun R short => ite_eq_right fun sub => by
    have := card_le_card (mem_powerset.1 sub)
    have := (mem_filter.1 short).2
    omega

/-- The part of low rank. -/
def remainder : (Cell Q J → F2) →+ (Cell Q J → F2) :=
  AddMonoidHom.mk' (fun u c => ∑ R : Finset (Fin Q) with ¬#R ≤ w, diff γ R u c) fun u u' =>
    funext fun c => by simp only [diff, Pi.add_apply, sum_add_distrib]

theorem shift_eq (u : Cell Q J → F2) (c : Cell Q J) : u (c + γ) = ∑ T, weight w T * u (c + hop γ T) + remainder γ w u c := by
  have taylor := sum_diff γ u c univ
  rw [hop_univ, powerset_univ, ← sum_filter_add_sum_filter_not univ fun R : Finset (Fin Q) => #R ≤ w] at taylor
  refine taylor.symm.trans (congrArg (· + remainder γ w u c) ?_)
  simp only [weight, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun R _ => by simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_mem, diff]

/-! ## Cells as monomials -/

/-- A hop pairs up the positions along its direction. We call one position of each pair the upper one. -/
def IsUpper (step b : V J) : Prop := ∃ moves : ∃ j, step j = 1, b moves.choose = 1

theorem IsUpper.ne_zero {step b : V J} (h : IsUpper step b) : step ≠ 0 := by
  rintro rfl
  obtain ⟨⟨j, one⟩, -⟩ := h
  exact zero_ne_one (α := F2) one

theorem isUpper_add {step : V J} (moving : step ≠ 0) (b : V J) : IsUpper step (b + step) ↔ ¬IsUpper step b := by
  have moves : ∃ j, step j = 1 := (Function.ne_iff.1 moving).imp fun j => F2.eq_one_of_ne_zero
  have unfolded (b : V J) : IsUpper step b ↔ b moves.choose = 1 := ⟨fun ⟨_, h⟩ => h, fun h => ⟨moves, h⟩⟩
  rw [unfolded, unfolded, Pi.add_apply, moves.choose_spec, F2.add_one_eq_one_iff]

/-- A cell stands for a monomial, which has a variable for each direction in which the cell is upper. -/
def monomial (c : Cell Q J) : Finset (Fin Q) := univ.filter fun q => IsUpper (γ q) (c q)

theorem mem_monomial {c : Cell Q J} {q : Fin Q} : q ∈ monomial γ c ↔ IsUpper (γ q) (c q) := by simp [monomial]

theorem mem_monomial_add {T : Finset (Fin Q)} (moving : ∀ q ∈ T, γ q ≠ 0) (c : Cell Q J) (q : Fin Q) :
    q ∈ monomial γ (c + hop γ T) ↔ (q ∈ monomial γ c ↔ q ∉ T) := by
  by_cases mem : q ∈ T
  · simp [mem_monomial, hop, mem, isUpper_add (moving q mem)]
  · simp [mem_monomial, hop, mem]

/-- The coefficient of that monomial in u. -/
def coefficient (u : Cell Q J → F2) (c : Cell Q J) : F2 := diff γ (monomial γ c) u c

theorem coefficient_injective : Function.Injective (coefficient γ) := fun u u' same => by
  suffices ∀ d c, #(monomial γ c) < d → u c = u' c from funext fun c => this _ c (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro c degree
    have same : ∑ T ∈ (monomial γ c).powerset, u (c + hop γ T) = ∑ T ∈ (monomial γ c).powerset, u' (c + hop γ T) :=
      congrFun same c
    rw [← LinearBits.add_eq_zero, ← sum_add_distrib, sum_eq_single_of_mem ∅ (mem_powerset.2 (empty_subset _))] at same
    · rwa [hop_empty, add_zero, LinearBits.add_eq_zero] at same
    -- The other cells in the difference have smaller monomials.
    intro T sub nonempty
    replace sub := mem_powerset.1 sub
    obtain ⟨q, mem⟩ := nonempty_iff_ne_empty.2 nonempty
    have smaller : monomial γ (c + hop γ T) ⊆ (monomial γ c).erase q := fun q' h => by
      have h := (mem_monomial_add γ (fun q mem => ((mem_monomial γ).1 (sub mem)).ne_zero) c q').1 h
      have out : q' ∉ T := fun inside => h.1 (sub inside) inside
      exact mem_erase.2 ⟨fun e => out (e ▸ mem), h.2 out⟩
    have := (card_le_card smaller).trans_lt (card_erase_lt_of_mem (sub mem))
    exact LinearBits.add_eq_zero.2 (ih _ (by omega))

/-- How far the degree of a cell's monomial falls below the average degree, times two. -/
def deficit (c : Cell Q J) : ℝ := #{q | γ q ≠ 0} - 2 * #(monomial γ c)

/-- The remainder lowers degrees by more than w. So its coefficients of ordinary or high degree depend only on the coefficients of u
of very high degree. -/
theorem coefficient_remainder {u u' : Cell Q J → F2} (high : ∀ c, w < -deficit γ c → coefficient γ u c = coefficient γ u' c)
    {c : Cell Q J} (ordinary : deficit γ c ≤ w) : coefficient γ (remainder γ w u) c = coefficient γ (remainder γ w u') c := by
  simp only [coefficient, remainder, AddMonoidHom.mk'_apply, diff_sum]
  refine sum_congr rfl fun R long => ?_
  by_cases moving : ∀ q ∈ R, γ q ≠ 0
  swap
  · obtain ⟨q, mem, still⟩ : ∃ q ∈ R, γ q = 0 := by simpa using moving
    exact sum_congr rfl fun T _ => by rw [diff_eq_zero_of_still γ u _ mem still, diff_eq_zero_of_still γ u' _ mem still]
  by_cases apart : ∀ q ∈ monomial γ c, q ∉ R
  swap
  · obtain ⟨q, mem, mem'⟩ : ∃ q ∈ monomial γ c, q ∈ R := by simpa using apart
    rw [diff_diff_eq_zero γ u c mem mem', diff_diff_eq_zero γ u' c mem mem']
  have larger : monomial γ (c + hop γ R) = monomial γ c ∪ R := by
    ext q
    have := apart q
    rw [mem_monomial_add γ moving, mem_union]
    tauto
  have same := high (c + hop γ R) (by
    have : (w : ℝ) < #R := Nat.cast_lt.2 (not_le.1 (mem_filter.1 long).2)
    unfold deficit at ordinary ⊢
    rw [larger, card_union_of_disjoint (disjoint_left.2 apart), Nat.cast_add]
    linarith)
  rw [coefficient, coefficient, larger, diff_add_hop γ u c subset_union_right, diff_add_hop γ u' c subset_union_right] at same
  rwa [diff_diff γ u c apart, diff_diff γ u' c apart]

/-! ## Few monomials have an unusual degree -/

open MeasureTheory ProbabilityTheory in
/-- Hoeffding's inequality, as a count. -/
theorem card_lt_sum_le {B : Type} [Fintype B] [Nonempty B] (x : Fin Q → B → ℝ) (bounded : ∀ q b, |x q b| ≤ 1)
    (centered : ∀ q, ∑ b, x q b = 0) :
    #{c : Fin Q → B | (w : ℝ) < ∑ q, x q (c q)} ≤ Fintype.card (Fin Q → B) * Real.exp (-((w : ℝ) ^ 2 / (2 * Q))) := by
  let _ : MeasurableSpace B := ⊤
  let μ : Measure (Fin Q → B) := .pi fun _ => uniformOn .univ
  have mean (q) : ∫ c, x q (c q) ∂μ = 0 := by
    refine (integral_comp_eval (X := fun _ => B) (i := q) (f := x q) .of_discrete).trans ?_
    rw [integral_fintype .of_finite]
    simp [Measure.real, uniformOn_univ, ← mul_sum, centered]
  have tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (μ := μ) (s := univ) (iIndepFun_pi (X := x) fun _ => .of_discrete)
    (fun q _ => hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1) .of_discrete
      (.of_forall fun c => abs_le.1 (bounded q (c q))) (mean q)) w.cast_nonneg
  have count (S : Finset (Fin Q → B)) : μ.real S = #S / Fintype.card (Fin Q → B) := by
    rw [show μ = uniformOn .univ by rw [← Set.pi_univ .univ, uniformOn_pi], Measure.real, uniformOn_univ]
    simp
  rw [← div_le_iff₀' (Nat.cast_pos.2 Fintype.card_pos), ← count]
  exact (measureReal_mono fun c large => (mem_filter.1 large).2.le).trans (tail.trans_eq (by norm_num [neg_div]))

theorem card_unusual_le (sign : ℝ) (unit : |sign| = 1) :
    #{c | (w : ℝ) < sign * deficit γ c} ≤ Fintype.card (Cell Q J) * Real.exp (-((w : ℝ) ^ 2 / (2 * Q))) := by
  let x (q : Fin Q) (b : V J) : ℝ := (if γ q ≠ 0 then 1 else 0) - 2 * if IsUpper (γ q) b then 1 else 0
  have cases (q b) : x q (b + γ q) = -x q b ∧ |x q b| ≤ 1 := by
    by_cases moving : γ q ≠ 0
    · by_cases up : IsUpper (γ q) b <;> simp only [x, ite_eq_left moving, isUpper_add moving, up] <;> norm_num
    · simp only [x, ite_eq_right moving, ite_eq_right fun up : IsUpper (γ q) b => moving up.ne_zero,
        ite_eq_right fun up : IsUpper (γ q) (b + γ q) => moving up.ne_zero]
      norm_num
  have total (c : Cell Q J) : sign * deficit γ c = ∑ q, sign * x q (c q) := by
    rw [← mul_sum, deficit, monomial, natCast_card_filter, natCast_card_filter, mul_sum, ← sum_sub_distrib]
  simp only [total]
  refine card_lt_sum_le w (fun q b => sign * x q b) (fun q b => by rw [abs_mul, unit, one_mul]; exact (cases q b).2) fun q => ?_
  have : ∑ b, x q (b + γ q) = ∑ b, x q b := Equiv.sum_comp (Equiv.addRight (γ q)) (x q)
  rw [sum_congr rfl fun b _ => (cases q b).1, sum_neg_distrib] at this
  rw [← mul_sum, show ∑ b, x q b = 0 by linarith, mul_zero]

/-- **The remainder has low rank**: it takes at most 2^r values, where r = 2 |Cell| exp(-w²/2Q). -/
theorem card_image_remainder :
    #(univ.image (remainder γ w)) ≤ 2 ^ ⌊2 * (Fintype.card (Cell Q J) * Real.exp (-((w : ℝ) ^ 2 / (2 * Q))))⌋₊ := by
  let high := univ.filter fun c => (w : ℝ) < -1 * deficit γ c
  let low := univ.filter fun c => (w : ℝ) < 1 * deficit γ c
  refine (card_image_le_of_factors univ (fun u => (fun c : high => coefficient γ u c.1,
    fun c : low => coefficient γ (remainder γ w u) c.1)) fun u _ u' _ same => ?_).trans ?_
  · refine coefficient_injective γ (funext fun c => ?_)
    rcases le_or_gt (deficit γ c) w with ordinary | unusual
    · exact coefficient_remainder γ w
        (fun c h => congrFun (congrArg Prod.fst same) ⟨c, mem_filter.2 ⟨mem_univ _, by linarith⟩⟩) ordinary
    · exact congrFun (congrArg Prod.snd same) ⟨c, mem_filter.2 ⟨mem_univ _, by linarith⟩⟩
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, ZMod.card, ← pow_add]
    refine Nat.pow_le_pow_right two_pos (Nat.le_floor ?_)
    rw [Nat.cast_add, two_mul]
    exact add_le_add (card_unusual_le γ w (-1) (by simp)) (card_unusual_le γ w 1 (by simp))

end CircuitMinimization.Identity
