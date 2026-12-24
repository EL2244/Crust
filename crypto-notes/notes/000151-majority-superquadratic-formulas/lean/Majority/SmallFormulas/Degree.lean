import Majority.Background.Xor
import Shared.Algebra.MvPolynomial.Cube
import Shared.Probability.Fourier.Polynomial

/-!
# Boolean functions of low degree

Lemma 11.1. The multilinear polynomial of a Boolean function has integer coefficients. So if the degree is d, the
Fourier coefficients at the maximal sets of the spectrum are at least 2^(-d). By Parseval's identity there are few such
sets. Then there are few monomials, and the function is the XOR of some of them.
-/

namespace Majority.SmallFormulas
open Finset
open Cube (coeff chi DegreeLE)

variable {ι : Type}

/-- A Boolean function with its values read as real numbers. -/
noncomputable def toReal (g : BoolFn ι) (x : ι → Bool) : ℝ := if g x then 1 else 0

variable [Fintype ι] {g : BoolFn ι} {d : ℕ} {S : Finset ι}

/-- The degree of a Boolean function as a real polynomial. -/
noncomputable def degree (g : BoolFn ι) : ℕ := sInf {d | DegreeLE (toReal g) d}

theorem degreeLE_degree (g : BoolFn ι) : DegreeLE (toReal g) (degree g) :=
  Nat.sInf_mem (s := {d | DegreeLE (toReal g) d}) ⟨_, Cube.degreeLE_card _⟩

theorem degree_le_iff : degree g ≤ d ↔ DegreeLE (toReal g) d := ⟨(degreeLE_degree g).mono, fun h => Nat.sInf_le h⟩

theorem card_le_degree (h : coeff (toReal g) S ≠ 0) : #S ≤ degree g := not_lt.1 (mt (degreeLE_degree g S) h)

theorem degree_eq_zero_iff : degree g = 0 ↔ IsConstant g := by
  rw [← Nat.le_zero, degree_le_iff]
  refine ⟨fun h x y => ?_, fun h => Cube.degreeLE_of_dependsOn (J := ∅) (fun x y _ => by rw [toReal, toReal, h x y]) le_rfl⟩
  obtain ⟨c, hc⟩ := Cube.degreeLE_iff_exists_sum.1 h
  have e : toReal g x = toReal g y := by
    rw [hc, hc]
    exact sum_congr rfl fun S hS => by simp [show S = ∅ by simpa using hS]
  cases hx : g x <;> cases hy : g y <;> simp [toReal, hx, hy] at e ⊢

/-- Parseval's identity. -/
theorem sum_coeff_sq (g : BoolFn ι) : ∑ S, coeff (toReal g) S ^ 2 = (unif (ι → Bool)).pr (g · = true) := by
  rw [Cube.parseval, Law.pr_eq]
  exact Law.ex_congr _ fun x => by simp [toReal]

variable [DecidableEq ι]

/-- A function of degree d that is 1 somewhere is 1 on a fraction at least 2^(-d) of the cube. -/
theorem one_le_mul_pr {x : ι → Bool} (hx : g x = true) : 1 ≤ 2 ^ degree g * (unif (ι → Bool)).pr (g · = true) := by
  have many := (Cube.degreeLE_iff_hasCubeDegreeLE.1 (degreeLE_degree g)).two_pow_le_card
    (Function.ne_iff.2 ⟨x, by simp [toReal, hx]⟩)
  rw [pr_unif, ← mul_div_assoc, one_le_div (by positivity), Fintype.card_fun, Fintype.card_bool,
    ← pow_mul_pow_sub 2 (degree_le_iff.2 (Cube.degreeLE_card (toReal g)))]
  exact_mod_cast Nat.mul_le_mul_left _ (by simpa [toReal] using many)

/-! ## The multilinear polynomial -/

/-- `S` is maximal among the sets with a nonzero Fourier coefficient. -/
private abbrev IsTop (g : BoolFn ι) (S : Finset ι) : Prop := Maximal (coeff (toReal g) · ≠ 0) S

/-- The coefficient of the product of the variables in `S`. -/
private noncomputable def monomialCoeff (g : BoolFn ι) (S : Finset ι) : ℝ :=
  ∑ T, if S ⊆ T then coeff (toReal g) T * (-2) ^ #S else 0

private theorem toReal_eq_sum (g : BoolFn ι) (x : ι → Bool) :
    toReal g x = ∑ S ∈ powerset {i | x i}, monomialCoeff g S := by
  have expand (T : Finset ι) : chi T x = ∑ S ∈ powerset {i | x i} with S ⊆ T, (-2) ^ #S :=
    calc chi T x = ∏ _i ∈ T with x _i, (-2 + 1 : ℝ) := by rw [prod_filter]; norm_num [chi, bitSign_bool]
      _ = _ := by
        rw [prod_add]
        exact sum_congr (by ext S; simp [subset_iff]; grind) fun S _ => by simp
  rw [← Cube.sum_coeff_mul_chi (toReal g) x]
  simp only [expand, monomialCoeff, mul_sum, sum_filter (· ⊆ _)]
  simp only [mul_ite, mul_zero]
  exact sum_comm

private theorem monomialCoeff_isInt (g : BoolFn ι) (S : Finset ι) : ∃ z : ℤ, monomialCoeff g S = z := by
  induction S using Finset.strongInduction with | H S ih => ?_
  choose! z hz using ih
  have value := toReal_eq_sum g fun i => i ∈ S
  rw [show ({i | decide (i ∈ S)} : Finset ι) = S by ext; simp, ← add_sum_erase _ _ (mem_powerset_self S),
    sum_congr rfl fun T hT => hz T (by simpa [Finset.ssubset_iff_subset_ne, and_comm] using hT)] at value
  refine ⟨(if g fun i => i ∈ S then 1 else 0) - ∑ T ∈ S.powerset.erase S, z T, ?_⟩
  push_cast
  exact eq_sub_of_add_eq value.symm

/-! ## Large Fourier coefficients -/

private theorem IsTop.large (h : IsTop g S) : 1 ≤ 4 ^ degree g * coeff (toReal g) S ^ 2 := by
  obtain ⟨z, hz⟩ := monomialCoeff_isInt g S
  rw [monomialCoeff, sum_eq_single_of_mem S (mem_univ S) fun T _ ne => ite_eq_right_iff.2 fun sub => by
    rw [not_not.1 (h.not_prop_of_gt (lt_of_le_of_ne sub ne.symm)), zero_mul], ite_eq_left subset_rfl] at hz
  have ne : z ≠ 0 := Int.cast_ne_zero.1 (hz ▸ mul_ne_zero h.1 (pow_ne_zero _ (by norm_num)))
  calc (1 : ℝ) ≤ z ^ 2 := by exact_mod_cast (by positivity : 0 < z ^ 2)
    _ = 4 ^ #S * coeff (toReal g) S ^ 2 := by rw [← hz, mul_pow, pow_right_comm, mul_comm]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_degree h.1)) (sq_nonneg _)

/-- A function of degree d ≥ 1 has a Fourier coefficient of size at least 2^(-d) at level d. -/
theorem exists_large_coeff (pos : 1 ≤ degree g) : ∃ S, #S = degree g ∧ 1 ≤ 4 ^ degree g * coeff (toReal g) S ^ 2 := by
  obtain ⟨S, big, ne⟩ : ∃ S, degree g - 1 < #S ∧ coeff (toReal g) S ≠ 0 := by
    simpa [DegreeLE] using mt (degree_le_iff (g := g) (d := degree g - 1)).2 (by omega)
  obtain ⟨T, sub, top⟩ : ∃ T, S ⊆ T ∧ IsTop g T := Finite.exists_le_maximal ne
  exact ⟨T, le_antisymm (card_le_degree top.1) (by have := card_le_card sub; omega), top.large⟩

/-! ## Few monomials -/

/-- A function of degree d is the XOR of at most 8^d ANDs of at most d variables. -/
private theorem exists_xor_of_ands (g : BoolFn ι) : ∃ M : Finset (Finset ι), (#M : ℝ) ≤ 8 ^ degree g ∧
    (∀ S ∈ M, #S ≤ degree g) ∧ (fun x => parity M fun S => ∀ i ∈ S, x i) = g := by
  classical
  choose z hz using monomialCoeff_isInt g
  have below {S : Finset ι} (odd : (z S : Bool) = true) : ∃ T, S ⊆ T ∧ IsTop g T := by
    obtain ⟨T, -, ne⟩ := exists_ne_zero_of_sum_ne_zero ((hz S).trans_ne (Int.cast_ne_zero.2 fun h => by
      simp [h, Bool.zero_eq_false] at odd))
    obtain ⟨sub, ne⟩ := ite_ne_right_iff.1 ne
    obtain ⟨U, above, top⟩ : ∃ U, T ⊆ U ∧ IsTop g U := Finite.exists_le_maximal (left_ne_zero_of_mul ne)
    exact ⟨U, sub.trans above, top⟩
  -- Reduce the polynomial modulo 2.
  refine ⟨univ.filter fun S => (z S : Bool), ?_, fun S hS => ?_, funext fun x => ?_⟩
  · have sub : ({S | (z S : Bool)} : Finset _) ⊆ Finset.biUnion {T | IsTop g T} powerset := fun S hS => by
      simpa [and_comm] using below (mem_filter.1 hS).2
    calc (#{S | (z S : Bool)} : ℝ) ≤ ∑ T with IsTop g T, 2 ^ #T * 1 := by
          have := (card_le_card sub).trans card_biUnion_le
          simp only [card_powerset, mul_one] at this ⊢
          exact_mod_cast this
      _ ≤ ∑ T with IsTop g T, 2 ^ degree g * (4 ^ degree g * coeff (toReal g) T ^ 2) := sum_le_sum fun T hT =>
          have top := (mem_filter.1 hT).2
          mul_le_mul (pow_le_pow_right₀ one_le_two (card_le_degree top.1)) top.large zero_le_one (by positivity)
      _ ≤ ∑ T, 2 ^ degree g * (4 ^ degree g * coeff (toReal g) T ^ 2) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      _ = 8 ^ degree g * (unif (ι → Bool)).pr (g · = true) := by
          rw [← mul_sum, ← mul_sum, sum_coeff_sq, ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Law.pr_le_one _ _)
  · obtain ⟨T, sub, top⟩ := below (mem_filter.1 hS).2
    exact (card_le_card sub).trans (card_le_degree top.1)
  · have value : (if g x then 1 else 0) = ∑ S ∈ powerset {i | x i}, z S :=
      Int.cast_injective (α := ℝ) (by simpa [hz, toReal] using toReal_eq_sum g x)
    calc _ = ∑ S ∈ powerset {i | x i}, (z S : Bool) := by
          rw [parity, sum_filter, ← Fintype.sum_ite_mem (powerset _)]
          exact sum_congr rfl fun S _ => by cases (z S : Bool) <;> simp [subset_iff, Bool.zero_eq_false]
      _ = g x := by rw [← Int.cast_sum, ← value]; cases g x <;> rfl

private theorem L_and_le (S : Finset ι) : (L fun x : ι → Bool => ∀ i ∈ S, x i : ℝ) ≤ #S := by
  induction S using Finset.induction_on with
  | empty => simpa using isMeasure_L.const (ι := ι) true
  | insert i S hi ih =>
    have one : (L fun x : ι → Bool => x i : ℝ) ≤ 1 := by exact_mod_cast L_variable i
    simp only [forall_mem_insert, Bool.decide_and, Bool.decide_eq_true, card_insert_of_notMem hi, Nat.cast_succ]
    exact (isMeasure_L.and_le _ _).trans (by linarith)

/-- **Lemma 11.1.** A function of degree d has a formula of size 2^(8d). -/
theorem L_le_pow_degree (g : BoolFn ι) : (L g : ℝ) ≤ 256 ^ degree g := by
  obtain ⟨M, few, short, e⟩ := exists_xor_of_ands g
  have size := isMeasure_L.parity_le (Nat.cast_nonneg (degree g)) fun S hS => (L_and_le S).trans (Nat.cast_le.2 (short S hS))
  rw [e] at size
  calc (L g : ℝ) ≤ 4 * degree g * #M ^ 2 := by linarith
    _ ≤ 4 ^ degree g * (8 ^ degree g) ^ 2 := by gcongr; exact_mod_cast Nat.mul_le_pow (a := 4) (by norm_num) _
    _ = _ := by rw [pow_right_comm, ← mul_pow]; norm_num

end Majority.SmallFormulas
