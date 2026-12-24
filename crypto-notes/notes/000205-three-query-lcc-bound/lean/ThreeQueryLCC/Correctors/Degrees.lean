import ThreeQueryLCC.Correctors.Multilinear
import ThreeQueryLCC.Correctors.PolynomialEntries
import ThreeQueryLCC.Quadratic.Average

/-!
# Smoothness gives the hypotheses of Lemma 7.5

This file has the estimates that are common to an odd and an even number of queries. The paper's sign `≲` hides powers
of `ν = |A| / δ`. We keep track of them as powers of one number `B`, which is at least every constant in sight.

With `u = n ^ (1 / (q - 1))`, we take about `n / u ^ 2` copies of each state, so that each variable that two halves
have in common multiplies their overlap by `u ^ 2`.
-/

noncomputable section

namespace ThreeQueryLCC.Correctors

open Finset hiding card
open Fintype (card)

variable {X ι A m : Type} {q r a : ℕ} {δ B u : ℝ}

/-! ## Halves of a path -/

/-- A variable is one coordinate of one of the `q` arguments of the multilinear map. -/
abbrev Var (q : ℕ) (ι A : Type) := Fin q × ι × A

/-- The product of a tuple of variables. -/
def monomial (Y : Fin q → ι × A → ℝ) (α : Fin r → Var q ι A) : ℝ := ∏ s, Y (α s).1 (α s).2

/-- The variables that the path `π` reads at the steps `e s`. -/
def half (e : Fin r → Fin q) (π : Fin q → ι × A) (s : Fin r) : Var q ι A := (e s, π (e s))

theorem exists_halves (ι A : Type) {S : Finset (Fin q)} (h : #S = r + r) : ∃ e e' : Fin r → Fin q,
    ∀ (Y : Fin q → ι × A → ℝ) π, ∏ k ∈ S, Y k (π k) = monomial Y (half e π) * monomial Y (half e' π) := by
  let list : Fin (r + r) ≃ S := Fintype.equivOfCardEq (by simp [h])
  refine ⟨fun s => list (Fin.castAdd r s), fun s => list (Fin.natAdd r s), fun Y π => ?_⟩
  rw [← prod_coe_sort, ← list.prod_comp, Fin.prod_univ_add]
  rfl

variable [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

/-- The number of variables that two tuples have in common. -/
def common (α α' : Fin r → Var q ι A) : ℕ := #(univ.filter fun s => α s = α' s)

omit [Fintype ι] [Fintype A] in
theorem common_le (α α' : Fin r → Var q ι A) : common α α' ≤ r := (card_le_univ _).trans (by simp)

/-- An overlap `τ ^ c` is `1` if there are no common variables, and otherwise no more than its largest value. -/
theorem pow_le_one_add {τ N : ℝ} {c : ℕ} (hτ : 1 ≤ τ) (hc : c ≤ r) (hN : τ ^ r ≤ N) : τ ^ c ≤ 1 + N * c := by
  obtain _ | c := c
  · simp
  have := (pow_le_pow_right₀ hτ hc).trans hN
  push_cast
  nlinarith [one_le_pow₀ (n := r) hτ, c.cast_nonneg (α := ℝ)]

/-! ## The scales -/

/-- The family is quadratic with `ln N ≲ L` and `ω ≲ 1`, where `≲` hides the factor `B ^ a`. -/
def IsQuadraticUpTo [Fintype m] (B : ℝ) (a : ℕ) (L : ℝ) (M : X → Matrix m m ℝ) : Prop :=
  IsQuadratic M (B ^ a * L) (B ^ a)

/-- The logarithm of the dimension of the copies from which we read one variable. -/
def cost (B u n : ℝ) : ℝ := readCost (B ^ 3 * n / u ^ 2) n

/-- The two scales of the estimates: `u = n ^ (1 / (q - 1))`, and a bound `B` on the constants. -/
structure SmoothMap.Scales (T : SmoothMap q δ ι A) (B u : ℝ) : Prop where
  three_le : 3 ≤ q
  one_le : 1 ≤ u
  root : u ^ (q - 1) = card ι
  pow_le : 32 ^ q ≤ B
  alphabet_le : card A ≤ B
  row : ∀ i, ∑ π, T.weight i π ≤ B
  marginal : ∀ i h j, ∑ π, (if π h = j then T.weight i π else 0) ≤ B / card ι

namespace SmoothMap.Scales

variable {T : SmoothMap q δ ι A} (S : T.Scales B u)
include S

theorem length_pos : (0 : ℝ) < card ι := S.root ▸ pow_pos (one_pos.trans_le S.one_le) _

theorem pow_le_length {k : ℕ} (hk : k ≤ q - 1) : u ^ k ≤ card ι := S.root ▸ pow_le_pow_right₀ S.one_le hk

theorem queries_le : q ≤ B := le_trans (by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 32)).le) S.pow_le

theorem large : 32 ^ 3 ≤ B := (pow_le_pow_right₀ (by norm_num) S.three_le).trans S.pow_le

theorem two_le : 2 ≤ B := le_trans (by norm_num) S.large

theorem one_le_copies : 1 ≤ B ^ 3 * card ι / u ^ 2 :=
  (one_le_div (by have := S.one_le; positivity)).2 ((S.pow_le_length (by have := S.three_le; omega)).trans
    (le_mul_of_one_le_left S.length_pos.le (one_le_pow₀ (by linarith [S.two_le]))))

theorem cost_nonneg : 0 ≤ cost B u (card ι) :=
  mul_nonneg (by linarith [S.one_le_copies])
    (Real.log_nonneg (by nlinarith [S.one_le_copies, pow_zero u ▸ S.pow_le_length (Nat.zero_le _)]))

/-! ## Combining quadratic families -/

theorem isQuadratic_sum [Fintype m] {s : Finset (Fin q)} {M : Fin q → X → Matrix m m ℝ}
    (h : ∀ k ∈ s, IsQuadraticUpTo B a (cost B u (card ι)) (M k)) :
    IsQuadraticUpTo B (a + 1) (cost B u (card ι)) fun x => ∑ k ∈ s, M k x := by
  have total : IsQuadratic (fun x => ∑ k ∈ s, M k x) (#s * (B ^ a * cost B u (card ι))) (#s * B ^ a) := by
    induction s using Finset.induction_on with
    | empty => simpa using isQuadratic_const (0 : Matrix m m ℝ)
    | insert k s new ih =>
      simpa [new, add_mul, add_comm] using
        IsQuadratic.add (h k (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))
  have few : #s ≤ B := le_trans (by simpa using card_le_univ s) S.queries_le
  have hB := S.two_le
  have hL := S.cost_nonneg
  refine total.mono ?_ ?_ <;> simp only [pow_succ', mul_assoc] <;> gcongr

theorem isQuadratic_smul [Fintype m] {M : X → Matrix m m ℝ} {ε : ℝ} (hε : ε ≤ 1 / 4)
    (h : IsQuadraticUpTo B a (cost B u (card ι)) M) :
    IsQuadraticUpTo B (a + 1) (cost B u (card ι)) fun x => (1 - ε)⁻¹ • M x := by
  have hB := S.two_le
  have small : (1 - ε)⁻¹ ^ 2 ≤ B := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by nlinarith)]
    nlinarith [show 1 / 2 ≤ (1 - ε) ^ 2 by nlinarith]
  exact (IsQuadratic.smul h _).mono
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) a.le_succ) S.cost_nonneg) (by grw [small, pow_succ'])

/-- Enough copies bring the noise down to one. -/
theorem isQuadratic [Fintype m] {M : X → Matrix m m ℝ} (h : IsQuadraticUpTo B a (cost B u (card ι)) M) :
    IsQuadratic M (B ^ (2 * a + 1) * cost B u (card ι)) 1 := by
  have hB := S.two_le
  have hL := S.cost_nonneg
  refine (IsQuadratic.average_real h (by positivity) (one_le_pow₀ (by linarith))).mono ?_ (div_self_le_one _)
  calc _ ≤ B * B ^ a * (B ^ a * cost B u (card ι)) := by gcongr
    _ = _ := by ring

/-! ## Columns and degrees -/

/-- Hypothesis (Columns). -/
theorem columns (h : Fin q) (j : ι × A) : ∑ i, ∑ π, (if π h = j then T.weight i π else 0) ≤ B ^ 2 := by
  have := S.length_pos
  calc _ ≤ ∑ _i : ι × A, B / card ι := sum_le_sum fun i _ => S.marginal i h j
    _ = card A * B := by simp; field_simp
    _ ≤ _ := by nlinarith [S.alphabet_le, S.two_le]

/-- Few terms of a row contain a given variable. -/
theorem sum_half_eq (i : ι × A) (ξ : Var q ι A) (e : Fin r → Fin q) (s : Fin r) :
    ∑ π, (if ξ = half e π s then T.weight i π else 0) ≤ B / card ι :=
  le_trans (sum_le_sum fun π _ => by have := T.nonneg i π; grind [half]) (S.marginal i (e s) ξ.2)

/-- So few terms of a row have a variable in common with a given half. -/
theorem sum_common (hr : r ≤ q) (i : ι × A) (ξ : Fin r → Var q ι A) (e : Fin r → Fin q) :
    ∑ π, T.weight i π * common ξ (half e π) ≤ B ^ 2 / card ι :=
  calc _ = ∑ s, ∑ π, if ξ s = half e π s then T.weight i π else 0 := by
        rw [sum_comm]
        simp only [common, card_filter, Nat.cast_sum, mul_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite,
          mul_one, mul_zero]
    _ ≤ r * (B / card ι) := (sum_le_sum fun s _ => S.sum_half_eq i _ e s).trans (by simp)
    _ ≤ B * (B / card ι) := by have := S.two_le; gcongr; exact (Nat.cast_le.2 hr).trans S.queries_le
    _ = _ := by ring

/-- Reading a half one variable at a time. The halves in `H` are skipped. -/
theorem readable_outside (hr : r ≤ q) {Y : X → Fin q → ι × A → ℝ} (hY : ∀ x k v, |Y x k v| ≤ 2)
    (H : Finset (Fin r → Var q ι A)) :
    Readable (fun x α => if α ∈ H then 1 else monomial (Y x) α) (B * cost B u (card ι))
      fun α α' => B * if α ∈ H then 1 else (u ^ 2) ^ common α α' := by
  have hB := S.two_le
  have hu := S.one_le
  have enough : card (Var q ι A) ≤ B ^ 3 * card ι / u ^ 2 * u ^ 2 :=
    calc (card (Var q ι A) : ℝ) = 1 * q * card A * card ι := by simp; ring
      _ ≤ B * B * B * card ι := by gcongr; exacts [by linarith, S.queries_le, S.alphabet_le]
      _ = _ := by field_simp
  refine (Readable.prod fun s => readable_ite (z := fun x (v : Var q ι A) => Y x v.1 v.2) one_le_two
    (fun _ _ => hY ..) (one_le_pow₀ hu) (S.pow_le_length (by have := S.three_le; omega)) S.one_le_copies enough
    (· ∉ H) fun α _ => α s).mono (fun x α => by by_cases h : α ∈ H <;> simp [h, monomial])
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hr).trans S.queries_le) S.cost_nonneg) fun α α' => ?_
  rw [prod_mul_distrib, show (2 * 2 ^ 4 : ℝ) = 32 by norm_num]
  refine mul_le_mul (le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 32) hr) S.pow_le) ?_
    (prod_nonneg fun _ _ => by positivity) (by positivity)
  by_cases h : α ∈ H
  · simp [h]
  by_cases h' : α' ∈ H
  · simpa [h, h'] using one_le_pow₀ (one_le_pow₀ hu)
  · simp [h, h', prod_ite, common]

theorem readable (hr : r ≤ q) {Y : X → Fin q → ι × A → ℝ} (hY : ∀ x k v, |Y x k v| ≤ 2) :
    Readable (fun x (α : Fin r → Var q ι A) => monomial (Y x) α) (B * cost B u (card ι))
      fun α α' => B * (u ^ 2) ^ common α α' := by
  simpa using S.readable_outside hr hY ∅

end SmoothMap.Scales

end ThreeQueryLCC.Correctors
