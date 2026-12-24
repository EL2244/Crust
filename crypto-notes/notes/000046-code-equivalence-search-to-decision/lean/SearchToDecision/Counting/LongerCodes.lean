import SearchToDecision.Counting.Families
import SearchToDecision.Codes.Shortening
import SearchToDecision.Codes.ExtraColumns
import SearchToDecision.Circuits.RowReduction
import SearchToDecision.Labels.Common

/-!
# An admissible function is an invariant of longer codes

Row reduction brings a longer generator matrix to the form

    I  C  V
    0  D  Y

We then add random combinations of the lower rows to the upper ones, and with constant probability this clears the corner `C`.
In that case we evaluate the admissible function at `(Y, D, V)`. Up to this constant and a negligible error, the resulting
invariant has the same moments as the admissible function, so Step 2 applies to admissible functions as well.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

section
variable {F G ρ ι : Type} [Field F] [Fintype F] [Fintype G] [DecidableEq G] [Fintype ρ] [DecidableEq ρ] {Θ : AuxFn F G ρ ι}

open Classical in
/-- `Θ (Y, D, V)` if the upper block is `(0 V)` and the lower one is `(D Y)`, and 0 if the corner is not zero. -/
def ifCleared (Θ : AuxFn F G ρ ι) (B : Matrix G (G ⊕ ι) F) (A : Matrix ρ (G ⊕ ι) F) : ℝ :=
  (if B.toCols₁ = 0 then 1 else 0) * Θ A.toCols₂ A.toCols₁ B.toCols₂

/-- One random attempt to clear the corner. -/
def tryClearing (Θ : AuxFn F G ρ ι) (B : Matrix G (G ⊕ ι) F) (A : Matrix ρ (G ⊕ ι) F) : ℝ :=
  𝔼 Ξ : Matrix G ρ F, ifCleared Θ (B + Ξ * A) A

/-- The function of longer codes that corresponds to `Θ`. -/
def onLongerCodes (Θ : AuxFn F G ρ ι) (W : Matrix (G ⊕ ρ) (G ⊕ G ⊕ ι) F) : ℝ :=
  reduced (tryClearing Θ) W.toCols₁ W.toCols₂

omit [DecidableEq G] in
theorem Admissible.blockInvariant (hΘ : Admissible Θ) : BlockInvariant (tryClearing Θ) := fun B A Ξ' S hS =>
  calc 𝔼 Ξ : Matrix G ρ F, ifCleared Θ (B + Ξ' * A + Ξ * (S * A)) (S * A)
      = 𝔼 Ξ : Matrix G ρ F, ifCleared Θ (B + (Ξ' + Ξ * S) * A) A := Law.ex_congr _ fun Ξ => by
        rw [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
        exact congrArg (HMul.hMul _) (hΘ.rows S A.toCols₂ A.toCols₁ _ hS)
    _ = tryClearing Θ B A :=
        (mean_mul_unit hS fun Ξ => ifCleared Θ (B + (Ξ' + Ξ) * A) A).trans (mean_add_left Ξ' fun Ξ => ifCleared Θ (B + Ξ * A) A)

theorem Admissible.tryClearing_eq (hΘ : Admissible Θ) {L : Matrix G ρ F} {D : Matrix ρ G F} (left : L * D = 1) (C : Matrix G G F)
    (Y : Matrix ρ ι F) (V : Matrix G ι F) :
    tryClearing Θ (fromCols C V) (fromCols D Y) = 1 / Nat.card (Matrix G G F) * Θ Y D (V - C * L * Y) := by
  classical
  rw [← pr_mul_independent (rank_eq_card_width_iff_exists_left_inverse.2 ⟨L, left⟩) (-C), Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun Ξ => ?_
  simp only [ifCleared, mul_fromCols, fromCols_add, toCols₁_fromCols, toCols₂_fromCols]
  by_cases cleared : Ξ * D = -C
  · have kills : (Ξ + C * L) * D = 0 := by simp [Matrix.add_mul, Matrix.mul_assoc, cleared, left]
    rw [← hΘ.shift _ Y D (V - C * L * Y) kills, Matrix.add_mul, sub_add_add_cancel]
    simp [cleared]
  · rw [ite_eq_right cleared, ite_eq_right fun zero => cleared (eq_neg_of_add_eq_zero_right zero), zero_mul, zero_mul]

omit [DecidableEq G] [DecidableEq ρ] in
theorem abs_tryClearing_le (bound : ∀ Y D V, |Θ Y D V| ≤ 1) (B A) : |tryClearing Θ B A| ≤ 1 :=
  Law.abs_ex_le_const _ fun _ => abs_mul_le_one (by split <;> simp) (bound _ _ _)

variable [Fintype ι]

/-- The moment of order `n`, over a uniform matrix and uniform auxiliary variables. -/
def auxMoment (Θ : AuxFn F G ρ ι) (n : ℕ) : ℝ := 𝔼 Y, 𝔼 D, 𝔼 V, Θ Y D V ^ n

theorem Admissible.moment_onLongerCodes (hΘ : Admissible Θ) (bound : ∀ Y D V, |Θ Y D V| ≤ 1) (n : ℕ) :
    |𝔼 W, onLongerCodes Θ W ^ n - (1 / Nat.card (Matrix G G F)) ^ n * auxMoment Θ n| ≤
      (2 + 2 * (card F : ℝ) ^ card G) / (card F : ℝ) ^ card ρ := by
  set c : ℝ := 1 / Nat.card (Matrix G G F)
  have small : |c| ≤ 1 := by simpa [c] using Nat.cast_inv_le_one (α := ℝ) (Nat.card (Matrix G G F))
  have power {x : ℝ} (hx : |x| ≤ 1) : |x ^ n| ≤ 1 := by grw [abs_pow, hx, one_pow]
  -- The first `e` columns are independent, except with negligible probability, and so are the columns of `D`.
  have first : |𝔼 W, onLongerCodes Θ W ^ n - 𝔼 _ : Matrix (G ⊕ ρ) G F, 𝔼 B, 𝔼 A, tryClearing Θ B A ^ n| ≤
      2 * ℙ[P : Matrix (G ⊕ ρ) G F, P.rank ≠ card G] := by
    rw [mean_fromCols]
    exact abs_ex_sub_le_of_eq_off _ (fun P => abs_sub_le_two
      (Law.abs_ex_le_const _ fun Z => power (reduced_cases (|·| ≤ 1) (by simp) (abs_tryClearing_le bound) _ _))
      (Law.abs_ex_le_const _ fun B => Law.abs_ex_le_const _ fun A => power (abs_tryClearing_le bound B A)))
      fun P full => mean_comp_reduced hΘ.blockInvariant (not_not.1 full) (· ^ n)
  have second : |𝔼 B, 𝔼 A, tryClearing Θ B A ^ n - 𝔼 D, 𝔼 Y, 𝔼 V, (c * Θ Y D V) ^ n| ≤
      2 * ℙ[D : Matrix ρ G F, D.rank ≠ card G] := by
    rw [Law.ex_comm, mean_fromCols]
    refine abs_ex_sub_le_of_eq_off _ (fun D => abs_sub_le_two
      (Law.abs_ex_le_const _ fun Y => Law.abs_ex_le_const _ fun B => power (abs_tryClearing_le bound B _))
      (Law.abs_ex_le_const _ fun Y => Law.abs_ex_le_const _ fun V => power (abs_mul_le_one small (bound Y D V))))
      fun D full => Law.ex_congr _ fun Y => ?_
    obtain ⟨L, left⟩ := rank_eq_card_width_iff_exists_left_inverse.1 (not_not.1 full)
    rw [mean_fromCols]
    simp only [hΘ.tryClearing_eq left]
    exact (Law.ex_congr _ fun C => mean_sub_right _ fun V => (c * Θ Y D V) ^ n).trans (Law.ex_const _ _)
  grw [Law.ex_const, pr_dependent_le] at first
  grw [Law.ex_comm (unif (Matrix ρ G F)), pr_rank_ne_card_width_le] at second
  simp only [mul_pow, Law.ex_const_mul] at second
  exact (abs_sub_le _ _ _).trans ((add_le_add first second).trans_eq (by ring))

theorem Admissible.invariant [Bits F] [DecidableEq ι] {M : Machine F} [M.Fits G] [M.Fits ρ] [M.Fits (G ⊕ ρ)] [M.Fits (G ⊕ ι)]
    {B : Finset ι} {s : ℝ} (hΘ : Admissible Θ)
    (estimates : M.Estimates (fun x : Matrix ρ ι F × Matrix ρ G F × Matrix G ι F => Θ x.1 x.2.1 x.2.2) s)
    (marked : ∀ g ∈ fixing F B, ∀ Y D V, Θ (Y * g.matrix) D (V * g.matrix) = Θ Y D V) :
    M.Invariant (onLongerCodes Θ) (withExtra G (withExtra G B)) (s + 20) where
  estimates := by
    classical
    have x : M.Computes (fun x : Matrix G (G ⊕ ι) F × Matrix ρ (G ⊕ ι) F => x) 0 := .id
    have isZero : M.Computes (fun C : Matrix G G F => decide (C = 0)) 1 := (Machine.Poly.id.matrix_eq (.const 0)).poly.computes
    have test := Machine.Estimates.indicator (isZero.comp x.fst.toCols₁)
    have value := estimates.comp (x.snd.toCols₂.pair (x.snd.toCols₁.pair x.fst.toCols₂))
    have cleared : M.Estimates (fun x : Matrix G (G ⊕ ι) F × Matrix ρ (G ⊕ ι) F => ifCleared Θ x.1 x.2) (s + 5) :=
      ((test.mul value).mono (by linarith)).congr fun x => by by_cases zero : x.1.toCols₁ = 0 <;> simp [ifCleared, zero]
    have attempt := Machine.Estimates.ex (unif (Matrix G ρ F)) fun Ξ =>
      cleared.comp ((x.fst.add ((Machine.Computes.const Ξ).mul x.snd)).pair x.snd)
    exact (Machine.Estimates.reduced (Θ := tryClearing Θ) attempt hΘ.blockInvariant Machine.Computes.id.toCols₁
      Machine.Computes.id.toCols₂).mono (by linarith)
  rows S W hS := reduced_unit_mul hΘ.blockInvariant hS W.toCols₁ W.toCols₂
  marked := marked_withExtra fun P g hg Z => by
    obtain ⟨g, fixes, rfl⟩ := exists_eq_pad_of_mem hg
    refine (reduced_mul (tryClearing Θ) P Z _).trans (congrArg (reduced · P Z) (funext₂ fun B A => Law.ex_congr _ fun Ξ => ?_))
    rw [← Matrix.mul_assoc, ← Matrix.add_mul]
    generalize B + Ξ * A = B
    rw [← fromCols_toCols B, ← fromCols_toCols A, fromCols_mul_pad, fromCols_mul_pad]
    simp only [ifCleared, toCols₁_fromCols, toCols₂_fromCols, marked g fixes]
    rfl

end

/-- Moments that are within `v²` of those of a common function. -/
theorem isCommon_of_moments {Ω : Type} [Finite Ω] [Nonempty Ω] {y : Ω → ℝ} {v V κ : ℝ} (hκ : 0 ≤ κ) (pos : 0 ≤ v)
    (half : v ≤ 1 / 2) (noticeable : 2 * v ≤ V) (first : |𝔼 x, y x| ≤ v ^ 2) (second : V - v ^ 2 ≤ 𝔼 x, y x ^ 2)
    (fourth : 𝔼 x, y x ^ 4 ≤ κ * V ^ 2 + v ^ 2) : IsCommon v (4 * κ + 1) y := by
  have error : v ^ 2 ≤ v / 2 := by nlinarith
  have mean : (𝔼 x, y x) ^ 2 ≤ v ^ 2 := by grw [← sq_abs, show |𝔼 x, y x| ≤ v by linarith]
  have variance : V ≤ 2 * Var y := by
    rw [Law.variance_eq]
    linarith
  refine ⟨by linarith, ?_⟩
  calc 𝔼 x, y x ^ 4 ≤ κ * (2 * Var y) ^ 2 + Var y ^ 2 := fourth.trans (by gcongr <;> linarith)
    _ = (4 * κ + 1) * Var y ^ 2 := by ring

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ)

/-- Step 2 for admissible functions. Unless there is a weak solver, an admissible function with mean zero and a noticeable
second moment has a large fourth moment. -/
theorem no_common_admissible (e h a b : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : ∀ᶠ X in hard F A,
    ∀ (G : Type) [Fintype G] (Θ : AuxFn F G X.Row X.Col) (B : Finset X.Col) (V : ℝ), card G = e → B.card ≤ h → Admissible Θ →
      X.Estimates (fun x : X.Mat × Matrix X.Row G F × Matrix G X.Col F => Θ x.1 x.2.1 x.2.2) (X.N ^ b * X.s) →
      (∀ g ∈ fixing F B, ∀ Y D V, Θ (Y * g.matrix) D (V * g.matrix) = Θ Y D V) →
      1 / X.N ^ a ≤ V → auxMoment Θ 1 = 0 → V ≤ auxMoment Θ 2 → ¬auxMoment Θ 4 ≤ κ * V ^ 2 := by
  obtain ⟨c, c_pos, hc⟩ : ∃ c : ℝ, 0 < c ∧ 1 / ((card F : ℝ) ^ e) ^ e = c := ⟨_, by positivity, rfl⟩
  filter_upwards [hard_extend (no_common_invariant F A (e + (e + h)) (a + 1) (4 * κ + 1)) e (b + 1),
    of_large (large_fits F A (2 * e)), of_large (large_negligible F A (2 + 2 * (card F : ℝ) ^ e) ((a + 1) * 2)),
    of_large (large_le_length F A 21), of_large (large_le_length F A (2 / c ^ 2)), of_large (large_one_le_s F A)]
    with X step2 fits negligible long longer s_ge G _ Θ B V size few hΘ estimates marked noticeable first second fourth
  classical
  have : X.Fits G := fits _ (by omega)
  have : X.Fits (G ⊕ X.Row) := fits _ (by simp only [Fintype.card_sum, Setting.k]; omega)
  have : X.Fits (G ⊕ X.Col) := fits _ (by simp only [Fintype.card_sum, Setting.N]; omega)
  have : X.Fits (G ⊕ G ⊕ X.Col) := fits _ (by simp only [Fintype.card_sum, Setting.N]; omega)
  have one_le : (1 : ℝ) ≤ X.N := by linarith
  have cost : X.N ^ b * X.s + 20 ≤ X.N ^ (b + 1) * X.s := by
    have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := b) one_le) s_ge
    rw [pow_succ', mul_assoc]
    nlinarith
  -- The invariant of the longer codes has nearly the moments of `c Θ`. So it is common, against Step 2.
  have close (n : ℕ) : |𝔼 W, onLongerCodes Θ W ^ n - c ^ n * auxMoment Θ n| ≤ (1 / X.N ^ (a + 1)) ^ 2 := by
    have corners : Nat.card (Matrix G G F) = (card F ^ e) ^ e := (Nat.card_congr Matrix.of.symm).trans (by simp [size])
    have near := hΘ.moment_onLongerCodes (fun Y D V => estimates.abs_le (Y, D, V)) n
    rw [corners, Nat.cast_pow, Nat.cast_pow, hc, size] at near
    exact near.trans (negligible.1.trans_eq (by ring))
  refine step2 (G ⊕ X.Row) (G ⊕ G ⊕ X.Col) (by simp only [Fintype.card_sum, Setting.k]; omega)
    (by simp only [Fintype.card_sum, Setting.N]; omega) _ _ ((hΘ.invariant estimates marked).mono cost)
    (by rw [card_withExtra, card_withExtra]; omega) ?_
  have common : IsCommon (1 / X.N ^ (a + 1)) (4 * κ + 1) (onLongerCodes Θ) := by
    refine isCommon_of_moments (V := c ^ 2 * V) hκ (by positivity) ?_ ?_ (by simpa [first] using close 1) ?_ ?_
    · grw [← le_self_pow₀ one_le a.succ_ne_zero, ← long]
      norm_num
    · calc 2 * (1 / (X.N : ℝ) ^ (a + 1)) = 2 / X.N * (1 / X.N ^ a) := by ring
        _ ≤ c ^ 2 * V := by grw [(div_le_comm₀ (by positivity) (by positivity)).1 longer, noticeable]
    · linear_combination (abs_le.1 (close 2)).1 + c ^ 2 * second
    · linear_combination (abs_le.1 (close 4)).2 + c ^ 4 * fourth
  refine ⟨le_trans ?_ common.1, common.2⟩
  gcongr
  simp only [Fintype.card_sum, Setting.N]
  omega

end SearchToDecision
