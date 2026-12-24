import LpnToLwe.Definitions
import Shared.Cryptography.Noise.LPN
import Shared.Cryptography.Noise.Sanity
import Shared.Cryptography.Sanity
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.GrowthTactic
import Shared.Probability.Basic
import Shared.Probability.Gaussian.Modular

/-!
# Tests of the definitions

LWE with too much noise is hard for a trivial reason, since its samples are close to uniform. We check that the theorems
are not about that case, either for LWE or for rounding. In the other direction, each notion of hardness fails where it
should: Gaussian elimination is an attacker, and it wins when there is too little noise.

The shared library tests LPN (`lpn_half`, `lpn_without_noise`, `lpn_far`) and the Gaussian (`mass_discreteGaussianMod`).
Weak one-wayness is tested from both sides where it is used: it follows from the textbook notions
(`weakOneWay_of_exists`, `LinearSpaceOneWay.weak`), and brute force bounds its hardness (`GoodLength.hardness_le`).
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Filter Matrix Finset

/-- The attacker of a one-way function is shown its whole program. -/
theorem step_bits_injective (S : ℕ) : Function.Injective (bits : Step S → _) := fun s s' h => by
  have := Faithful.inj (a₁ := (s.target, s.left, s.right, s.op, s.marked))
    (a₂ := (s'.target, s'.left, s'.right, s'.op, s'.marked)) h
  cases s; cases s'
  simpa using this

/-- The number in `Program.registers` counts steps: the registers are the result of the first `t` steps, in order. -/
theorem registers_eq_foldl {S τ ℓ : ℕ} (f : Program S τ) (σ : Str ℓ) (t : ℕ) :
    f.registers σ t = ((List.ofFn f).take t).foldl (fun reg s => s.apply reg) (f.registers σ 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.take_add_one, List.foldl_append, ← ih, Program.registers]
    split_ifs with h <;> simp [h]

/-- The failure probability of Definition 14.1 gives a good length even if it holds only for circuits of half the size.
The other half can translate between encodings of programs and outputs. -/
theorem goodLength_of_margin {ℓ S τ : ℕ} {h : ℝ} (two : 2 ≤ h) (hℓ : ℓ ≤ S) {programs : Law (Program S τ)}
    (hard : OneWayFamily programs (fun f (σ : Str ℓ) => f.output σ) ⌊(2 : ℝ) ^ (h - 1)⌋₊ (1 - (2 : ℝ) ^ (-h / 200))) :
    GoodLength ℓ (h - 1) S τ :=
  ⟨h - 1, S, τ, programs, le_rfl, hℓ, le_rfl, le_rfl, fun A hA => (hard A hA).trans
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) _)⟩

/-! ## The conclusions are about computation -/

/-- LWE is statistically far from uniform if the modulus is 24 times the width, once there are `3 n log q` samples or so.
An unbounded attacker looks for a secret under which three quarters of the errors are below three times the width. -/
theorem lwe_far_from_uniform (q : ℕ) [NeZero q] {s : ℝ} (hs : 1 ≤ s) (hq : 24 * s ≤ q) (n m : ℕ) (hm : 0 < m) :
    3 / 4 - (q : ℝ) ^ n * (3 / 4) ^ m ≤ statDist (lwe q n m (discreteGaussianMod q s)).sample (unif _) := by
  classical
  let small : Finset (ZMod q) := (Ioo (-⌈3 * s⌉) ⌈3 * s⌉).image Int.cast
  let Mostly (e : Fin m → ZMod q) := 4 * #{i | e i ∉ small} ≤ m
  let Explained (p : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)) := ∃ x, Mostly (p.2 - p.1 *ᵥ x)
  have rare : (discreteGaussianMod q s).pr (· ∉ small) ≤ 1 / 16 := by
    refine (pr_discreteGaussianMod_le (B := 3 * s) (NeZero.pos q) (by linarith) (by linarith) fun x far => ?_).trans ?_
    · have : ⌈3 * s⌉ ≤ |x| := not_lt.1 fun near => far (mem_image_of_mem _ (mem_Ioo.2 (abs_lt.1 near)))
      exact_mod_cast Int.ceil_le.1 this
    have : (32 : ℝ) ≤ Real.exp (1 / 2) ^ 9 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 9)
    rw [show gaussianWeight s (3 * s) = (Real.exp (1 / 2) ^ 9)⁻¹ by
      rw [gaussianWeight, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; field_simp; norm_num]
    linarith [inv_anti₀ (by norm_num) this]
  have real : 3 / 4 ≤ (lwe q n m (discreteGaussianMod q s)).sample.pr Explained := by
    let errors := (discreteGaussianMod q s).iid (Fin m)
    have markov : errors.pr (¬Mostly ·) ≤ 1 / 4 := by
      refine le_trans (errors.pr_mono fun e h => ?_) ((errors.pr_ge_le (φ := fun e => (#{i | e i ∉ small} : ℝ))
        (fun _ => Nat.cast_nonneg _) (by positivity : (0 : ℝ) < m / 4)).trans ?_)
      · exact (div_le_iff₀' (by norm_num)).2 (by exact_mod_cast (not_le.1 h).le)
      rw [div_le_iff₀ (by positivity), errors.ex_card_filter univ fun i e => e i ∉ small]
      exact (sum_le_sum fun i _ =>
        (Law.pr_pi_apply (fun _ => discreteGaussianMod q s) i (· ∉ small)).trans_le rare).trans_eq
        (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    rw [Law.pr_not] at markov
    simp only [NoisyEquations.sample, NoisyEquations.planted, lwe, Law.pr_map, Law.pr_bind]
    refine Law.const_le_ex _ fun A => Law.const_le_ex _ fun x => (by linarith : 3 / 4 ≤ errors.pr Mostly).trans ?_
    exact errors.pr_mono fun e h => ⟨x, by rwa [add_sub_cancel_left]⟩
  -- For a uniform vector, use Markov's inequality with the score 2 for a small entry and 1/8 for any other.
  have chance : (unif (Fin m → ZMod q)).pr Mostly ≤ (3 / 4) ^ m := by
    let score (v : ZMod q) : ℝ := 2 / if v ∉ small then 16 else 1
    have nonneg (v) : 0 ≤ score v := by simp only [score]; split_ifs <;> norm_num
    have mean : (unif (ZMod q)).ex score ≤ 3 / 4 := by
      have few : (unif (ZMod q)).pr (· ∈ small) ≤ 5 / 16 := by
        rw [pr_unif_mem, ZMod.card]
        have ceil := Int.ceil_lt_add_one (3 * s)
        have pos : 0 < ⌈3 * s⌉ := Int.ceil_pos.2 (by linarith)
        have count : (#small : ℤ) ≤ 2 * ⌈3 * s⌉ - 1 :=
          (Nat.cast_le.2 card_image_le).trans (by rw [Int.card_Ioo]; omega)
        have count : (#small : ℝ) ≤ 2 * ⌈3 * s⌉ - 1 := by exact_mod_cast count
        rw [div_le_iff₀ (by linarith)]
        linarith
      simp only [score, ite_not, apply_ite ((2 : ℝ) / ·), Law.ex_ite]
      linarith
    rw [unif_fun]
    refine (Law.pr_le_ex _ (φ := fun e => ∏ i, score (e i)) (fun _ => prod_nonneg fun _ _ => nonneg _)
      fun e h => ?_).trans ?_
    · simp only [score, prod_div_distrib, prod_ite, prod_const, one_pow, mul_one, card_univ, Fintype.card_fin]
      rw [one_le_div (by positivity), show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    · rw [Law.ex_pi_prod _ fun _ => score, prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Law.ex_nonneg _ _ nonneg) mean m
  have uniform : (unif _).pr Explained ≤ (q : ℝ) ^ n * (3 / 4) ^ m := by
    refine (Law.pr_exists_le_card_mul_const _ (p := (3 / 4) ^ m) fun x => ?_).trans (by simp)
    rw [pr_unif_prod]
    exact Law.ex_le_const _ fun A => (pr_unif_equiv (Equiv.subRight (A *ᵥ x)) Mostly).trans_le chance
  linarith [le_of_abs_le (close_statDist (lwe q n m (discreteGaussianMod q s)).sample (unif _) Explained)]

/-- Learning with rounding is far from uniform too, since a matrix has at most `q ^ n` right-hand sides. -/
theorem lwr_far_from_uniform (q p : ℕ) [NeZero q] [NeZero p] (n m : ℕ) :
    1 - (q : ℝ) ^ n / p ^ m ≤ statDist (lwr q p n m) (unif _) := by
  classical
  let Explained (z : Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod p)) :=
    ∃ x : Fin n → ZMod q, z.2 = fun i => ((((z.1 *ᵥ x) i).val * p / q : ℕ) : ZMod p)
  have real : 1 ≤ (lwr q p n m).pr Explained :=
    Law.const_le_ex (unif (Matrix (Fin m) (Fin n) (ZMod q))) fun A => Law.const_le_ex (unif (Fin n → ZMod q)) fun x =>
      (ite_eq_left ⟨x, rfl⟩).ge
  have uniform : (unif _).pr Explained ≤ (q : ℝ) ^ n / p ^ m := by
    refine (Law.pr_exists_le_card_mul_const _ (p := 1 / (p : ℝ) ^ m) fun x => ?_).trans (by simp [div_eq_mul_inv])
    rw [pr_unif_prod]
    exact Law.ex_le_const _ fun A => by simp [pr_unif_eq]
  linarith [le_of_abs_le (close_statDist (lwr q p n m) (unif _) Explained)]

/-! ## Too little noise is broken -/

/-- The gates that Gaussian elimination needs in dimension `k`. -/
abbrev elimination (k : ℕ) : ℕ := 21 * (k + 1) ^ 5 + 2 * k * (k + 1) + 2 * k + 1

private theorem half_eq (k : ℕ) : 1 - (2 : ℝ) ^ k / 2 ^ (k + 1) = 1 / 2 := by rw [pow_succ]; field_simp; norm_num

private theorem bernoulliBits_zero (m : ℕ) : bernoulliBits (Fin m) 0 = .pure 0 := by
  rw [bernoulliBits, bernoulliBit, coin_zero]
  exact Law.pi_pure _

/-- Independent errors are all zero, unless one of them is not. -/
private theorem close_zero {R : Type} [Zero R] {χ : Law R} {δ : ℝ} (h : χ.pr (· ≠ 0) ≤ δ) (m : ℕ) :
    Close (m * δ) (χ.iid (Fin m)) (.pure 0) := by
  have one : Close δ χ (.pure 0) := by
    convert (close_map_map χ id fun _ => 0).mono h using 1
    exacts [(Law.map_id χ).symm, (Law.bind_const _ _).symm]
  simpa [Pi.zero_def] using one.iid (Fin m)

/-- Exact equations modulo an even number are told from uniform ones by their lowest bits. -/
theorem exact_equations_are_easy {q k S : ℕ} [NeZero q] (even : 2 ∣ q) {ε : ℝ} (hS : elimination k ≤ S)
    (h : (law fun p : Matrix (Fin (k + 2)) (Fin k) (ZMod q) × (Fin k → ZMod q) => (p.1, p.1 *ᵥ p.2)) ≈[S, ε] unif _) :
    1 / 4 ≤ ε := by
  let parity : ZMod q →+* F2 := ZMod.castHom even F2
  let low : Idx (ZMod q) := ⟨0, Nat.clog_pos one_lt_two (Nat.le_of_dvd (NeZero.pos q) even)⟩
  have lowest (x : ZMod q) : bit low x = parity x := by
    show ((x.val / 2 ^ 0 : ℕ) : F2) = _
    simp [parity]
  let reduce (m : ℕ) : Matrix (Fin (k + 2)) (Fin k) (ZMod q) × (Fin m → ZMod q) →+ Matrix _ _ F2 × Str m :=
    parity.toAddMonoidHom.mapMatrix.prodMap (parity.toAddMonoidHom.compLeft _)
  have uniform (m : ℕ) : law (reduce m) = unif _ := by
    obtain ⟨up, hup⟩ := (ZMod.ringHom_surjective parity).hasRightInverse
    exact law_of_surjective _ fun z => ⟨(z.1.map up, up ∘ z.2), by ext <;> exact hup _⟩
  have proj : IsProj (reduce (k + 2)) := by
    rintro (⟨i, j, _⟩ | ⟨i, _⟩)
    exacts [.inl ⟨.inl ⟨i, j, low⟩, funext fun p => lowest _⟩, .inl ⟨.inr ⟨i, low⟩, funext fun p => lowest _⟩]
  have binary : (lpn k (k + 1 + 1) 0).DecisionHard S ε := by
    have commutes (p) : reduce (k + 2) (p.1, p.1 *ᵥ p.2) = ((reduce k p).1, (reduce k p).1 *ᵥ (reduce k p).2) :=
      Prod.ext rfl (funext (parity.map_mulVec p.1 p.2))
    have := h.map_proj proj
    rw [law_map, unif_map, uniform, ← unif_prod_unif, law_congr commutes,
      law_comp (uniform k) fun z => (z.1, z.1 *ᵥ z.2), law_prod] at this
    simp only [NoisyEquations.DecisionHard, NoisyEquations.sample_eq, lpn, bernoulliBits_zero, Law.map_pure, add_zero]
    exact this
  have := lpn_without_noise (lpn_search_of_decision binary le_rfl (by norm_num) hS) k.le_succ
  rw [half_eq] at this
  norm_num at this
  linarith

/-- Learning with rounding is easy if nothing is rounded away. -/
theorem not_lwrHard_self (q : ℕ → ℕ) [∀ n, NeZero (q n)] (even : ∀ n, 2 ∣ q n) : ¬LWRHard q q := fun h => by
  have large : ∀ᶠ n : ℕ in atTop, 21 * (n + 1) ^ 5 + 2 * n * (n + 1) + 2 * n + 1 ≤ n ^ 6 ∧ n + 2 ≤ n ^ 6 ∧
    1 / ((n ^ 6 : ℕ) : ℝ) < 1 / 4 := by growth
  obtain ⟨n, h, size, samples, small⟩ := (Eventually.and (h 6) large).exists
  refine small.not_ge (exact_equations_are_easy (even n) size ?_)
  convert h (n + 2) samples using 1
  rw [law_prod]
  simp only [lwr, Nat.mul_div_cancel _ (NeZero.pos (q n)), ZMod.natCast_zmod_val]
  rfl

/-- LWE is easy if the errors are so narrow that `n + 2` of them vanish together. -/
theorem not_lweHard_narrow (q : ℕ → ℕ) [∀ n, NeZero (q n)] (even : ∀ n, 2 ∣ q n) :
    ¬LWEHard q fun n => 1 / (2 * √(Real.log n)) := fun h => by
  have large : ∀ᶠ n : ℕ in atTop, 21 * (n + 1) ^ 5 + 2 * n * (n + 1) + 2 * n + 1 ≤ n ^ 6 ∧ n + 2 ≤ n ^ 6 ∧
    1 / ((n ^ 6 : ℕ) : ℝ) + (n + 2 : ℕ) * (2 * (1 / (n : ℝ) ^ 2)) < 1 / 4 := by growth
  obtain ⟨n, ⟨h, size, samples, small⟩, hn⟩ := ((Eventually.and (h 6) large).and (eventually_gt_atTop 1)).exists
  have pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have rare : (discreteGaussianMod (q n) (1 / (2 * √(Real.log n)))).pr (· ≠ 0) ≤ 2 * (1 / (n : ℝ) ^ 2) := by
    refine (pr_discreteGaussianMod_le (B := 1) (NeZero.pos _) (by positivity) zero_le_one fun x ne => ?_).trans_eq ?_
    · exact_mod_cast Int.one_le_abs fun zero => ne (by simp [zero])
    · rw [gaussianWeight, show -(1 : ℝ) ^ 2 / (2 * (1 / (2 * √(Real.log n))) ^ 2) = -((2 : ℕ) * Real.log n) by
        rw [div_pow, mul_pow, Real.sq_sqrt pos.le]; field_simp; norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  have exact := (h (n + 2) samples).of_close (P' := ⟨unif _, unif _, .pure 0⟩) (.refl _) (.refl _) (close_zero rare _)
  refine small.not_ge (exact_equations_are_easy (even n) size ?_)
  simp only [NoisyEquations.DecisionHard, NoisyEquations.sample_eq, unif_prod_unif, Law.map_pure, add_zero, mul_zero,
    zero_add] at exact
  rwa [law_prod]

/-- The assumption on LPN can only hold for `φ < 1`. At the rate `1 / k`, the first `k + 1` equations are often exact. -/
theorem not_lpnHard {φ : ℝ} (hφ : 1 ≤ φ) : ¬LPNHard φ := fun h => by
  have large : ∀ᶠ k : ℕ in atTop, 21 * (k + 1) ^ 5 + 2 * k * (k + 1) + 2 * k + 1 ≤ k ^ 6 ∧ k + 2 ≤ k ^ 6 ∧
    Real.exp 4 * (4 * (1 / ((k ^ 6 : ℕ) : ℝ))) < 1 / 2 := by growth
  obtain ⟨k, ⟨h, size, samples, small⟩, hk⟩ := ((Eventually.and (h 6) large).and (eventually_ge_atTop 4)).exists
  have four : (4 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨η, hη⟩ : ∃ η, η = (k : ℝ) ^ (-φ) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := hη ▸ by positivity
  have rate : η * k ≤ 1 := by
    rw [hη, ← Real.rpow_add_one (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have quarter : η ≤ 1 / 4 := by nlinarith
  have often : Real.exp (-4) ≤ (bernoulliBits (Fin (k + 1)) η).pr fun e => ∀ i, e i = 0 := by
    have one : (bernoulliBit η).pr (· = 0) = 1 - η := by
      linarith [pr_bernoulliBit_ne_zero η0 (by linarith), (bernoulliBit η).pr_not (· = 0)]
    have step : Real.exp (-(2 * η)) ≤ 1 - η := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [Real.add_one_le_exp (2 * η)]
    rw [bernoulliBits, Law.pr_pi_forall _ fun _ (b : F2) => b = 0, prod_const, card_univ, Fintype.card_fin, one]
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le step _)
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have search := lpn_search_of_decision (η := η) (by subst hη; exact h (k + 1 + 1) samples) η0 (by linarith) size
  have exact := search.of_error_le (χ := bernoulliBits (Fin (k + 1)) 0) (Real.exp_pos 4).le fun E => by
    rw [bernoulliBits_zero]
    by_cases zero : E 0
    · refine (Law.pr_le_one _ _).trans ((Real.exp_zero.symm.trans (by rw [← Real.exp_add]; norm_num)).le.trans
        (mul_le_mul_of_nonneg_left (often.trans (Law.pr_mono _ fun e he => funext he ▸ zero)) (Real.exp_pos 4).le))
    · exact le_trans (by simp [Law.pr, zero]) (mul_nonneg (Real.exp_pos 4).le (Law.pr_nonneg _ _))
  refine small.not_ge (((half_eq k).symm.trans_le (lpn_without_noise exact k.le_succ)).trans ?_)
  gcongr
  rw [div_le_iff₀ (by linarith)]
  nlinarith [show (0 : ℝ) ≤ 1 / ((k ^ 6 : ℕ) : ℝ) by positivity]

/-- The search problem of Lemma 14.2 is easy too when there is too little noise. -/
theorem not_subexponentialLPN {φ : ℝ} (hφ : 1 < φ) : ¬SubexponentialLPN φ := fun ⟨θ, hθ, h⟩ => by
  have large : ∀ᶠ k : ℕ in atTop, (21 * (8 * k) ^ 5 + 2 * k * (8 * k) : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) ^ θ ∧
    8 * k * (k : ℝ) ^ (-φ) < 1 / 4 ∧ (k : ℝ) ^ (-φ) ≤ 1 ∧ (2 : ℝ) ^ k / 2 ^ (8 * k) ≤ 1 / 4 := by growth
  obtain ⟨k, h, size, rare, rate, determined⟩ := (h.and large).exists
  have exact := h.of_close (P' := lpn k (8 * k) 0) (.refl _) (.refl _)
    (bernoulliBits_zero _ ▸ close_zero (pr_bernoulliBit_ne_zero (by positivity) rate).le _)
  have := lpn_without_noise (Unpredictable.mono exact (Nat.le_floor (by push_cast; exact size)) le_rfl) (by omega)
  push_cast at this
  linarith

/-! ## The machine of Theorem 1.3 -/

/-- A machine without work tapes that prints its input. -/
def copier : TuringMachine where
  states := 1
  tapes := 0
  start := 0
  action _ c _ := { next := c.map fun _ => 0, inputMove := .right, write := Fin.elim0, move := Fin.elim0, print := c }

/-- The bounds on time and space in `LinearSpaceOneWay` can be met. -/
theorem copier_is_efficient (x : List Bool) : copier.Outputs x x (x.length + 1) ∧ copier.UsesSpace x 0 := by
  have run (t : ℕ) (ht : t ≤ x.length) :
      (copier.run x t).state = some copier.start ∧ (copier.run x t).inputHead = t + 1 ∧
        (copier.run x t).output = x.take t := by
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨state, head, output⟩ := ih (by omega)
      simp only [TuringMachine.run, TuringMachine.step, state, head, output]
      refine ⟨by simp [copier, TuringMachine.inputCell, show t < x.length from ht], ?_, List.take_add_one.symm⟩
      simp only [copier, Move.offset]
      omega
  obtain ⟨state, head, output⟩ := run _ le_rfl
  refine ⟨?_, fun _ k => k.elim0⟩
  simp only [TuringMachine.Outputs, TuringMachine.run, TuringMachine.step, state, head, output]
  simp [copier, TuringMachine.inputCell]

/-- The attacker can read the output that it is shown, so this function is not one-way. -/
theorem not_oneWay_copy {ℓ T : ℕ} (hT : ℓ ≤ T) (S : ℕ) :
    ¬OneWay (fun (x : Fin ℓ → Bool) (i : Fin T) => (List.ofFn x)[i.val]?) S (1 / 2) := fun h => by
  have read : IsProj fun (y : Fin T → Option Bool) (r : Fin ℓ) => (y (r.castLE hT)).getD false := fun j =>
    .inl ⟨⟨j.1.castLE hT, Sum.inr ()⟩, funext fun y => by
      show bit (α := Option Bool) (Sum.inr ()) (y _) = bit (α := Bool) () ((y _).getD false)
      cases y (j.1.castLE hT) <;> rfl⟩
  exact absurd (h.one_le read.hasCirc fun x => by simp) (by norm_num)

end LpnToLwe
