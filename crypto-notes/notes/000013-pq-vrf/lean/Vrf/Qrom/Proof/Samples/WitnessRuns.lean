import Vrf.Qrom.Proof.Samples.WitnessFew
import Vrf.Qrom.Proof.Samples.WitnessKit
import Vrf.Qrom.Proof.Samples.WitnessNum
import Vrf.Qrom.Proof.Samples.Counts
import Quantum.Lift.Proof.Layers
/-! # The chances of the two attackers -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Matrix Finset
variable {N M K : ℕ}

theorem real_read [NeZero M] (O : Fin N → Bool) (e : Bool → ZMod M) (k : Run N M K) (E ψ) :
    (read e k).real (tab O) (ev O) E ψ = k.real (tab O) (ev O) E (shift univ (fun x => e (O x)) ψ) := rfl
theorem real_reflect [NeZero M] (k : Run N M K) (g val E ψ) : (reflect k).real g val E ψ = k.real g val E (mirror *ᵥ ψ) :=
  Fin.sum_univ_one _
def ind (y : Bool) : ℝ := if y then 1 else 0
/-- The share of marked points. -/
def share (O : Fin N → Bool) : ℝ := (∑ x, ind (O x)) / N
theorem share_unit (O : Fin N → Bool) : 0 ≤ share O ∧ share O ≤ 1 :=
  ⟨div_nonneg (sum_nonneg fun x _ => by unfold ind; split <;> norm_num) (Nat.cast_nonneg N),
    div_le_one_of_le₀ ((sum_le_card_nsmul _ _ 1 fun x _ => by unfold ind; split <;> norm_num).trans (by simp)) (Nat.cast_nonneg N)⟩
theorem share_moments (hN : 0 < N) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ex (Fin N) (coin p) share = p ∧ ex (Fin N) (coin p) (fun O => (share O - p) ^ 2) = p * (1 - p) / N ∧
      ex (Fin N) (coin p) (fun O => share O ^ 2) = p ^ 2 + p * (1 - p) / N := by
  have n : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  obtain ⟨a, b⟩ := moments (coin p) (fun y => ind y - p) (by simp [coin_true h0 h1, coin_false h0 h1, ind]; ring) N
  have v : ∑ y, (coin p y).toReal * (ind y - p) ^ 2 = p * (1 - p) := by simp [coin_true h0 h1, coin_false h0 h1, ind]; ring
  have e (O : Fin N → Bool) : share O = p + (∑ x, (ind (O x) - p)) / N := by simp [share]; field_simp; ring
  have L (c d f : ℝ) := ex_lin (coin p) c d f (fun O : Fin N → Bool => ∑ x, (ind (O x) - p)) fun O => (∑ x, (ind (O x) - p)) ^ 2
  simp only [a, b, v] at L
  refine ⟨(congrArg _ (funext fun O => ?_)).trans ((L p (N : ℝ)⁻¹ 0).trans (by ring)),
    (congrArg _ (funext fun O => ?_)).trans ((L 0 0 ((N : ℝ)⁻¹ ^ 2)).trans (by field_simp; ring)),
    (congrArg _ (funext fun O => ?_)).trans ((L (p ^ 2) (2 * p / N) ((N : ℝ)⁻¹ ^ 2)).trans (by field_simp; ring))⟩ <;> rw [e] <;> ring

/-! ## Grover's steps -/
def amp (O : Fin N → Bool) (c b : ℝ) (x : Fin N) : ℂ := flat N x * (c + b * (ind (O x) - share O) : ℝ)
theorem mean_amp (hN : 0 < N) (O : Fin N → Bool) (a b : ℝ) : (∑ x, ((a + b * ind (O x) : ℝ) : ℂ)) / N = (a + b * share O : ℝ) := by
  have n : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [share]; push_cast
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem real_steps (hN : 0 < N) (O : Fin N → Bool) (k j : ℕ) : (steps k).real (tab O) (ev O) (· = true)
    (vec (amp O (spin (share O) j).1 (spin (share O) j).2) 1) = (spin (share O) (j + k)).1 ^ 2 := by
  induction k generalizing j with
  | zero =>
    rw [steps, real_same (mass_wave hN 1), wave_eq, vec_dot, if_pos rfl, mul_one, pow_one, add_zero]
    generalize (spin (share O) j).1 = c; generalize (spin (share O) j).2 = b
    have := mean_amp hN O (c - b * share O) b
    rw [show star (flat N) ⬝ᵥ amp O c b = _ from flat_dot_mul _, sum_congr rfl (g := fun x => ((c - b * share O + b * ind (O x) : ℝ) : ℂ))
      fun x _ => by push_cast; ring, this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  | succ k ih =>
    rw [steps, real_read, real_reflect, shift_vec, mirror_vec, show j + (k + 1) = j + 1 + k by ring, ← ih]
    congr 2
    simp only [spin]
    generalize (spin (share O) j).1 = c; generalize (spin (share O) j).2 = b
    have m : ZMod.stdAddChar (N := 2) 1 = -1 := by
      have := ZMod.stdAddChar_coe (N := 2) 1
      push_cast at this
      rw [this, show 2 * (Real.pi : ℂ) * Complex.I * 1 / 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    have e (x) : amp O c b x * ZMod.stdAddChar (-((1 : ZMod 2) * if O x then 1 else 0)) =
        flat N x * ((c - b * share O) + (2 * b * share O - b - 2 * c) * ind (O x) : ℝ) := by
      unfold amp ind; cases O x
      · simp [sub_eq_add_neg]
      · simp [m]; ring
    funext x
    simp only [e, flat, ← mul_sum]
    rw [mul_div_assoc, mean_amp hN, amp, flat]; push_cast; ring
theorem fits_grover (hN : 0 < N) (k : ℕ) : Fits (grover N k) k k k := by
  refine ⟨⟨mass_wave hN 1, fun _ => ?_⟩, fun _ => ?_⟩
  · induction k with
    | zero => exact caps_same (mass_wave hN 1)
    | succ k ih => have := caps_read (fun y => if y then 1 else 0) (caps_reflect hN ih); rwa [add_comm 1 k] at this
  · induction k with
    | zero => exact fun _ => trivial
    | succ k ih => have := reads_read (fun y => if y then 1 else 0) (k := reflect (steps k)) (fun _ => ih) hN; rwa [add_comm 1 k] at this
theorem truth_grover (hN : 0 < N) (k : ℕ) (ν) : truth (grover N k) ν = ex (Fin N) ν fun O => (spin (share O) k).1 ^ 2 := by
  rw [truth_eq (fits_grover hN k)]
  refine congrArg _ (funext fun O => ?_)
  have := real_steps hN O k 0
  rw [zero_add, show amp O (spin (share O) 0).1 (spin (share O) 0).2 = flat N from funext fun x => by simp [amp, spin]] at this
  exact this
theorem grover_false (hN : 0 < N) (k : ℕ) : truth (grover N k) (.pure false) = 1 := by
  rw [truth_grover hN, ex_pure]; simp [share, ind, spin_zero]
theorem oneQuery : OneQuery := by
  have a (N : ℕ) (p : ℝ) (hN : 0 < N) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
      truth (grover N 1) (.pure false) - truth (grover N 1) (coin p) = 4 * p * (1 - p) * (1 - 1 / N) := by
    obtain ⟨a, -, b⟩ := share_moments hN h0 h1
    have := ex_lin (coin p) 1 (-4) 4 (share (N := N)) fun O => share O ^ 2
    rw [grover_false hN, truth_grover hN, (congrArg _ (funext fun O => by simp only [spin]; ring)).trans this, a, b]; ring
  refine ⟨fun N p hN h0 h1 => ⟨fits_grover hN 1, a N p hN h0 h1⟩, fun sim => ?_⟩
  refine le_trans ?_ ((rare (1 / 16) 3 sim (by norm_num) (by norm_num)).2 _ _)
  rw [a 64 _ (by norm_num) (by norm_num) (by norm_num), abs_of_nonneg] <;> norm_num
theorem square : Square := fun n hn => by
  intro B ν
  have hN : 0 < 12 * n ^ 2 := by positivity
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ 1 / (4 * n ^ 2) := by positivity
  have h1 : (1 : ℝ) / (4 * n ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have g : 1 / 2 ≤ truth B (.pure false) - truth B ν := by
    obtain ⟨a, -, b⟩ := share_moments hN h0 h1
    have := ex_mono ν (F := fun O : Fin (12 * n ^ 2) → Bool => (spin (share O) n).1 ^ 2)
      (F' := fun O => 1 + -4 * n ^ 2 * share O + 6 * n ^ 4 * share O ^ 2) fun O => by linarith [spin_sq (share_unit O).1 (share_unit O).2 n]
    rw [ex_lin, a, b, ← truth_grover hN] at this
    have e : 1 + -4 * (n : ℝ) ^ 2 * (1 / (4 * n ^ 2)) + 6 * n ^ 4 * ((1 / (4 * n ^ 2)) ^ 2 + 1 / (4 * n ^ 2) * (1 - 1 / (4 * n ^ 2)) /
      (12 * n ^ 2 : ℕ)) = 1 / 2 - 1 / (4 * n ^ 2) / 8 := by push_cast; field_simp; ring
    rw [grover_false hN]; linarith
  refine ⟨fits_grover hN n, g, fun r hr sim => le_trans ?_ ((rare _ r sim h0 h1).2 _ B)⟩
  have : (r : ℝ) * (1 / (4 * n ^ 2)) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [show (r : ℝ) ≤ n ^ 2 by exact_mod_cast hr]
  linarith [le_abs_self (truth B (.pure false) - truth B ν)]

/-! ## The turn of the control -/
theorem phase (y : Bool) : Complex.exp (Complex.I * Real.pi * sign y / 4) = ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I * sign y) := by
  have s : ((√2 : ℝ) : ℂ)⁻¹ = (√2 / 2 : ℝ) := by
    rw [← Complex.ofReal_inv]; congr 1; field_simp; simp
  rw [s, show Complex.I * Real.pi * sign y / 4 = (sign y * (Real.pi / 4) : ℝ) * Complex.I by cases y <;> simp [sign] <;> ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  cases y <;> simp only [sign, if_true, Bool.false_eq_true, if_false, neg_one_mul, one_mul, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four] <;> push_cast <;> ring
/-- Twice the square of the mean phase, less the mean of the squared phase. -/
theorem two_means {X : Type} [Fintype X] [Nonempty X] (χ : X → Bool) (t : X → ℂ) (ht : ∀ x, t x = ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I * sign (χ x))) :
    2 * ((∑ x, t x) / Fintype.card X) ^ 2 - (∑ x, t x * t x) / Fintype.card X =
      1 + Complex.I * ((∑ x, sign (χ x)) / Fintype.card X) - ((∑ x, sign (χ x)) / Fintype.card X) ^ 2 := by
  have n : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have s := root_sq 2
  have a : (∑ x, t x) / Fintype.card X = ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I * ((∑ x, sign (χ x)) / Fintype.card X)) := by
    simp only [ht, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; field_simp
  have b (x) : t x * t x = Complex.I * sign (χ x) := by
    rw [ht, mul_mul_mul_comm]; simp only [Nat.cast_ofNat] at s; rw [s]
    cases χ x <;> simp only [sign, if_true, Bool.false_eq_true, if_false] <;> linear_combination (1 / 2) * Complex.I_sq
  simp only [a, b, ← mul_sum, mul_div_assoc]
  generalize (∑ x, sign (χ x) : ℂ) / Fintype.card X = θ
  simp only [Nat.cast_ofNat] at s
  linear_combination 2 * (1 + Complex.I * θ) ^ 2 * s + θ ^ 2 * Complex.I_sq
theorem overlap : Overlap := fun X _ _ χ => by
  intro u T θ
  rw [← two_means χ _ fun x => phase (χ x)]
  have key (t : X → ℂ) : star u ⬝ᵥ (diagonal t * (2 • vecMulVec u (star u) - 1) * diagonal t) *ᵥ u =
      2 * ((∑ x, t x) / Fintype.card X) ^ 2 - (∑ x, t x * t x) / Fintype.card X := by
    have s := root_sq (Fintype.card X)
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct, mulVec_diagonal, Pi.sub_apply,
      Pi.smul_apply, Pi.star_apply, u, RCLike.star_def, map_inv₀, Complex.conj_ofReal, div_eq_mul_inv, ← s, ← mul_sum, ← sum_mul,
      op_smul_eq_mul]
    generalize ((√(Fintype.card X) : ℝ) : ℂ)⁻¹ = c
    rw [sum_congr rfl (g := fun x => t x * (2 * (c * (c * ((∑ x, t x) * c)))) - t x * t x * c) fun x _ => by ring,
      sum_sub_distrib, ← sum_mul, ← sum_mul]
    ring
  exact key _
/-- The two branches of the control. -/
def pair (g : Fin N → ℂ) : (slots N 8 K).Basis → ℂ := ((√2 : ℝ) : ℂ)⁻¹ • (vec (flat N) 0 + vec g 1)
theorem cat_dot (hN : 0 < N) (hK : 0 < K) (g : Fin N → ℂ) : star (cat (K := K)) ⬝ᵥ pair g = (1 + (star (flat N) ⬝ᵥ g) ^ K) / 2 := by
  have s := root_sq 2
  simp only [Nat.cast_ofNat] at s
  simp only [cat, pair, wave_eq, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, vec_dot,
    flat_flat hN, if_true, show ¬(0 : ZMod 8) = 1 by decide, show ¬(1 : ZMod 8) = 0 by decide, if_false, mul_zero, mul_one,
    zero_pow hK.ne', one_pow, smul_eq_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  linear_combination (1 + (star (flat N) ⬝ᵥ g) ^ K) * s
theorem mass_cat (hN : 0 < N) (hK : 0 < K) : mass (cat (N := N) (K := K)) = 1 := by
  have := (mass_eq_dot _).trans (cat_dot hN hK (flat N))
  rw [flat_flat hN, one_pow, add_self_div_two] at this
  exact Complex.ofReal_eq_one.1 this
theorem shift_pair (v : Fin N → ZMod 8) (g : Fin N → ℂ) :
    shift (S := slots N 8 K) univ v (pair g) = pair fun x => g x * ZMod.stdAddChar (-v x) := by
  rw [pair, shift_smul, shift_add, shift_vec, shift_vec]
  simp only [pair, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, one_mul]
theorem mirror_pair (hN : 0 < N) (g : Fin N → ℂ) : mirror *ᵥ pair (K := K) g = pair fun x => 2 * ((∑ y, g y) / N) - g x := by
  have n : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have : (fun x => 2 * ((∑ y, flat N y) / N) - flat N x) = flat N := funext fun x => by
    simp only [flat, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ n]; ring
  simp only [pair, mulVec_smul, mulVec_add, mirror_vec, this]
theorem fits_turner (hN : 0 < N) (hK : 0 < K) : Fits (turner N K) (2 * K) 2 (2 * K) := by
  rw [two_mul]
  exact ⟨⟨mass_cat hN hK, fun _ => caps_read _ (caps_reflect hN (caps_read _ (q := 0) (d := 0) (caps_same (mass_cat hN hK))))⟩,
    fun _ => reads_read _ (fun _ => reads_read _ (n := 0) (fun _ => trivial) hN) hN⟩
theorem truth_turner (hN : 0 < N) (hK : 0 < K) (ν) : truth (turner N K) ν = ex (Fin N) ν fun O => stay K (2 * share O - 1) := by
  rw [truth_eq (fits_turner hN hK)]
  refine congrArg _ (funext fun O => ?_)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have ht (y : Bool) : ZMod.stdAddChar (N := 8) (sign y) = ((√2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I * sign y) := by
    have := ZMod.stdAddChar_coe (N := 8) (sign y)
    rw [← phase, show (sign y : ZMod 8) = (sign y : ℤ) by cases y <;> rfl, this]
    congr 1; cases y <;> simp [sign] <;> ring
  have m := two_means O _ fun x => ht (O x)
  have e : (∑ x, sign (O x) : ℂ) / N = (2 * share O - 1 : ℝ) := by
    rw [show 2 * share O - 1 = -1 + 2 * share O by ring, ← mean_amp hN]
    congr 1; exact sum_congr rfl fun x _ => by cases O x <;> simp [sign, ind]; norm_num
  rw [Fintype.card_fin, e] at m
  refine (real_read ..).trans ((real_reflect ..).trans ((real_read ..).trans ((real_same (mass_cat hN hK) ..).trans ?_)))
  rw [show (turner N K).start = pair (flat N) from rfl, shift_pair, mirror_pair hN, shift_pair, cat_dot hN hK, stay, turned, ← m]
  congr 5
  simp only [neg_neg, flat_dot, flat, ← mul_sum, sub_mul, sum_sub_distrib, mul_assoc]
  have s := root_sq N
  generalize ((√N : ℝ) : ℂ)⁻¹ = c at *
  simp only [div_eq_mul_inv, ← s]; ring
theorem near_turner (hN : 0 < N) (hK : 0 < K) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |truth (turner N K) (signs θ) - stay K θ| ≤ 3 * K / √N := by
  have n : (0 : ℝ) < √N := Real.sqrt_pos.2 (Nat.cast_pos.2 hN)
  have n2 : (√N : ℝ) ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  obtain ⟨-, v, -⟩ := share_moments hN (p := (1 + θ) / 2) (by linarith) (by linarith)
  have pt (O : Fin N → Bool) : |stay K (2 * share O - 1) - stay K θ| ≤ 3 * K / √N / 2 + 6 * K * √N * (share O - (1 + θ) / 2) ^ 2 := by
    refine (stay_near K (abs_le.2 ⟨by linarith [share_unit O], by linarith [share_unit O]⟩) (abs_le.2 ⟨by linarith, h1⟩)).trans ?_
    have : |2 * share O - 1 - θ| ≤ 1 / √N / 2 + 2 * √N * (share O - (1 + θ) / 2) ^ 2 := by
      rw [show (share O - (1 + θ) / 2) ^ 2 = |2 * share O - 1 - θ| ^ 2 / 4 by rw [sq_abs]; ring]
      generalize |2 * share O - 1 - θ| = x
      refine le_of_mul_le_mul_left ?_ n
      rw [mul_add, show √N * (1 / √N / 2) = (1 / 2 : ℝ) by field_simp]
      nlinarith [sq_nonneg (√N * x - 1)]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  have w : 6 * K * √N * ((1 + θ) / 2 * (1 - (1 + θ) / 2) / N) ≤ 3 * K / √N / 2 := by
    rw [show 6 * K * √N * ((1 + θ) / 2 * (1 - (1 + θ) / 2) / N) = 3 * K / √N / 2 * (1 - θ ^ 2) by
      generalize (√N : ℝ) = s at *; rw [← n2]; field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  have up := ex_mono (signs θ) (F := fun O : Fin N → Bool => stay K (2 * share O - 1)) (F' := fun O => (stay K θ + 3 * K / √N / 2) +
    6 * K * √N * (share O - (1 + θ) / 2) ^ 2 + 0 * 0) fun O => by linarith [(abs_le.1 (pt O)).2]
  have lo := ex_mono (signs θ) (F' := fun O : Fin N → Bool => stay K (2 * share O - 1)) (F := fun O => (stay K θ - 3 * K / √N / 2) +
    -(6 * K * √N) * (share O - (1 + θ) / 2) ^ 2 + 0 * 0) fun O => by linarith [(abs_le.1 (pt O)).1]
  rw [ex_lin _ _ _ _ _ fun _ => 0, signs, v] at up lo
  rw [truth_turner hN hK, signs]
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem work_two (K : ℕ) : Core.work (2 * K) 2 0 = 16 * K := by
  rw [Core.work, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by positivity)]; ring
theorem angle (h : 4 ≤ K) : 0 ≤ Real.pi / K ∧ Real.pi / K ≤ 1 := by
  have k : (4 : ℝ) ≤ K := by exact_mod_cast h
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith [Real.pi_le_four]⟩
theorem decides : Decides := fun N K hN h => by
  intro θ
  have hK : 0 < K := by omega
  have a := (abs_le.1 (near_turner hN hK le_rfl zero_le_one)).1
  have b := (abs_le.1 (near_turner hN hK (angle h).1 (angle h).2)).2
  have k : (0 : ℝ) < K := Nat.cast_pos.2 hK
  refine ⟨fits_turner hN hK, ?_, by linarith [stay_zero K], by linarith [stay_pi h]⟩
  rw [work_two]; simp only [θ]; field_simp
theorem four_holds : Four := fun N K hN hK => by
  have one (x : Fin N) (e : Bool → ZMod 8) : Law.Plain Sum.isRight (.ask (.inr x) fun y => .ret (e y) :
    Prog (Empty ⊕ Fin N) (Both (fun _ => Unit) (Fin N) Bool) (ZMod 8)) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  have u (c) := Lifting.unrolls _ _ _ _ _ (turner N K) Sum.isRight c bit 1 (K + (K + 0)) 2 0
    (fun | .inr _, _ => fun | false, false, _ | true, true, _ => rfl | false, true, h | true, false, h => by cases h)
    ⟨mass_cat hN hK, fun _ => caps_read _ (caps_reflect hN (caps_read _ (d := 0) (caps_same (mass_cat hN hK)) fun x => one x _))
      fun x => one x _⟩
  simp only [show 2 * 1 * (K + (K + 0)) = 4 * K by ring] at u
  have k : (0 : ℝ) < K := Nat.cast_pos.2 hK
  refine ⟨(u _).1, ⟨⟨(u Sum.isRight).1.1, fun i => ((u _).1.2 i).mono ?_ le_rfl le_rfl le_rfl⟩,
    fun i => reads_of_caps (fun _ => rfl) ((u Sum.isRight).1.2 i) le_rfl⟩, ?_, fun ν => ?_⟩
  · rintro _ ⟨x | x, -, rfl⟩
    · exact x.elim
    · exact fun _ => trivial
  · rw [Core.work, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num
  · rw [truth_mean, truth_mean]
    refine congrArg _ (sum_congr rfl fun O _ => congrArg _ ?_)
    unfold mean
    rw [(u Sum.isRight).2 () _ (fixedHost (tab O)) () fun _ _ _ => ⟨_, rfl⟩]; rfl
theorem shallow : Shallow := fun K h r hr sim => by
  have same := (four_holds (900 * K ^ 2) K (by positivity) (by omega)).2.2.2
  have k : (16 : ℝ) ≤ K := by exact_mod_cast h
  obtain ⟨-, -, a, b⟩ := decides (900 * K ^ 2) K (by positivity) (by omega)
  have e : 3 * (K : ℝ) / √(900 * K ^ 2 : ℕ) = 1 / 10 := by
    rw [show ((900 * K ^ 2 : ℕ) : ℝ) = (30 * K) ^ 2 by push_cast; ring, Real.sqrt_sq (by positivity)]; field_simp; norm_num
  rw [e, ← same] at a b
  refine le_trans ?_ (half_le _ sim _ _ (faint _ r sim (angle (by omega)).1 (angle (by omega)).2))
  have p := Real.pi_lt_d2; have p0 := Real.pi_pos
  have c : Real.pi / K ≤ 1 / 5 := by rw [div_le_iff₀ (by linarith)]; linarith
  have d : √r ≤ K / 20 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (400 * r : ℝ) ≤ K ^ 2 by exact_mod_cast hr]⟩
  have f : Real.pi / K * √r ≤ Real.pi / 20 := (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by field_simp)
  have g : Real.pi ^ 2 * (Real.pi / K) ^ 2 ≤ 10 * (1 / 5) ^ 2 := by gcongr; nlinarith
  linarith [le_abs_self (truth (four (900 * K ^ 2) K) (signs 0) - truth (four (900 * K ^ 2) K) (signs (Real.pi / K)))]
end Vrf.Qrom.Samples.Witness
