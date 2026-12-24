import LatticeGap.Simulation.Equations
/-!
# Simulating the ciphertext (Lemma 11.4)

Bob's vector `u` is made as a public key is. The vector `b` and the number `c` come from one more sample, which is `√q`
times wider than the others and so is uniform by itself. Its error becomes the noise on the message.
-/
noncomputable section
namespace LatticeGap
open Complexity Filter Matrix Real

/-- The first eight binary digits of `z / q + σ / 2 + o / (256 q)` modulo 1. -/
def leadingDigits {q : ℕ} (z : ZMod q) (σ : F2) (o : ZMod (256 * q)) : ZMod 256 :=
  ((o + ((256 * z.val + 128 * q * σ.val : ℤ) : ZMod (256 * q))).val / q : ℕ)

/-- Bob's number depends on the noise only through its integer part at the scale `256 q`. -/
theorem floorGaussian_eq_leadingDigits {q : ℕ} [NeZero q] (z σ : ℤ) (c : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    floorGaussian 256 (256 * (z / q + σ / 2) + c / q) w =
      (floorGaussian (256 * q) c (q * w)).map (leadingDigits (z : ZMod q) (σ : F2)) := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have centre : q * (256 * (z / q + σ / 2) + c / q) = c + (256 * z + 128 * q * σ : ℤ) := by
    push_cast
    field_simp
    ring
  have same : ((256 * z + 128 * q * σ : ℤ) : ZMod (256 * q)) =
      (256 * (z : ZMod q).val + 128 * q * (σ : F2).val : ℤ) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.val_intCast, ZMod.val_intCast,
      Int.emod_def, Int.emod_def]
    exact ⟨z / q + σ / 2, by push_cast; ring⟩
  rw [floorGaussian_refine q _ hw, centre, floorGaussian_add_int _ _ (mul_nonneg pos.le hw), same]
  rfl

variable {n : ℕ} (q : Modulus n) (Q : Query n) (y : Fin n → ℤ) {V : Matrix (Fin (side n)) (Fin n) (ZMod q.val)}

/-- The coefficients of the wide sample, and the noise `256 q o` that it puts on the message. -/
def wideSample : Law ((Fin n → ZMod q.val) × ZMod (256 * q.val)) :=
  let c (a : Fin n) : ℚ := q.val * (Q.mask a).val / 2
  noisySample q.val (256 * q.val) (dualGaussian Q.gram (√q.val * width n q.val / √2) c) (fun a => c a)
    ((-256 : ℝ) • offset Q.target y) 0 (q.val * (256 * (width n q.val / √q.val)) * √Q.τ.val)

theorem Spans.law_vecMul (h : Spans V) : (unif (Vec n q.val)).map (· ᵥ* V) = unif (Fin n → ZMod q.val) :=
  law_of_surjective (.mk' (· ᵥ* V) (add_vecMul V)) h

/-- The closest point drops out of `c`, but for its parity, which takes the place of the message. -/
theorem lastSteps_eq (pos : 0 < n) (spans : Spans V) (r : Vec n q.val) : lastSteps q Q V (V *ᵥ ofInt y + r) =
    (wideSample q Q y).bind fun z => ((unif (Vec n q.val)).cond (· ᵥ* V = z.1)).map fun b =>
      (b, leadingDigits (b ⬝ᵥ r) (Q.mask ⬝ᵥ ofInt y) z.2) := by
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.2 q.prime.pos
  have hw := q.width_pos pos
  refine Law.ext' fun φ => ?_
  simp only [lastSteps, wideSample, noisySample, Law.ex_bind, Law.ex_map, zero_add]
  refine Law.ex_congr _ fun u => Eq.trans (Law.ex_congr_support _ fun b hb => ?_) (Law.ex_comm _ _ _)
  have solvable : 0 < (unif (Vec n q.val)).pr (· ᵥ* V = ofInt u) :=
    let ⟨b, hb⟩ := spans (ofInt u)
    Law.pr_pos_iff.2 ⟨b, by simp, hb⟩
  have solves : b ᵥ* V = ofInt u := ((Law.mem_support_cond solvable).1 hb).2
  have residue : (((b ⬝ᵥ (V *ᵥ ofInt y + r)).val - u ⬝ᵥ y : ℤ) : ZMod q.val) = b ⬝ᵥ r := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, dotProduct_add, dotProduct_mulVec, solves]
    simp [dotProduct]
  have parity : ((-∑ a, (Q.mask a).val * y a : ℤ) : F2) = Q.mask ⬝ᵥ ofInt y := by
    simp [dotProduct]
  generalize (b ⬝ᵥ (V *ᵥ ofInt y + r)).val = z at residue
  let x : ℝ := (ofInt u + fun a => ((q.val * (Q.mask a).val / 2 : ℚ) : ℝ)) ⬝ᵥ ((-256 : ℝ) • offset Q.target y)
  have centre : 256 * ((z / q.val - ∑ a, (u a / q.val + (Q.mask a).val / 2) * (Q.target a).val : ℚ) : ℝ) =
      256 * ((z - u ⬝ᵥ y : ℤ) / q.val + (-∑ a, (Q.mask a).val * y a : ℤ) / 2) + x / q.val := by
    have split : ∑ a, ((u a : ℝ) / q.val + (Q.mask a).val / 2) * (Q.target a).val =
        (∑ a, (u a : ℝ) * y a) / q.val + (∑ a, ((Q.mask a).val : ℝ) * y a) / 2 - x / (256 * q.val) := by
      simp only [x, dotProduct, offset, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofInt_apply, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by push_cast; field_simp; ring
    simp only [dotProduct]
    push_cast
    linear_combination -256 * split
  rw [centre, floorGaussian_eq_leadingDigits _ _ _ (by positivity), residue, parity, ← mul_assoc (q.val : ℝ)]
  rfl

/-- **Lemma 9.6** for the wide sample: its coefficients are uniform, and its noise is an independent Gaussian. -/
theorem close_wideSample : ∀ᶠ n : ℕ in atTop, ∀ (q : Modulus n) (Q : Query n) (y : Fin n → ℤ),
    IsNormalized Q.gram Q.target y → 1 / 2 ≤ Q.τ.val →
      Close (2 ^ (-n / 55 : ℝ)) (wideSample q Q y) ((unif _).prod (floorGaussian (256 * q.val) 0
        (q.val * (256 * (width n q.val / √q.val)) * √(Q.τ.val + quad Q.gram.real (offset Q.target y) / 2)))) := by
  have small : ∀ᶠ n : ℕ in atTop, 2 * (2 : ℝ) ^ (-n / 10 : ℝ) + 1 / 2 ^ n ≤ 2 ^ (-n / 55 : ℝ) := by
    have first : ∀ᶠ n : ℕ in atTop, 4 * (2 : ℝ) ^ (-n / 10 : ℝ) ≤ 2 ^ (-n / 55 : ℝ) := by growth
    have second : ∀ᶠ n : ℕ in atTop, 2 ≤ (2 : ℝ) ^ (-n / 55 : ℝ) * 2 ^ n := by growth
    filter_upwards [first, second] with n first second
    linear_combination (first + (div_le_iff₀ (by positivity)).2 second) / 2
  filter_upwards [isSpread_dualSample, small, eventually_gt_atTop 0] with n sample small pos q Q y normal half
  have hq : (0 : ℝ) < q.val := Nat.cast_pos.2 q.prime.pos
  have hG := Q.gram.posDef_rescaled pos
  have scale : q.val * (256 * (width n q.val / √q.val)) = |(-256 : ℝ)| * √q.val * width n q.val := by
    rw [abs_of_neg (by norm_num)]
    linear_combination 256 * width n q.val * div_sqrt (x := q.val)
  refine (sample q Q y normal half (one_le_sqrt.2 (Nat.one_le_cast.2 q.prime.pos)) (by norm_num) scale
    (256 * q.val) _ 0).close_unif.mono (le_trans ?_ small)
  have mass : ∑ v : Fin n → ZMod q.val, classMass ((√q.val ^ 2 / (0.99 ^ 2 * q.val)) • Q.gram.rescaled) v ≤
      1 + 1 / 2 ^ n := by
    rw [sq_sqrt hq.le]
    refine le_trans (Finset.sum_le_sum fun v _ => classMass_le_classMass (hG.smul (by positivity)) hG (fun z => ?_) v)
      ((sum_classMass_eq_theta hG).trans_le (normal.theta_rescaled_le pos))
    rw [quad_smul_left]
    exact le_mul_of_one_le_left (quad_nonneg hG z) ((one_le_div (by positivity)).2 (by linarith only [hq]))
  simp only [profile, ← Finset.mul_sum]
  have nonneg : (0 : ℝ) ≤ 2 ^ (-n / 10 : ℝ) := by positivity
  have le_one : (1 : ℝ) / 2 ^ n ≤ 1 := div_le_self zero_le_one (one_le_pow₀ one_le_two)
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_left mass (by positivity)) 1).trans ?_
  linear_combination mul_le_of_le_one_right nonneg le_one

/-- A uniform vector `b`, and Bob's number for the secret `r` and the bit `σ`, with noise of width `w`. -/
def keyAndNumber (r : Vec n q.val) (σ : F2) (w : ℝ) : Law (Vec n q.val × ZMod 256) :=
  (unif (Vec n q.val)).bind fun b =>
    (floorGaussian 256 (256 * ((b ⬝ᵥ r).val / q.val + σ.val / 2)) w).map fun c => (b, c)

/-- If the coefficients of the wide sample are uniform, then so is `b`, and `c` is Bob's number. -/
theorem keyAndNumber_eq (spans : Spans V) (r : Vec n q.val) (σ : F2) {w : ℝ} (hw : 0 ≤ w) : keyAndNumber q r σ w =
    ((unif (Fin n → ZMod q.val)).prod (floorGaussian (256 * q.val) 0 (q.val * w))).bind fun z =>
      ((unif (Vec n q.val)).cond (· ᵥ* V = z.1)).map fun b => (b, leadingDigits (b ⬝ᵥ r) σ z.2) := by
  have digits (z : ZMod q.val) := floorGaussian_eq_leadingDigits (q := q.val) z.val σ.val 0 hw
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, zero_div, add_zero] at digits
  conv_lhs => rw [keyAndNumber, ← (unif (Vec n q.val)).map_bind_cond (· ᵥ* V), spans.law_vecMul]
  refine Law.ext' fun φ => ?_
  simp only [digits, Law.ex_bind, Law.ex_map, Law.ex_prod]
  exact Law.ex_congr _ fun v => Law.ex_comm _ _ _

/-- The matrix is square, so its transpose is as good as the matrix; and `b` can be drawn after Bob's noise. -/
theorem underUniformKey_eq (σ : F2) (ν : ℝ) : underUniformKey n q.val σ ν =
    (unif (Mat n q.val)).bind fun A => ((floorGaussian q.val 0 (width n q.val * √ν)).iid (Fin (side n))).bind fun f =>
      ((floorGaussian q.val 0 (width n q.val * √ν)).iid (Fin (side n))).bind fun r =>
        (keyAndNumber q r σ (256 * (width n q.val / √q.val) * √ν)).map fun z => ((Aᵀ, z.1), f + A *ᵥ r, z.2) := by
  conv_lhs => rw [underUniformKey,
    ← law_bijective (Function.Involutive.bijective (f := fun A : Mat n q.val => Aᵀ) transpose_transpose), law_bind]
  refine Law.bind_congr _ fun A => (Law.bind_comm _ _ _).trans <| Law.bind_congr _ fun f =>
    (Law.bind_comm _ _ _).trans <| Law.bind_congr _ fun r => ?_
  rw [keyAndNumber, Law.bind_map, transpose_transpose]
  exact Law.bind_congr _ fun b => by rw [Law.map_map]

theorem cipherSimulator_eq (large : 2 ≤ n) : cipherSimulator q Q =
    (block (coefficientsAndError q { Q with mask := 0 } y 0) (side n)).bind fun B₁ =>
      (block (coefficientsAndError q { Q with mask := 0 } y 0) (side n)).bind fun B₂ =>
        ((unif (Mat n q.val)).cond fun A => B₁.1 + A * B₂.1 = 0).bind fun A =>
          (lastSteps q Q B₂.1 (B₂.1 *ᵥ ofInt y + B₂.2)).map fun z =>
            ((Aᵀ, z.1), B₁.1 *ᵥ ofInt y + B₁.2 + A *ᵥ (B₂.1 *ᵥ ofInt y + B₂.2), z.2) := by
  rw [cipherSimulator, equations_eq q _ y 0 large, Law.map_bind]
  refine Law.bind_congr _ fun B₁ => ?_
  rw [Law.map_bind]

/-- **Lemma 11.4.** The simulated ciphertext encrypts the parity, under a uniform key. -/
theorem cipherSimulator_simulates : ∀ᶠ n : ℕ in atTop, ∀ q : Modulus n,
    Simulates (2 ^ (-n / 60 : ℝ)) (cipherSimulator q) (underUniformKey n q.val) := by
  have small : ∀ᶠ n : ℕ in atTop, 2 * (2 : ℝ) ^ (-n / 55 : ℝ) ≤ 2 ^ (-n / 60 : ℝ) := by growth
  filter_upwards [hasUniformRatio_coefficientsAndError, close_wideSample, small, eventually_ge_atTop 2]
    with n ratio wide small large q Q y normal half
  have pos : 0 < n := by omega
  have hw := q.width_pos pos
  replace ratio := ratio q { Q with mask := 0 } y normal half 0
  replace wide := wide q Q y normal half
  have unblurred (ν) : blurredNoise n q.val 0 ν = floorGaussian q.val 0 (width n q.val * √ν) := by
    simp [blurredNoise, show ∀ i : ZMod (2 ^ 0), i.val = 0 from fun i => Nat.lt_one_iff.1 i.val_lt]
  simp only [zero_dotProduct, ZMod.val_zero, add_zero, unblurred] at ratio
  generalize Q.τ.val + quad Q.gram.real (offset Q.target y) / 2 = ν at ratio wide
  rw [cipherSimulator_eq q Q y large, underUniformKey_eq]
  refine (ratio.close (δ' := 2 ^ (-n / 55 : ℝ)) (by positivity) fun A B₁ B₂ spans related => ?_).mono
    (le_of_eq_of_le (by ring) small)
  rw [eliminate related, lastSteps_eq q Q y pos spans, keyAndNumber_eq q spans _ _ (by positivity),
    ← mul_assoc (q.val : ℝ)]
  exact (wide.bind_left _).map _

end LatticeGap
