import RandomWiring.ImaginaryFault
import RandomWiring.Obstruction.Levels
import RandomWiring.Plaintexts.Sizes
import Shared.LinearAlgebra.GrowthTactic
import Shared.LinearAlgebra.Logb

/-! # What holds for all large block lengths -/

noncomputable section
namespace RandomWiring
open Complexity Filter

variable {F : Type} [Words F] {a h : ℕ}

/-! ## The block length and the diffusion -/

theorem le_blockLength (three_le : 3 ≤ a) : h ≤ blockLength F a h :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ width_pos)

variable (F) in
theorem tendsto_blockLength (three_le : 3 ≤ a) : Tendsto (blockLength F a) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_blockLength three_le) tendsto_id

theorem tendsto_diffusion (three_le : 3 ≤ a) : Tendsto (diffusion a) atTop atTop :=
  (Real.tendsto_logb_atTop (by exact_mod_cast (by omega : 1 < a))).comp <| tendsto_natCast_atTop_atTop.comp <|
    tendsto_atTop_mono (fun h => Nat.le_mul_of_pos_right h (by omega)) tendsto_id

/-- Going `s D` rounds multiplies the number of wires by at most `n ^ s`. -/
theorem pow_le_blockLength_rpow (three_le : 3 ≤ a) (h_pos : 0 < h) {x : ℕ} {s : ℝ} (s_nonneg : 0 ≤ s)
    (le : x ≤ s * diffusion a h) : (a : ℝ) ^ x ≤ (blockLength F a h : ℝ) ^ s := by
  have one_lt : (1 : ℝ) < a := by exact_mod_cast (by omega : 1 < a)
  calc (a : ℝ) ^ x ≤ (a : ℝ) ^ (diffusion a h * s) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_lt.le (by linarith)
    _ = ((h * a : ℕ) : ℝ) ^ s := by
        rw [Real.rpow_mul (by linarith), diffusion,
          Real.rpow_logb (by linarith) one_lt.ne' (Nat.cast_pos.2 (Nat.mul_pos h_pos (by omega)))]
    _ ≤ _ := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.le_mul_of_pos_right _ width_pos)) s_nonneg

/-- An attacker of size `2 ^ n ^ s` can afford a little less than `a ^ (s D)` bits of advice. -/
theorem attack_size_le (three_le : 3 ≤ a) (h_pos : 0 < h) {x : ℕ} {s : ℝ} (s_nonneg : 0 ≤ s)
    (le : x + 2 ≤ s * diffusion a h) : 11 * (2 ^ a ^ x) ^ 3 ≤ subexp s (blockLength F a h) := by
  have one_le : 1 ≤ a ^ x := Nat.pow_pos (by omega)
  have nine : a ^ x * 9 ≤ a ^ (x + 2) := pow_add a x 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left three_le 2)
  calc 11 * (2 ^ a ^ x) ^ 3 ≤ 2 ^ 4 * (2 ^ a ^ x) ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 2 ^ a ^ (x + 2) := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := Nat.le_floor <| by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (pow_le_blockLength_rpow three_le h_pos s_nonneg (by push_cast; exact le))

variable (F) in
/-- `D` and `log n` are the same up to constant factors. -/
theorem eventually_diffusion (three_le : 3 ≤ a) : ∀ᶠ h in atTop,
    diffusion a h ≤ Real.logb 2 (blockLength F a h) ∧ Real.logb 2 (blockLength F a h) ≤ (a + 1) * diffusion a h := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_diffusion three_le).eventually_ge_atTop (width F)] with h h_pos large
  have two_le : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
  have log_n : Real.logb 2 (blockLength F a h) = Real.logb 2 a * diffusion a h + Real.logb 2 (width F) := by
    rw [blockLength, Nat.cast_mul, diffusion, Real.mul_logb (by linarith) (by linarith) (by linarith),
      Real.logb_mul (Nat.cast_ne_zero.2 (Nat.mul_pos h_pos (by omega)).ne') (Nat.cast_ne_zero.2 width_pos.ne')]
  have D_nonneg : 0 ≤ diffusion a h := (Nat.cast_nonneg _).trans large
  have low := mul_le_mul_of_nonneg_right (Real.one_le_logb one_lt_two two_le) D_nonneg
  have high := mul_le_mul_of_nonneg_right (Real.logb_two_le_self (Nat.cast_nonneg a)) D_nonneg
  constructor <;> linarith [Real.logb_two_natCast_nonneg (width F), Real.logb_two_le_self (Nat.cast_nonneg (width F))]

/-! ## The cipher has polynomial size -/

theorem Network.hasCirc_round (N : Network F a h) : HasCirc N.round (h * a * tableSize F (Fin a)) :=
  hasCirc_tables (fun u z => ∑ j, N.M u.2 j * N.S (z j)) fun u j => N.W (u.1, j)

theorem Network.hasCirc_cipher (N : Network F a h) {f : ℕ → State F a h → State F a h} {Z : ℕ}
    (schedule : ∀ ℓ, HasCirc (f ℓ) Z) (c : RoundKeys F a h) (r : ℕ) :
    HasCirc (fun p : State F a h × State F a h => N.cipher r f c p.1 p.2)
      ((r + 1) * (h * a * tableSize F (Fin a) + Z + 2 * blockLength F a h)) := by
  have key (ℓ) := ((schedule ℓ).comp_proj (IsProj.id (α := State F a h × State F a h)).fst).add
    ((IsProj.const (c ℓ)).hasCirc (s := 0))
  induction r with
  | zero => exact ((IsProj.id.snd.hasCirc (s := 0)).add (key 0)).mono (by rw [len_state]; omega)
  | succ r ih => exact ((N.hasCirc_round.comp ih).add (key (r + 1))).mono (by rw [len_state, add_mul (r + 1)]; omega)

variable (F) in
theorem eventually_evaluable (three_le : 3 ≤ a) (C : ℕ) : ∀ᶠ h in atTop, ∀ (N : Network F a h) (r : ℕ) f,
    r ≤ C * Real.logb 2 (blockLength F a h) → f 0 = id → (∀ ℓ, HasCirc (f ℓ) (blockLength F a h ^ C)) →
    N.Evaluable r f (blockLength F a h ^ (C + 5)) := by
  have large : ∀ᶠ n : ℕ in atTop, C * Real.logb 2 n + 1 ≤ n := by growth
  have grows := tendsto_blockLength F three_le
  filter_upwards [grows.eventually large, grows.eventually_ge_atTop (tableSize F (Fin a) + 2)]
    with h large constants N r f rounds first schedule
  have small {x} (le : x ≤ blockLength F a h) : AtMostPow (blockLength F a h) 1 x := .of_le_base (by omega) le
  have rounds : r + 1 ≤ blockLength F a h := by exact_mod_cast (by linarith : (r + 1 : ℝ) ≤ blockLength F a h)
  have round := (small (Nat.le_mul_of_pos_right (h * a) width_pos)).mul (small (le_of_add_le_left constants))
  exact ⟨first, fun c => (N.hasCirc_cipher schedule c r).mono <|
    ((small rounds).mul ((round.add ⟨round.1, le_rfl⟩).add ((small round.1).mul (small le_rfl)))).le (by omega),
    by omega, Nat.pow_le_pow_right (by omega) (by omega)⟩

/-! ## The gadgets are large -/

theorem Windows.Fit.ordered {P : Windows} {D : ℝ} {r : ℕ} (fit : P.Fit D) (pos : 0 < P.H₂) (le : P.ℓ₂ + P.H₂ ≤ r) :
    P.Ordered r := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := fit
  have : (0 : ℝ) < P.H₁ := Nat.cast_pos.2 (by omega)
  have := Real.sqrt_nonneg D
  exact ⟨by unfold L; omega, by unfold L; omega, Nat.cast_le.1 (by linarith : (P.J : ℝ) ≤ P.ℓ₁),
    by exact_mod_cast (by linarith : (P.ℓ₁ + P.H₁ : ℝ) < P.ℓ₂), le⟩

variable (F) in
/-- Since `H₂ ≥ √D`, the number `a ^ H₂` exceeds every constant and every multiple of `log n`. -/
theorem eventually_large_gadgets (three_le : 3 ≤ a) (c : ℕ) : ∀ᶠ h in atTop, ∀ P : Windows,
    P.Fit (diffusion a h) → P.Large F a h ∧ blockLength F a h ^ c ≤ 2 ^ a ^ P.H₂ := by
  have exponential : ∀ᶠ H : ℕ in atTop, c * (a + 1) * H ^ 2 ≤ 2 ^ H := by growth
  obtain ⟨H₀, tall⟩ := eventually_atTop.1
    (exponential.and (eventually_ge_atTop (width F + Fintype.card (Query F a) + tableSize F (Query F a) + 20)))
  filter_upwards [eventually_gt_atTop 0, eventually_diffusion F three_le,
    (tendsto_diffusion three_le).eventually_ge_atTop (H₀ ^ 2)] with h h_pos ⟨_, log_le⟩ D_large P fit
  have D_nonneg : 0 ≤ diffusion a h := (sq_nonneg _).trans D_large
  have D_le : diffusion a h ≤ P.H₂ ^ 2 := (Real.sqrt_le_iff.1 (fit.upper.1.trans fit.upper.2)).2
  obtain ⟨exponential, constants⟩ :=
    tall P.H₂ ((Nat.pow_le_pow_iff_left two_ne_zero).1 (by exact_mod_cast D_large.trans D_le))
  have base : 2 ^ P.H₂ ≤ a ^ P.H₂ := Nat.pow_le_pow_left (by omega) _
  have := Nat.lt_two_pow_self (n := P.H₂)
  refine ⟨⟨three_le, by omega, fit.heights.1, by omega, ?_⟩, ?_⟩
  · have := pow_le_blockLength_rpow (F := F) (x := 2 * P.H₁) three_le h_pos zero_le_one
      (by push_cast; linarith [fit.heights.2])
    exact_mod_cast this.trans_eq (Real.rpow_one _)
  · have exponential : (c * (a + 1) * P.H₂ ^ 2 : ℝ) ≤ (a ^ P.H₂ : ℕ) := by exact_mod_cast exponential.trans base
    have log_le : Real.logb 2 ((blockLength F a h : ℝ) ^ c) ≤ (a ^ P.H₂ : ℕ) := by
      grw [Real.logb_pow, log_le, D_le, ← mul_assoc, exponential]
    exact_mod_cast (Real.le_rpow_of_logb_le one_lt_two log_le).trans_eq (Real.rpow_natCast _ _)

end RandomWiring
