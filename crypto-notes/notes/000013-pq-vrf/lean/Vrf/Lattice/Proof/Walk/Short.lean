import Vrf.Lattice.Statement.Laws
import Vrf.Math.Streams.Rare
import Vrf.Math.Streams.Weight
/-! # Keys are short, by a Chernoff bound on the norm -/
noncomputable section
namespace Vrf.Lattice.Walk
open Classical Common Vrf.Core Vrf.Streams Streams Finset
open scoped ENNReal NNReal
variable {P : Params} {n r : ℕ}

/-! ## The support of the secrets -/
theorem mem_each {α : Type} {p : PMF α} {v : Fin n → α} (h : v ∈ (each n fun _ => p).support) (i) : v i ∈ p.support := by
  rw [PMF.mem_support_iff, each_apply] at h
  exact prod_ne_zero_iff.1 h i (mem_univ i)
theorem mem_tern {a : ℤ} (h : a ∈ tern.support) : a = -1 ∨ a = 0 ∨ a = 1 := by
  by_contra c
  rw [PMF.mem_support_iff, tern_apply, ind_neg c, mul_zero] at h
  exact h rfl
theorem ternary_vec {v : Vec n} (h : v ∈ (vecLaw tern n).support) : Lattice.Ternary v := fun i k => by
  rcases mem_tern (mem_each (mem_each h i) k) with e | e | e <;> exact (congrArg abs e).trans_le (by simp)
theorem ternary_blocks {v : Blocks r n} (h : v ∈ (blocksLaw tern r n).support) (a) : Lattice.Ternary (v a) :=
  ternary_vec (mem_each h a)
theorem fits_weighted {w : ℕ} (hw : w ≤ n) {v : Fin n → ℤ} (h : v ∈ (weighted n w).support) : Fits w v := by
  by_contra c
  have := chain_apply n w hw v
  rw [ind_neg c, mul_eq_zero, chain_eq_weighted hw] at this
  exact this.elim h (Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.choose_pos hw) (by positivity)).ne')
theorem sum_blocks (g : ℕ → ℤ) : ∀ n : ℕ, ∑ i : Fin n, ∑ k : Fin 256, g (0 + 256 * i + k) = ∑ j ∈ range (256 * n), g j
  | 0 => by simp
  | n + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add, mul_one, sum_range_add, ← sum_blocks g n, ← Fin.sum_univ_eq_sum_range fun k => g (256 * n + k)]
    simp only [Fin.val_castSucc, Fin.val_last, zero_add]

theorem mem_idealSecrets {S : Secrets P} (h : S ∈ (idealSecrets P).support) :
    S.Small ∧ (P.weight ≤ 256 * P.n0 → S.s0.inner S.s0 = P.weight) := by
  simp only [idealSecrets, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨v, h0, _, h1, _, h2, _, h3, _, h4, _, h5, _, hk, _, g1, _, g2, _, g3, _, g4, _, g5, _, g6, _, g7, rfl⟩ := h
  refine ⟨⟨fun i k => ?_, ternary_vec h1, ternary_vec h2, ternary_vec h3, ternary_vec h4, ternary_vec h5, ternary_vec hk,
    ternary_blocks g1, ternary_blocks g2, ternary_blocks g3, ternary_blocks g4, ternary_blocks g5, ternary_blocks g6,
    ternary_blocks g7⟩, fun hw => ?_⟩
  · simp only [Vec.of, Digest.Poly.of_apply]
    split_ifs with c
    · rcases mem_tern (mem_each (support_given_subset h0) ⟨_, c⟩) with e | e | e <;> rw [e] <;> simp
    · simp
  · obtain ⟨f, t⟩ := fits_weighted hw h0
    refine (sum_blocks (fun i => (if h : i < 256 * P.n0 then v ⟨i, h⟩ else 0) * if h : i < 256 * P.n0 then v ⟨i, h⟩ else 0) _).trans ?_
    rw [← Fin.sum_univ_eq_sum_range fun i =>
      (if h : i < 256 * P.n0 then v ⟨i, h⟩ else 0) * if h : i < 256 * P.n0 then v ⟨i, h⟩ else 0, ← f, card_filter]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rcases t i with e | e | e <;> simp [e]
theorem small_of_mem {S : Secrets P} (h : S ∈ (idealSecrets P).support) : S.Small := (mem_idealSecrets h).1
theorem weight_of_mem (hw : P.weight ≤ 256 * P.n0) {S : Secrets P} (h : S ∈ (idealSecrets P).support) :
    S.s0.inner S.s0 = P.weight := (mem_idealSecrets h).2 hw

/-! ## The Chernoff bound -/
/-- The squared length, as a natural number. -/
def len (v : Vec n) : ℕ := ∑ i, ∑ k, (v i k).natAbs ^ 2
theorem len_eq (v : Vec n) : (len v : ℤ) = v.inner v := by
  simp only [len, Vec.inner, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]; simp only [sq]
theorem mean_tern (x : ℝ≥0∞) : mean tern (fun a => x ^ a.natAbs ^ 2) = (1 + 2 * x) / 3 := by
  change mean (PMF.map (fun v : Fin 3 => (-1 : ℤ) + v.val) (unif (Fin 3))) _ = _
  rw [mean_map, mean_unif, Fin.sum_univ_three]
  simp
  congr 1; ring
theorem mean_vec (x : ℝ≥0∞) : mean (vecLaw tern n) (fun v => x ^ len v) = ((1 + 2 * x) / 3) ^ (256 * n) := by
  simp only [len, ← prod_pow_eq_pow_sum]
  refine (mean_each_prod (each 256 fun _ => tern) fun a : Fin 256 → ℤ => ∏ k, x ^ (a k).natAbs ^ 2).trans ?_
  rw [mean_each_prod tern fun a => x ^ a.natAbs ^ 2, mean_tern, pow_mul]
theorem mean_blocks (x : ℝ≥0∞) :
    mean (blocksLaw tern r n) (fun v => x ^ ∑ d, len (v d)) = ((1 + 2 * x) / 3) ^ (256 * n * r) := by
  simp only [← prod_pow_eq_pow_sum]
  rw [pow_mul, ← mean_vec]
  exact mean_each_prod (vecLaw tern n) fun v => x ^ len v
/-- The part of the norm that varies. -/
def varying (S : Secrets P) : ℕ := P.L2.Λ * (∑ d, len (S.e1 d) + len S.s1) + P.L1.Λ * (∑ d, len (S.e2 d) + len S.s2)
theorem mean_varying (x : ℝ≥0∞) : mean (idealSecrets P) (fun S => x ^ varying S) =
    ((1 + 2 * x ^ P.L2.Λ) / 3) ^ (256 * P.n1 * (P.L1.ℓ + 1)) * ((1 + 2 * x ^ P.L1.Λ) / 3) ^ (256 * P.n2 * (P.L2.ℓ + 1)) := by
  simp only [idealSecrets, mean_bind', mean_pure', varying, pow_add, pow_mul x, mean_const, mean_mul, mean_mul_const,
    mean_vec, mean_blocks, mul_add, mul_one]

/-- For every u ≥ 1: a key that is not short has a varying part of at least m. -/
theorem chernoff (hw : P.weight ≤ 256 * P.n0) {a : ℝ} (ha : 0 ≤ a) (m : ℕ)
    (hm : a * ((P.κ + P.weight) * P.L1.Λ * P.L2.Λ + m : ℕ) ≤ P.S) (u : ℝ≥0) (hu : 1 ≤ u) :
    mass (idealSecrets P) {S | ¬ S.Short a} ≤ ((1 + 2 * u ^ P.L2.Λ) / 3) ^ (256 * P.n1 * (P.L1.ℓ + 1)) *
      ((1 + 2 * u ^ P.L1.Λ) / 3) ^ (256 * P.n2 * (P.L2.ℓ + 1)) / (u : ℝ) ^ m := by
  have u1 : (1 : ℝ≥0∞) ≤ u := by exact_mod_cast hu
  have u0 : (0 : ℝ) < u := by exact_mod_cast one_pos.trans_le hu
  have k : (u : ℝ≥0∞) ^ m * (idealSecrets P).toOuterMeasure {S | ¬ S.Short a} ≤
      mean (idealSecrets P) fun S => (u : ℝ≥0∞) ^ varying S := by
    rw [← mean_ind]
    refine le_trans (mul_le_mul_right (mean_ind_mono _ fun S hS c => ?_) _)
      (markov (idealSecrets P) (fun S => (u : ℝ≥0∞) ^ varying S) _)
    refine pow_le_pow_right₀ u1 (le_of_not_gt fun l => c (le_trans (mul_le_mul_of_nonneg_left ?_ ha) hm))
    have : S.norm = ((P.κ + P.weight) * P.L1.Λ * P.L2.Λ + varying S : ℕ) := by
      rw [Secrets.norm, weight_of_mem hw hS]
      simp only [varying, ← len_eq]
      push_cast; ring
    rw [this]
    exact_mod_cast Nat.add_le_add_left l.le _
  rw [mean_varying] at k
  have := ENNReal.toReal_mono (by finiteness) k
  rw [le_div_iff₀' (by positivity), mass]
  simpa [ENNReal.toReal_add, ENNReal.mul_ne_top] using this

theorem ratio_le {b A B N N' m c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : (b ^ A + 2 * (b + 1) ^ A) ^ N * (b ^ B + 2 * (b + 1) ^ B) ^ N' * b ^ m * d ≤
      c * (b + 1) ^ m * (3 * b ^ A) ^ N * (3 * b ^ B) ^ N') :
    ((1 + 2 * ((b + 1) / b : ℝ) ^ A) / 3) ^ N * ((1 + 2 * ((b + 1) / b : ℝ) ^ B) / 3) ^ N' / ((b + 1) / b : ℝ) ^ m ≤ c / d := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ∀ A : ℕ, (1 + 2 * ((b + 1) / b : ℝ) ^ A) / 3 = (b ^ A + 2 * (b + 1) ^ A) / (3 * b ^ A) := fun A => by
    rw [div_pow]; field_simp
  have h' : ((b : ℝ) ^ A + 2 * (b + 1) ^ A) ^ N * (b ^ B + 2 * (b + 1) ^ B) ^ N' * b ^ m * d ≤
      c * (b + 1) ^ m * (3 * b ^ A) ^ N * (3 * b ^ B) ^ N' := by exact_mod_cast h
  rw [e, e, div_pow, div_pow, div_pow, div_mul_div_comm, div_div_div_eq, div_le_div_iff₀ (by positivity) d0]
  refine h'.trans_eq (by ring)

/-- The bound at u = 1 + 1/b, as an inequality of natural numbers. -/
theorem shortKeys_of (P : Params) (b m c d : ℕ) {e : ℝ} (hw : P.weight ≤ 256 * P.n0) (hb : 0 < b) (hd : 0 < d)
    (hm : P.a * ((P.κ + P.weight) * P.L1.Λ * P.L2.Λ + m : ℕ) ≤ P.S)
    (h : (b ^ P.L2.Λ + 2 * (b + 1) ^ P.L2.Λ) ^ (256 * P.n1 * (P.L1.ℓ + 1)) *
      (b ^ P.L1.Λ + 2 * (b + 1) ^ P.L1.Λ) ^ (256 * P.n2 * (P.L2.ℓ + 1)) * b ^ m * d ≤
      c * (b + 1) ^ m * (3 * b ^ P.L2.Λ) ^ (256 * P.n1 * (P.L1.ℓ + 1)) * (3 * b ^ P.L1.Λ) ^ (256 * P.n2 * (P.L2.ℓ + 1)))
    (he : (c / d : ℝ) ≤ 2⁻¹ ^ e) : ShortKeys P e := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  refine (chernoff hw ?_ m hm ⟨(b + 1) / b, by positivity⟩ ?_).trans ((ratio_le hb hd h).trans he)
  · unfold Params.a; split_ifs <;> norm_num
  · exact (one_le_div b0).2 (by linarith)
theorem ShortKeys.mono {e e' : ℝ} (h : ShortKeys P e) (l : e' ≤ e) : ShortKeys P e' :=
  h.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) l)
theorem le_half {x : ℝ} {k : ℕ} {e : ℝ} (he : e = k / 2) (h : x ^ 2 ≤ 2⁻¹ ^ k) : x ≤ 2⁻¹ ^ e := by
  refine (abs_le_of_sq_le_sq' (h.trans_eq ?_) (by positivity)).2
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), he]
  congr 1; push_cast; ring

set_option exponentiation.threshold 300
theorem shortKeys_cat1 : ShortKeys cat1 134.5 :=
  shortKeys_of cat1 297 739201 1414 (1000 * 2 ^ 135) (by decide) (by decide) (by positivity)
    (by norm_num [cat1, Params.a, Params.S, Masked.Λ]) (by decide +kernel) (le_half (k := 269) (by norm_num) (by norm_num))
theorem shortKeys_tight : ShortKeys tight 134.5 :=
  shortKeys_of tight 297 739201 1414 (1000 * 2 ^ 135) (by decide) (by decide) (by positivity)
    (by norm_num [tight, cat1, Params.a, Params.S, Masked.Λ]) (by decide +kernel) (le_half (k := 269) (by norm_num) (by norm_num))
theorem shortKeys_cat3 : ShortKeys cat3 128.1 :=
  shortKeys_of cat3 701 1742227 93 (100 * 2 ^ 128) (by decide) (by decide) (by positivity)
    (by norm_num [cat3, Params.a, Params.S, Masked.Λ]) (by decide +kernel) <| le_of_pow_le_pow_left₀ (n := 10) (by decide) (by positivity) <| by
    rw [← Real.rpow_natCast (2⁻¹ ^ _), ← Real.rpow_mul (by norm_num), show (128.1 * (10 : ℕ) : ℝ) = (1281 : ℕ) by norm_num,
      Real.rpow_natCast]
    have := (Rat.cast_le (K := ℝ)).2 (show ((93 : ℕ) / (100 * 2 ^ 128 : ℕ) : ℚ) ^ 10 ≤ 2⁻¹ ^ 1281 by decide +kernel)
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_inv, Rat.cast_ofNat] using this
theorem shortKeys_cat5 : ShortKeys cat5 131 :=
  shortKeys_of cat5 1596 4973732 1 (2 ^ 131) (by decide) (by decide) (by positivity)
    (by norm_num [cat5, Params.a, Params.S, Masked.Λ]) (by decide +kernel) (le_half (k := 262) (by norm_num) (by norm_num))
end Vrf.Lattice.Walk
