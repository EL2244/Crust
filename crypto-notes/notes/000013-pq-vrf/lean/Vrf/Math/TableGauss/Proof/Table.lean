import Vrf.Math.TableGauss.Statement
import Common.Tools.GaussTail
import Common.Tools.StatDistBind
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # One draw from the table -/
noncomputable section
namespace Vrf.TableGauss
open Common Common.Gauss Real Finset
open scoped ENNReal

/-- The chance of at least `i`. -/
def above (p : PMF ℕ) (i : ℕ) : ℝ := (p.toOuterMeasure {k | i ≤ k}).toReal

theorem above_zero (p : PMF ℕ) : above p 0 = 1 := by
  have : p.toOuterMeasure {k | 0 ≤ k} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => Nat.zero_le _
  rw [above, this, ENNReal.toReal_one]

theorem above_succ (p : PMF ℕ) (i : ℕ) : (p i).toReal = above p i - above p (i + 1) := by
  have : p.toOuterMeasure {k | i ≤ k} = p i + p.toOuterMeasure {k | i + 1 ≤ k} := by
    rw [← mean_ind, ← mean_ind, ← mean_ind_eq, ← mean_add]
    refine mean_congr _ fun k _ => ?_
    rcases lt_trichotomy k i with h | h | h
    · rw [ind_neg (by omega), ind_neg (by omega), ind_neg (by omega), add_zero]
    · rw [ind_pos (by omega), ind_pos (by omega), ind_neg (by omega), add_zero]
    · rw [ind_pos (by omega), ind_neg (by omega), ind_pos (by omega), zero_add]
  rw [above, above, this, ENNReal.toReal_add (p.apply_ne_top i) (event_ne_top _ _)]; ring

/-- If the tails of `p` fall short of those of `q` by at most `η`, and `p` stays at or below `n`, then the distance is at most
`(n + 2)η/2`: only the rises of the shortfall count. -/
theorem statDist_tails (p q : PMF ℕ) {η : ℝ} {n : ℕ} (h : ∀ i, 0 ≤ above q i - above p i ∧ above q i - above p i ≤ η)
    (hn : above p (n + 1) = 0) : statDist p q ≤ (n + 2) * η / 2 := by
  set e := fun i => above q i - above p i with he
  have z : ∀ k, n < k → p k = 0 := fun k hk => by
    have h0 : p.toOuterMeasure {k | n + 1 ≤ k} = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hn).resolve_right (event_ne_top _ _)
    by_contra c
    exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 h0) c hk
  have s : excess p q = ∑ i ∈ range (n + 1), (p i - q i) :=
    tsum_eq_sum fun k hk => by rw [z k (by simpa using hk), zero_tsub]
  have t : ∀ i, (p i - q i).toReal ≤ (η + (e (i + 1) - e i)) / 2 := fun i => by
    have d : (p i).toReal - (q i).toReal = e (i + 1) - e i := by rw [above_succ, above_succ]; simp only [he]; ring
    have a := h i
    have b := h (i + 1)
    rcases le_total (p i) (q i) with l | l
    · rw [tsub_eq_zero_of_le l, ENNReal.toReal_zero]; simp only [he]; linarith [a.2, b.1]
    · rw [ENNReal.toReal_sub_of_le l (p.apply_ne_top i), d]; simp only [he]; linarith [a.1, b.2]
  rw [statDist_eq_excess, s, ENNReal.toReal_sum fun i _ => ne_top_of_le_ne_top (p.apply_ne_top i) tsub_le_self]
  refine (sum_le_sum fun i _ => t i).trans ?_
  rw [← sum_div, sum_add_distrib, sum_range_sub e, sum_const, card_range, nsmul_eq_mul]
  have : e 0 = 0 := by simp only [he, above_zero, sub_self]
  have := (h (n + 1)).2
  push_cast
  simp only [he] at *
  linarith

/-- A fair sign. -/
def signed (k : ℕ) : PMF ℤ := (unif (Fin 2)).map fun b => (-1) ^ b.val * (k : ℤ)

theorem mean_signed (k : ℕ) (g : ℤ → ℝ≥0∞) : mean (signed k) g = (g k + g (-k)) / 2 := by
  rw [signed, mean_map, mean_unif]; simp [Fin.sum_univ_two]

theorem gauss_signed {s : ℝ} (hs : s ≠ 0) : gauss s = ((gauss s).map Int.natAbs).bind signed := ext_mean fun g => by
  have n : mean (gauss s) (fun y => g (-y)) = mean (gauss s) g := by
    rw [← mean_map (gauss s) (fun y => -y) g, gauss_map_neg hs, neg_zero]
  rw [mean_bind, mean_map]
  have : ∀ y : ℤ, mean (signed y.natAbs) g = 2⁻¹ * (g y + g (-y)) := fun y => by
    rw [mean_signed, div_eq_mul_inv, mul_comm]
    rcases Int.natAbs_eq y with h | h
    · rw [← h]
    · rw [← h, ← neg_eq_iff_eq_neg.2 h, add_comm]
  simp only [this]
  rw [mean_mul, mean_add, n, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- The number of entries that pass `v`. -/
def count (θ : ℕ → ℕ) (v : ℕ) : ℕ := {i | 1 ≤ i ∧ v < θ i}.ncard

theorem le_count {θ : ℕ → ℕ} (anti : Antitone θ) {n : ℕ} (hn : θ n = 0) (v : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    i ≤ count θ v ↔ v < θ i := by
  have fin : {i | 1 ≤ i ∧ v < θ i}.Finite := (Set.finite_lt_nat n).subset fun j hj => by
    by_contra c
    have := anti (not_lt.1 c)
    have := hj.2
    omega
  constructor
  · intro h
    by_contra c
    have : count θ v ≤ (Set.Ico 1 i).ncard := Set.ncard_le_ncard (fun j hj => ⟨hj.1, by
      by_contra d
      have := anti (not_lt.1 d)
      have := hj.2
      omega⟩) (Set.finite_Ico _ _)
    rw [Set.ncard_Ico_nat] at this
    omega
  · intro h
    have : (Set.Icc 1 i).ncard ≤ count θ v := Set.ncard_le_ncard (fun j hj => ⟨hj.1, h.trans_le (anti hj.2)⟩) fin
    rw [Set.ncard_Icc_nat] at this
    omega

theorem table_signed (b : ℕ) (ν : ℝ) :
    table (b + 1) ν = ((unif (Fin (2 ^ b))).map fun v : Fin (2 ^ b) => count (entry (b + 1) ν) v.val).bind signed := ext_mean fun g => by
  let e : Fin (2 ^ b) × Fin 2 ≃ Fin (2 ^ (b + 1)) := finProdFinEquiv.trans (finCongr (pow_succ 2 b).symm)
  rw [table, mean_map, ← mean_unif_congr e, mean_unif_prod, mean_bind, mean_map]
  refine mean_congr _ fun v _ => ?_
  rw [signed, mean_map]
  refine mean_congr _ fun a _ => ?_
  have v1 : (e (v, a)).val = a.val + 2 * v.val := rfl
  have := a.isLt
  rw [read, v1, show (a.val + 2 * v.val) / 2 = v.val by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one, count]

theorem entry_anti (B : ℕ) (ν : ℝ) : Antitone (entry B ν) := fun i j h => Nat.floor_mono <| by
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (event_ne_top _ _) (MeasureTheory.measure_mono fun y hy => ?_))
    (by positivity)
  exact le_trans (Int.ofNat_le.2 h) (show (j : ℤ) ≤ |y| from hy)

theorem entry_eq (B : ℕ) (ν : ℝ) (i : ℕ) : entry B ν i = ⌊2 ^ (B - 1) * above ((gauss √ν).map Int.natAbs) i⌋₊ := by
  rw [entry, above, PMF.toOuterMeasure_map_apply]
  congr 4
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Int.abs_eq_natAbs, Nat.cast_le]

theorem above_unif {θ : ℕ → ℕ} {M n : ℕ} [NeZero M] (anti : Antitone θ) (hn : θ n = 0) {i : ℕ} (hi : 1 ≤ i) (hM : θ i ≤ M) :
    above ((unif (Fin M)).map fun v : Fin M => count θ v.val) i = θ i / M := by
  rw [above, ← mean_ind, mean_map, mean_unif]
  simp only [le_count anti hn _ hi]
  have : ∑ a : Fin M, ind (a.val < θ i) = θ i := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ind (a < θ i)), ← sum_subset (range_mono hM) fun a _ h => ind_neg (by simpa using h),
      sum_congr rfl fun a h => ind_pos (mem_range.1 h)]
    simp
  rw [this]; simp

theorem precision : Precision := fun B n ν hB hν hn => by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have hs : √ν ≠ 0 := by positivity
  set q := (gauss √ν).map Int.natAbs with hq
  have q0 : ∀ i, 0 ≤ above q i := fun i => ENNReal.toReal_nonneg
  have q1 : ∀ i, above q i ≤ 1 := fun i => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using event_le_one _ _)
  have en : ∀ i, entry (b + 1) ν i = ⌊2 ^ b * above q i⌋₊ := fun i => entry_eq _ _ _
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have ab : ∀ i, 1 ≤ i → above ((unif (Fin (2 ^ b))).map fun v : Fin (2 ^ b) => count (entry (b + 1) ν) v.val) i = entry (b + 1) ν i / 2 ^ b :=
    fun i hi => by
      rw [above_unif (entry_anti _ _) hn hi]; · push_cast; rfl
      rw [en]
      exact Nat.floor_le_of_le (by push_cast; nlinarith [q1 i])
  rw [table_signed]
  conv_lhs => rw [gauss_signed hs]
  refine (statDist_bind_left _ _ _).trans ((statDist_tails _ q (η := 1 / 2 ^ b) (n := n) (fun i => ?_) ?_).trans_eq ?_)
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [above_zero, above_zero, sub_self]; exact ⟨le_rfl, by positivity⟩
    · rw [ab i hi, en]
      have l := Nat.floor_le (mul_nonneg hM.le (q0 i))
      have u := Nat.lt_floor_add_one (2 ^ b * above q i)
      constructor
      · rw [sub_nonneg, div_le_iff₀ hM]; linarith
      · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM]; linarith
  · rw [ab _ (by omega), hn]; simp
  · rw [pow_succ]; field_simp

theorem entry_zero {ν : ℝ} (hν : 0 < ν) (B i : ℕ) (hB : 1 ≤ B) (h : 2 * log 2 * B * ν < i ^ 2) : entry B ν i = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have t := tail_abs (s := √ν) (T := i) (by positivity) (by positivity)
  rw [mean_ind, sq_sqrt hν.le] at t
  have e : {y : ℤ | (i : ℤ) ≤ |y|} = {y : ℤ | (i : ℝ) ≤ |(y : ℝ)|} := by
    ext y; simp only [Set.mem_ofPred_eq]; exact_mod_cast Iff.rfl
  rw [entry, Nat.floor_eq_zero, e, Nat.add_sub_cancel]
  have t' := ENNReal.toReal_le_of_le_ofReal (by positivity) t
  have x : exp (-(i : ℝ) ^ 2 / (2 * ν)) < exp (-(((b + 1 : ℕ) : ℝ) * log 2)) := by
    rw [exp_lt_exp, div_lt_iff₀ (by positivity)]; linarith
  rw [exp_neg, exp_nat_mul, exp_log two_pos] at x
  calc _ ≤ 2 ^ b * (2 * exp (-(i : ℝ) ^ 2 / (2 * ν))) := by gcongr
    _ < 2 ^ b * (2 * (2 ^ (b + 1))⁻¹) := by gcongr
    _ = 1 := by rw [pow_succ]; field_simp

theorem entry_zero_of {ν c : ℝ} (hν : 0 < ν) (B i : ℕ) (hB : 1 ≤ B) (c0 : 0 ≤ c) (hc : 2 * 0.6931471808 * B < c ^ 2)
    (h : c * √ν ≤ i) : entry B ν i = 0 := entry_zero hν B i hB <| by
  have l := log_two_lt_d9
  have b : (0 : ℝ) ≤ B := by positivity
  calc 2 * log 2 * B * ν ≤ 2 * 0.6931471808 * B * ν := by gcongr
    _ < c ^ 2 * ν := by gcongr
    _ = (c * √ν) ^ 2 := by rw [mul_pow, sq_sqrt hν.le]
    _ ≤ _ := by gcongr

theorem length : Length := fun _ hν => ⟨fun _ => entry_anti _ _, entry_zero hν,
  fun i => entry_zero_of hν 128 i (by norm_num) (by norm_num) (by norm_num),
  fun i => entry_zero_of hν 160 i (by norm_num) (by norm_num) (by norm_num)⟩

theorem draw_of {ν c : ℝ} (hν : 0 < ν) (B : ℕ) (hB : 1 ≤ B) (c0 : 0 ≤ c) (h : ∀ i : ℕ, c * √ν ≤ i → entry B ν i = 0) :
    statDist (table B ν) (gauss √ν) ≤ (c * √ν + 2) / 2 ^ B := by
  refine (precision B ⌊c * √ν⌋₊ ν hB hν (h _ (by push_cast; exact (Nat.lt_floor_add_one _).le))).trans ?_
  gcongr
  exact Nat.floor_le (by positivity)

theorem draw : Draw := fun ν hν => ⟨draw_of hν 128 (by norm_num) (by norm_num) (length ν hν).2.2.1,
  draw_of hν 160 (by norm_num) (by norm_num) (length ν hν).2.2.2⟩
end Vrf.TableGauss
