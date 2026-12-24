import LayoutProtocol.UniformProbability
/-! A kernel checker for the inequalities of a row. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
noncomputable section
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f m.succ) n
lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl
def lin (a l : ℕ) : ℕ := Nat.rec 1 (fun i acc => Nat.mul (Nat.add a i) acc) l
lemma lin_eq (a l : ℕ) : lin a l = a.ascFactorial l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Nat.ascFactorial_succ, ← ih]; rfl
def asc (f : ℕ) : ℕ → ℕ → ℕ := Nat.rec lin (fun _ ih a l => Bool.rec (force (Nat.div l 2) fun h =>
  force (Nat.add a h) fun b => force (Nat.sub l h) fun m => Nat.mul (ih a h) (ih b m)) (lin a l)
  (Nat.ble l 24)) f
lemma asc_eq (f : ℕ) : ∀ a l, asc f a l = a.ascFactorial l := by
  induction f with
  | zero => exact lin_eq
  | succ f ih =>
    intro a l
    show Bool.rec (motive := fun _ => ℕ) (force (l / 2) fun h => force (a + h) fun b => force (l - h) fun m =>
      asc f a h * asc f b m) (lin a l) (Nat.ble l 24) = _
    simp only [force_eq, ih, lin_eq, Nat.ascFactorial_mul_ascFactorial,
      Nat.add_sub_cancel' (Nat.div_le_self _ _)]
    cases l.ble 24 <;> rfl
def ch (n k : ℕ) : ℕ := if k ≤ n then force (min k (n - k)) fun j => force (n - j + 1) fun a =>
  asc 20 a j / asc 20 1 j else 0
lemma ch_eq (n k : ℕ) : ch n k = n.choose k := by
  unfold ch
  split_ifs with h
  · rw [force_eq, force_eq, asc_eq, asc_eq, Nat.one_ascFactorial,
      ← Nat.choose_eq_asc_factorial_div_factorial, Nat.sub_add_cancel (by omega)]
    rcases min_choice k (n - k) with e | e <;> rw [e]
    exact Nat.choose_symm h
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 h)]

def belowP (p n N D b : ℕ) : Bool := force (N * 2 ^ p / D + 1) fun u => Nat.ble (u ^ n * 2 ^ b) (2 ^ (p * n))

lemma belowP_sound {p n N D b : ℕ} (hn : n ≠ 0) (h : belowP p n N D b) :
    (N / D : ℝ) ≤ 2 ^ (-(b / n : ℝ)) := by
  rw [belowP, force_eq, Nat.ble_eq] at h
  generalize hu : N * 2 ^ p / D + 1 = u at h
  have h1 : (N / D : ℝ) ≤ u / 2 ^ p := by
    rcases Nat.eq_zero_or_pos D with rfl | hD
    · simp only [Nat.cast_zero, div_zero]; positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := Nat.lt_mul_div_succ (N * 2 ^ p) hD
    rw [hu, mul_comm D] at this
    exact_mod_cast this.le
  refine h1.trans (le_of_pow_le_pow_left₀ hn (by positivity) ?_)
  have e : ((2 : ℝ) ^ (-(b / n : ℝ))) ^ n = 1 / 2 ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div, ← Real.rpow_natCast,
      ← Real.rpow_neg (by norm_num)]
    congr 1
    field_simp
  rw [e, div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

def below (N D b : ℕ) : Bool := belowP 320 1000 N D b
lemma below_sound {N D b : ℕ} (h : below N D b) : (N / D : ℝ) ≤ bits b :=
  (belowP_sound (p := 320) (n := 1000) (by norm_num) h).trans_eq (by rw [bits, Nat.cast_ofNat])

lemma bb_step {ℓ d A ν : ℕ} (h1 : 3 * (d + ν + 1) ≤ ℓ) (h2 : d + ν + 1 ≤ A) :
    2 * bb ℓ d A ν ≤ bb ℓ d A (ν + 1) := by
  unfold bb
  rw [← mul_div_assoc]
  have p : (0 : ℝ) < (A - (ν + 1)).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  gcongr
  · have := Nat.choose_succ_right_eq ℓ (d + ν)
    have a : 2 * ℓ.choose (d + ν) ≤ ℓ.choose (d + (ν + 1)) := by
      refine Nat.le_of_mul_le_mul_right (c := d + ν + 1) ?_ (by omega)
      rw [← add_assoc, this, mul_comm 2, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast a
  · omega

lemma bb_sum {ℓ d A : ℕ} : ∀ n, 3 * (d + n) ≤ ℓ → d + n ≤ A → ∑ ν ∈ Icc 1 n, bb ℓ d A ν ≤ 2 * bb ℓ d A n
  | 0, _, _ => by simp only [zero_lt_one, Icc_eq_empty_of_lt, sum_empty]; unfold bb; positivity
  | n + 1, h1, h2 => by
    rw [sum_Icc_succ_top (by omega)]
    have := bb_sum (ℓ := ℓ) (d := d) (A := A) n (by omega) (by omega)
    linarith [bb_step (ν := n) h1 h2]

lemma epsLong_le {Q q ℓ d A mm dd s J ep E : ℕ} (hQ : 1 < Q) (hq : 0 < q) (hE : 0 < E) (hp : 0 < ep)
    (h1 : 3 * (d + mm) ≤ ℓ) (h2 : d + mm + 1 ≤ A) :
    epsLong Q ℓ d A mm (ep / E) (colN q dd s J) ≤
      ((dd ^ s + ch (J + s - 1) s) * (Q * (2 * ch ℓ (d + mm) * ch (A - (mm + 1)) d +
        ch ℓ (d + (mm + 1)) * ch (A - mm) d) * E) ^ 2 : ℕ) /
      (q ^ s * ((Q - 1) * ep * (ch (A - mm) d * ch (A - (mm + 1)) d)) ^ 2 : ℕ) := by
  have p : (0 : ℝ) < (A - (mm + 1)).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have p' : (0 : ℝ) < (A - mm).choose d := by exact_mod_cast Nat.choose_pos (by omega)
  have hQ' : (0 : ℝ) < Q - 1 := sub_pos.2 (by exact_mod_cast hQ)
  have hs := bb_sum (A := A) mm h1 (by omega)
  have h0 : 0 ≤ ∑ ν ∈ Icc 1 mm, bb ℓ d A ν := sum_nonneg fun _ _ => by unfold bb; positivity
  have h0' : 0 ≤ bb ℓ d A (mm + 1) := by unfold bb; positivity
  have hc : 0 ≤ colN q dd s J := by unfold colN; positivity
  unfold epsLong
  rw [sum_Icc_succ_top (by omega)]
  calc _ ≤ colN q dd s J * (Q * (2 * bb ℓ d A mm + bb ℓ d A (mm + 1)) / ((Q - 1) * (ep / E))) ^ 2 := by
        gcongr
    _ = _ := by
        simp only [ch_eq, colN, bb, div_pow]
        push_cast [hQ.le]
        field_simp

lemma eps6_eq {Q q ℓ k₀ μ A mm b g ep E nθ : ℕ} (hQ : 0 < Q) (hq : 0 < q) (hE : 0 < E) (hθ : 0 < nθ)
    (h2 : μ * k₀ + b * g * μ + mm + 1 ≤ A) :
    eps6 Q q ℓ k₀ μ A mm b g (ep / E) nθ =
      (ch ℓ (μ * k₀ + b * g * μ + (mm + 1)) * (E * q * nθ) + ch (A - (mm + 1)) (μ * k₀ + b * g * μ) *
        Q ^ (mm + 1) * (ep * q * nθ + E * nθ + E * q * max (k₀ + b * (2 * g - 1) + 2)
          (b * g * badCls (μ * k₀ + b * g * μ) (b * g * μ) A mm g)) : ℕ) /
      (ch (A - (mm + 1)) (μ * k₀ + b * g * μ) * Q ^ (mm + 1) * (E * q * nθ) : ℕ) := by
  have p : (0 : ℝ) < (A - (mm + 1)).choose (μ * k₀ + b * g * μ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold eps6 bb
  generalize max (k₀ + b * (2 * g - 1) + 2) _ = M
  simp only [ch_eq]
  push_cast
  field_simp
  ring

lemma eps7_eq {ℓ A t E : ℕ} (hE : 0 < E) :
    (1 + 1 / (E : ℝ)) * eps7 ℓ A t = ((E + 1) * (A - 1) ^ t : ℕ) / (E * ℓ ^ t : ℕ) := by
  unfold eps7
  push_cast
  rw [div_pow, mul_div_mul_comm]
  congr 1
  field_simp

def check (r : Row) : Bool :=
  force (r.μ * r.k₀ + 16 * 8 * r.μ) fun d => force (r.ρ - 1) fun mm =>
  decide (1 ≤ r.μ ∧ d + mm + 16 ≤ r.As ∧ r.μ * r.k₀ + 97 ≤ r.As ∧ 0 < r.ρ ∧ 0 < r.ep ∧ 0 < r.s ∧
    2 * r.s + r.t ≤ r.μ * r.k₀ ∧ 3 * (d + mm) ≤ r.ℓ ∧ r.ℓ ≤ 2 ^ 16) &&
  force (ch r.ℓ (d + mm)) fun n0 => force (ch r.ℓ (d + (mm + 1))) fun n1 =>
  force (ch (r.As - mm) d) fun d0 => force (ch (r.As - (mm + 1)) d) fun d1 =>
  below ((r.dd ^ r.s + ch (r.μ * r.k₀ + 2 * (16 * 8 * r.μ) + 2 * mm + r.s - 1) r.s) *
      (2 ^ 16 * (2 * n0 * d1 + n1 * d0) * 2 ^ 140) ^ 2)
    ((2 ^ 128) ^ r.s * ((2 ^ 16 - 1) * r.ep * (d0 * d1)) ^ 2) r.b1 &&
  below (n1 * (2 ^ 140 * 2 ^ 128 * (2 ^ 128 - 2 ^ 64)) + d1 * (2 ^ 16) ^ (mm + 1) *
      (r.ep * 2 ^ 128 * (2 ^ 128 - 2 ^ 64) + 2 ^ 140 * (2 ^ 128 - 2 ^ 64) + 2 ^ 140 * 2 ^ 128 *
        max (r.k₀ + 16 * (2 * 8 - 1) + 2) (16 * 8 * badCls d (16 * 8 * r.μ) r.As mm 8)))
    (d1 * (2 ^ 16) ^ (mm + 1) * (2 ^ 140 * 2 ^ 128 * (2 ^ 128 - 2 ^ 64))) r.b6 &&
  below ((2 ^ r.fb + 1) * (r.As - 1) ^ r.t) (2 ^ r.fb * r.ℓ ^ r.t) r.b7

lemma sets34 : (2 ^ 16).choose 34 * 2 ^ 128 ≤ 2 * (2 ^ 16) ^ 34 := by
  rw [← ch_eq]; decide +kernel

theorem check_sound {r : Row} (h : check r) : r.Holds := by
  simp only [check, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b6⟩, b7⟩ := h
  have c1 : (2 : ℝ) ^ 140 = (2 ^ 140 : ℕ) := by norm_num
  have c2 : (2 : ℝ) ^ 128 - 2 ^ 64 = (2 ^ 128 - 2 ^ 64 : ℕ) := by norm_num
  have c3 : (2 : ℝ) ^ r.fb = (2 ^ r.fb : ℕ) := by norm_num
  refine ⟨⟨by norm_num, a1, a2, by unfold Delta; omega,
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ a9)).trans sets34⟩, ⟨a4, a5, a6⟩, a7, ?_, ?_, ?_⟩
  · rw [c1]
    exact (epsLong_le (by norm_num) (by norm_num) (by norm_num) a5 a8 (by omega)).trans (below_sound b1)
  · rw [c1, c2, eps6_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)]
    exact below_sound b6
  · rw [c3, eps7_eq (by positivity)]
    exact below_sound b7
end
end ClaimLayer.LayerProofs
