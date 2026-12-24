import Mathlib
import Foundations.Math.Sizes

/-! Growth exponents for sequences of natural numbers: `f n ≤ n ^ (α + o(1))` and `n ^ (β - o(1)) ≤ g n`.
Comparing two explicit sequences for large `n` then amounts to comparing two real numbers.

The growth calculi and their uses:
* `UpExp`, `LowExp` (tactic `growth`): comparison of explicit sequences at large indices;
* `Polylog`: powers of the logarithm, at large indices;
* `MonoLe` (tactic `monomial_bound`): one number compared with a power of another, without asymptotics;
* `Asymp.Poly` (tactic `poly`): polynomial in `2 ^ level`, on an arbitrary index type;
* `Crypto.PolyBd` (tactic `poly_bd`): polynomial bounds at every index;
* `Unif.PBound` (tactic `ptime`): polynomial in the length of the encoding of the index. -/

noncomputable section

namespace Pke

open Filter

/-- The upper bound `f n ≤ n ^ (α + o(1))`. -/
def UpExp (f : ℕ → ℕ) (α : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ (α + δ)

/-- The lower bound `n ^ (β - o(1)) ≤ g n`. -/
def LowExp (g : ℕ → ℕ) (β : ℝ) : Prop := ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (β - δ) ≤ (g n : ℝ)

variable {f g : ℕ → ℕ} {α β : ℝ}

/-! ## Powers of the index -/

private theorem eventually_one_lt : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < n :=
  (eventually_gt_atTop 1).mono fun _ hn => Nat.one_lt_cast.2 hn

/-- Raising the exponent by any positive amount absorbs a constant factor. -/
theorem eventually_mul_rpow_le (c : ℝ) {a b : ℝ} (h : a < b) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have hc : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ (b - a) :=
    ((tendsto_rpow_atTop (sub_pos.2 h)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  filter_upwards [hc, eventually_one_lt] with n hc hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn
  calc c * (n : ℝ) ^ a ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by gcongr
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn0, sub_add_cancel]

/-! ## Comparison -/

theorem UpExp.eventually_lt (hf : UpExp f α) (hg : LowExp g β) (h : α < β) : ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [hf ((β - α) / 3) (by linarith), hg ((β - α) / 3) (by linarith), eventually_one_lt] with n h1 h2 hn
  have : (n : ℝ) ^ (α + (β - α) / 3) < (n : ℝ) ^ (β - (β - α) / 3) := Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)
  exact_mod_cast (h1.trans_lt this).trans_le h2

theorem UpExp.eventually_le (hf : UpExp f α) (hg : LowExp g β) (h : α < β) : ∀ᶠ n in atTop, f n ≤ g n :=
  (hf.eventually_lt hg h).mono fun _ => le_of_lt

theorem LowExp.eventually_pos (hg : LowExp g β) : ∀ᶠ n in atTop, 0 < g n := by
  filter_upwards [hg 1 one_pos, eventually_one_lt] with n h hn
  exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans hn) _).trans_le h

/-! ## Upper exponents -/

theorem UpExp.mono (hf : UpExp f α) (h : α ≤ β) : UpExp f β := fun δ hδ => by
  filter_upwards [hf δ hδ, eventually_one_lt] with n h1 hn
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith))

theorem UpExp.of_le (hf : UpExp f α) (h : ∀ᶠ n in atTop, g n ≤ f n) : UpExp g α := fun δ hδ => by
  filter_upwards [hf δ hδ, h] with n h1 h2
  exact (Nat.cast_le.2 h2).trans h1

theorem UpExp.const (c : ℕ) : UpExp (fun _ => c) 0 := fun δ hδ => by
  simpa using eventually_mul_rpow_le c hδ

theorem UpExp.id : UpExp (fun n => n) 1 := fun δ hδ => by
  filter_upwards [eventually_one_lt] with n hn
  simpa using Real.rpow_le_rpow_of_exponent_le hn.le (show (1 : ℝ) ≤ 1 + δ by linarith)

theorem UpExp.mul (hf : UpExp f α) (hg : UpExp g β) : UpExp (fun n => f n * g n) (α + β) := fun δ hδ => by
  filter_upwards [hf (δ / 2) (by linarith), hg (δ / 2) (by linarith), eventually_one_lt] with n h1 h2 hn
  calc ((f n * g n : ℕ) : ℝ) = f n * g n := Nat.cast_mul _ _
    _ ≤ (n : ℝ) ^ (α + δ / 2) * (n : ℝ) ^ (β + δ / 2) := by gcongr
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans hn)]; congr 1; ring

theorem UpExp.const_mul (hf : UpExp f α) (c : ℕ) : UpExp (fun n => c * f n) α := by
  simpa using (UpExp.const c).mul hf

theorem UpExp.sup (hf : UpExp f α) (hg : UpExp g α) : UpExp (fun n => max (f n) (g n)) α := fun δ hδ => by
  filter_upwards [hf δ hδ, hg δ hδ] with n h1 h2
  rw [Nat.cast_max]
  exact max_le h1 h2

theorem UpExp.add (hf : UpExp f α) (hg : UpExp g α) : UpExp (fun n => f n + g n) α :=
  ((hf.sup hg).const_mul 2).of_le (.of_forall fun n => by omega)

theorem UpExp.add_max (hf : UpExp f α) (hg : UpExp g β) : UpExp (fun n => f n + g n) (max α β) :=
  (hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _))

theorem UpExp.sup_max (hf : UpExp f α) (hg : UpExp g β) : UpExp (fun n => max (f n) (g n)) (max α β) :=
  (hf.mono (le_max_left _ _)).sup (hg.mono (le_max_right _ _))

theorem UpExp.add_const (hf : UpExp f α) (h0 : 0 ≤ α) (c : ℕ) : UpExp (fun n => f n + c) α :=
  hf.add ((UpExp.const c).mono h0)

theorem UpExp.sub (hf : UpExp f α) (g : ℕ → ℕ) : UpExp (fun n => f n - g n) α :=
  hf.of_le (.of_forall fun _ => Nat.sub_le _ _)

theorem UpExp.pow (hf : UpExp f α) (k : ℕ) : UpExp (fun n => f n ^ k) (k * α) := by
  induction k with
  | zero => simpa using UpExp.const 1
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hf

/-- An upper exponent of the `k`-th power of a sequence yields one for the sequence itself. -/
theorem UpExp.of_pow {k : ℕ} (hk : 0 < k) (hf : UpExp (fun n => f n ^ k) α) : UpExp f (α / k) := fun δ hδ => by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  filter_upwards [hf (δ * k) (by positivity)] with n h
  refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), add_mul, div_mul_cancel₀ _ hk'.ne']
  exact_mod_cast h

/-- Cancellation: from `k * g ≤ f` one gets an upper exponent for `k`. -/
theorem UpExp.of_mul_le {k : ℕ → ℕ} (hf : UpExp f α) (hg : LowExp g β) (h : ∀ᶠ n in atTop, k n * g n ≤ f n) :
    UpExp k (α - β) := fun δ hδ => by
  filter_upwards [hf (δ / 2) (by linarith), hg (δ / 2) (by linarith), h, eventually_one_lt] with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hn0 (β - δ / 2))
  calc (k n : ℝ) * (n : ℝ) ^ (β - δ / 2) ≤ k n * g n := by gcongr
    _ ≤ f n := by exact_mod_cast h3
    _ ≤ _ := h1
    _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring

theorem UpExp.div (hf : UpExp f α) (hg : LowExp g β) : UpExp (fun n => f n / g n) (α - β) :=
  hf.of_mul_le hg (.of_forall fun _ => Nat.div_mul_le_self _ _)

theorem UpExp.div_const (hf : UpExp f α) (c : ℕ) : UpExp (fun n => f n / c) α :=
  hf.of_le (.of_forall fun _ => Nat.div_le_self _ _)

theorem UpExp.nthRoot (hf : UpExp f α) {k : ℕ} (hk : 0 < k) : UpExp (fun n => Nat.nthRoot k (f n)) (α / k) :=
  UpExp.of_pow hk (hf.of_le (.of_forall fun _ => Nat.pow_nthRoot_le (.inl hk.ne')))

theorem UpExp.sqrt (hf : UpExp f α) : UpExp (fun n => Nat.sqrt (f n)) (α / 2) := by
  simpa using UpExp.of_pow two_pos (hf.of_le (.of_forall fun n => Nat.sqrt_le' (f n)))

theorem UpExp.comp (hf : UpExp f α) (hg : UpExp g β) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    UpExp (fun n => f (g n)) (α * β) := fun δ hδ => by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, (β + ε) * (α + ε) ≤ α * β + δ := by
    refine ⟨min 1 (δ / (α + β + 1)), by positivity, ?_⟩
    have h1 := min_le_left 1 (δ / (α + β + 1))
    have h2 := (le_div_iff₀ (by positivity)).1 (min_le_right 1 (δ / (α + β + 1)))
    have h0 : 0 < min 1 (δ / (α + β + 1)) := by positivity
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf ε hε)
  have hc := (UpExp.const ((Finset.range N).sup f)).mono (mul_nonneg hα hβ) δ hδ
  filter_upwards [hc, hg ε hε, eventually_one_lt] with n h1 h2 hn
  rcases lt_or_ge (g n) N with h | h
  · exact (Nat.cast_le.2 (Finset.le_sup (f := f) (Finset.mem_range.2 h))).trans h1
  · calc (f (g n) : ℝ) ≤ (g n : ℝ) ^ (α + ε) := hN _ h
      _ ≤ ((n : ℝ) ^ (β + ε)) ^ (α + ε) := by gcongr
      _ = (n : ℝ) ^ ((β + ε) * (α + ε)) := (Real.rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn.le hεδ

theorem upExp_log_two : UpExp (Nat.log 2) 0 := fun δ hδ => by
  filter_upwards [eventually_mul_rpow_le (δ / 2 * Real.log 2)⁻¹ (half_lt_self hδ)] with n h
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by exact_mod_cast Real.natLog_le_logb n 2
    _ ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) / Real.log 2 := by
      gcongr
      exact Real.log_le_rpow_div (Nat.cast_nonneg n) (half_pos hδ)
    _ = (δ / 2 * Real.log 2)⁻¹ * (n : ℝ) ^ (δ / 2) := by field_simp
    _ ≤ _ := by rwa [zero_add]

theorem UpExp.log (hf : UpExp f α) : UpExp (fun n => Nat.log 2 (f n)) 0 := by
  simpa using upExp_log_two.comp (hf.mono (le_max_left α 0)) le_rfl (le_max_right α 0)

theorem UpExp.clog (hf : UpExp f α) : UpExp (fun n => Nat.clog 2 (f n)) 0 :=
  (hf.log.add_const le_rfl 1).of_le (.of_forall fun n =>
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two (f n)).le)

/-- Growth of the logarithm of a sequence that is eventually at most `2 ^ g`. -/
theorem UpExp.log_of_le (hg : UpExp g α) (h : ∀ᶠ n in atTop, f n ≤ 2 ^ g n) : UpExp (fun n => Nat.log 2 (f n)) α :=
  hg.of_le (h.mono fun n hn => by simpa using Nat.log_mono_right (b := 2) hn)

/-! ## Lower exponents -/

theorem LowExp.mono (hg : LowExp g β) (h : α ≤ β) : LowExp g α := fun δ hδ => by
  filter_upwards [hg δ hδ, eventually_one_lt] with n h1 hn
  exact (Real.rpow_le_rpow_of_exponent_le hn.le (by linarith)).trans h1

theorem LowExp.of_le (hg : LowExp g β) (h : ∀ᶠ n in atTop, g n ≤ f n) : LowExp f β := fun δ hδ => by
  filter_upwards [hg δ hδ, h] with n h1 h2
  exact h1.trans (Nat.cast_le.2 h2)

theorem LowExp.const {c : ℕ} (hc : 0 < c) : LowExp (fun _ => c) 0 := fun δ hδ => by
  filter_upwards [eventually_one_lt] with n hn
  exact (Real.rpow_le_one_of_one_le_of_nonpos hn.le (by linarith)).trans (Nat.one_le_cast.2 hc)

theorem LowExp.id : LowExp (fun n => n) 1 := fun δ hδ => by
  filter_upwards [eventually_one_lt] with n hn
  simpa using Real.rpow_le_rpow_of_exponent_le hn.le (show 1 - δ ≤ (1 : ℝ) by linarith)

theorem LowExp.mul (hf : LowExp f α) (hg : LowExp g β) : LowExp (fun n => f n * g n) (α + β) := fun δ hδ => by
  filter_upwards [hf (δ / 2) (by linarith), hg (δ / 2) (by linarith), eventually_one_lt] with n h1 h2 hn
  calc (n : ℝ) ^ (α + β - δ) = (n : ℝ) ^ (α - δ / 2) * (n : ℝ) ^ (β - δ / 2) := by
        rw [← Real.rpow_add (zero_lt_one.trans hn)]; congr 1; ring
    _ ≤ f n * g n := by gcongr
    _ = ((f n * g n : ℕ) : ℝ) := (Nat.cast_mul _ _).symm

theorem LowExp.add_right (hf : LowExp f α) (g : ℕ → ℕ) : LowExp (fun n => f n + g n) α :=
  hf.of_le (.of_forall fun _ => Nat.le_add_right _ _)

theorem LowExp.add_left (hg : LowExp g β) (f : ℕ → ℕ) : LowExp (fun n => f n + g n) β :=
  hg.of_le (.of_forall fun _ => Nat.le_add_left _ _)

theorem LowExp.add_max (hf : LowExp f α) (hg : LowExp g β) : LowExp (fun n => f n + g n) (max α β) := by
  rcases max_choice α β with h | h <;> rw [h]
  exacts [hf.add_right g, hg.add_left f]

theorem LowExp.pow (hg : LowExp g β) (k : ℕ) : LowExp (fun n => g n ^ k) (k * β) := by
  induction k with
  | zero => simpa using LowExp.const one_pos
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hg

/-- A lower exponent of the `k`-th power of a sequence yields one for the sequence itself. -/
theorem LowExp.of_pow {k : ℕ} (hk : 0 < k) (hg : LowExp (fun n => g n ^ k) β) : LowExp g (β / k) := fun δ hδ => by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  filter_upwards [hg (δ * k) (by positivity)] with n h
  refine le_of_pow_le_pow_left₀ hk.ne' (by positivity) ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), sub_mul, div_mul_cancel₀ _ hk'.ne']
  exact_mod_cast h

/-- Cancellation: from `g ≤ k * f` one gets a lower exponent for `k`. -/
theorem LowExp.of_le_mul {k : ℕ → ℕ} (hg : LowExp g β) (hf : UpExp f α) (h : ∀ᶠ n in atTop, g n ≤ k n * f n) :
    LowExp k (β - α) := fun δ hδ => by
  filter_upwards [hf (δ / 2) (by linarith), hg (δ / 2) (by linarith), h, eventually_one_lt] with n h1 h2 h3 hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans hn
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hn0 (α + δ / 2))
  calc (n : ℝ) ^ (β - α - δ) * (n : ℝ) ^ (α + δ / 2) = (n : ℝ) ^ (β - δ / 2) := by
        rw [← Real.rpow_add hn0]; congr 1; ring
    _ ≤ g n := h2
    _ ≤ k n * f n := by exact_mod_cast h3
    _ ≤ _ := by gcongr

/-- The lower exponent is unaffected by constant factors. -/
theorem LowExp.of_le_const_mul (hg : LowExp g β) (c : ℕ) (h : ∀ᶠ n in atTop, g n ≤ c * f n) : LowExp f β := by
  simpa using hg.of_le_mul (UpExp.const c) (h.mono fun n hn => by rwa [mul_comm])

theorem LowExp.div (hg : LowExp g β) (hf : UpExp f α) (h : α < β) (hpos : ∀ᶠ n in atTop, 0 < f n) :
    LowExp (fun n => g n / f n) (β - α) := by
  refine hg.of_le_mul (hf.const_mul 2) ?_
  filter_upwards [hf.eventually_le hg h, hpos] with n h1 h2
  have h3 : 0 < g n / f n := Nat.div_pos h1 h2
  have h4 : g n < f n * (g n / f n + 1) := Nat.lt_mul_div_succ _ h2
  nlinarith

theorem LowExp.div_const (hg : LowExp g β) (h : 0 < β) {c : ℕ} (hc : 0 < c) : LowExp (fun n => g n / c) β := by
  simpa using hg.div (UpExp.const c) h (.of_forall fun _ => hc)

theorem LowExp.sub (hg : LowExp g β) (hf : UpExp f α) (h : α < β) : LowExp (fun n => g n - f n) β :=
  hg.of_le_const_mul 2 (((hf.const_mul 2).eventually_le hg h).mono fun n hn => by omega)

theorem LowExp.nthRoot (hg : LowExp g β) {k : ℕ} (hk : 0 < k) : LowExp (fun n => Nat.nthRoot k (g n)) (β / k) := by
  refine LowExp.of_pow hk (hg.of_le_const_mul (2 ^ k) (hg.eventually_pos.mono fun n hn => ?_))
  have h1 : 1 ≤ Nat.nthRoot k (g n) := (Nat.le_nthRoot_iff hk.ne').2 (by rwa [one_pow])
  calc g n ≤ (Nat.nthRoot k (g n) + 1) ^ k := (Nat.lt_pow_nthRoot_add_one hk.ne' _).le
    _ ≤ (2 * Nat.nthRoot k (g n)) ^ k := by gcongr; omega
    _ = _ := mul_pow _ _ _

theorem LowExp.sqrt (hg : LowExp g β) : LowExp (fun n => Nat.sqrt (g n)) (β / 2) := by
  have := hg.nthRoot two_pos
  refine LowExp.of_le (by simpa using this) (.of_forall fun n => Nat.le_sqrt'.2 ?_)
  exact Nat.pow_nthRoot_le (.inl two_ne_zero)

/-! ## Consequences -/

theorem LowExp.tendsto (hg : LowExp g β) (h : 0 < β) : Tendsto g atTop atTop :=
  tendsto_atTop.2 fun c => (UpExp.const c).eventually_le hg h

theorem LowExp.comp (hf : LowExp f α) (hg : LowExp g β) (hα : 0 < α) (hβ : 0 < β) :
    LowExp (fun n => f (g n)) (α * β) := fun δ hδ => by
  obtain ⟨ε, hε, hεα, hεδ⟩ : ∃ ε > 0, ε ≤ α ∧ α * β - δ ≤ (β - ε) * (α - ε) := by
    refine ⟨min α (δ / (α + β)), by positivity, min_le_left _ _, ?_⟩
    have := (le_div_iff₀ (by positivity)).1 (min_le_right α (δ / (α + β)))
    nlinarith [mul_self_nonneg (min α (δ / (α + β)))]
  filter_upwards [(hg.tendsto hβ).eventually (hf ε hε), hg ε hε, eventually_ge_atTop 1] with n h1 h2 hn
  calc (n : ℝ) ^ (α * β - δ) ≤ (n : ℝ) ^ ((β - ε) * (α - ε)) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) hεδ
    _ = ((n : ℝ) ^ (β - ε)) ^ (α - ε) := Real.rpow_mul (Nat.cast_nonneg n) _ _
    _ ≤ (g n : ℝ) ^ (α - ε) := Real.rpow_le_rpow (by positivity) h2 (sub_nonneg.2 hεα)
    _ ≤ _ := h1

/-- A polynomial is eventually at most the exponential of a positive power. -/
theorem UpExp.eventually_le_two_pow (hf : UpExp f α) (hg : LowExp g β) (h : 0 < β) :
    ∀ᶠ n in atTop, f n ≤ 2 ^ g n :=
  (hf.clog.eventually_le hg h).mono fun _ hn => (Nat.clog_le_iff_le_pow one_lt_two).1 hn

theorem UpExp.eventually_pow_le (hf : UpExp f α) {a b : ℕ} (h : α * b < a) : ∀ᶠ n in atTop, f n ^ b ≤ n ^ a :=
  (hf.pow b).eventually_le (LowExp.id.pow a) (by linarith)

/-- A sequence with an upper exponent is polynomially bounded for large indices. -/
theorem UpExp.exists_eventually_le_pow (hf : UpExp f α) : ∃ k, ∀ᶠ n in atTop, f n ≤ n ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  exact ⟨k, by simpa using hf.eventually_pow_le (a := k) (b := 1) (by simpa using hk)⟩

/-- A polynomial upper bound that holds for every index. -/
theorem UpExp.exists_le_mul_pow (hf : UpExp f α) : ∃ K k, ∀ n, f n ≤ K * (n + 1) ^ k := by
  obtain ⟨k, hk⟩ := hf.exists_eventually_le_pow
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  refine ⟨(Finset.range N).sup f + 1, k, fun n => ?_⟩
  rcases lt_or_ge n N with h | h
  · exact ((Finset.le_sup (Finset.mem_range.2 h)).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  · exact ((hN n h).trans (Nat.pow_le_pow_left n.le_succ k)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem tendsto_log_two : Tendsto (Nat.log 2) atTop atTop :=
  tendsto_atTop.2 fun c => (eventually_ge_atTop (2 ^ c)).mono fun _ => Nat.le_log_of_pow_le one_lt_two

theorem tendsto_log2 : Tendsto Nat.log2 atTop atTop := tendsto_log_two.congr fun _ => Nat.log2_eq_log_two.symm

/-- Consider a property of a level, a size and an advantage, monotone in size and advantage. It transfers
from the powers of `2 ^ u` to the powers of `t` by taking `u = log t`. -/
theorem eventually_level_log {P : ℕ → ℕ → ℝ → Prop}
    (h : ∀ C : ℕ, ∀ᶠ u : ℕ in atTop, P u (2 ^ (C * u)) (1 / 2 ^ (C * u)))
    (mono : ∀ {u s s' δ δ'}, P u s δ → s' ≤ s → δ ≤ δ' → P u s' δ') (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, P (Nat.log 2 t) (t ^ C) (1 / t ^ C) := by
  filter_upwards [tendsto_log_two.eventually (h (2 * C)), tendsto_log_two.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with t ht h1 h0
  have le := pow_le_two_pow_mul_log (C := C) le_rfl h1
  exact mono ht le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le))

/-! ## Rounded real powers -/

theorem upExp_ceil_rpow (hβ : 0 ≤ β) : UpExp (fun n => ⌈(n : ℝ) ^ β⌉₊) β := fun δ hδ => by
  filter_upwards [eventually_mul_rpow_le 2 (lt_add_of_pos_right β hδ), eventually_ge_atTop 1] with n h hn
  have one : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow (Nat.one_le_cast.2 hn) hβ
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]

theorem upExp_floor_rpow (hβ : 0 ≤ β) : UpExp (fun n => ⌊(n : ℝ) ^ β⌋₊) β :=
  (upExp_ceil_rpow hβ).of_le (.of_forall fun _ => Nat.floor_le_ceil _)

theorem lowExp_floor_rpow (hβ : 0 ≤ β) : LowExp (fun n => ⌊(n : ℝ) ^ β⌋₊) β := fun δ hδ => by
  filter_upwards [eventually_mul_rpow_le 2 (sub_lt_self β hδ), eventually_ge_atTop 1] with n h hn
  linarith [Nat.div_two_lt_floor (Real.one_le_rpow (Nat.one_le_cast.2 hn) hβ)]

/-! ## A tactic applying the closure rules -/

/-- Applies a single closure rule, selected by the form of the sequence. The exponent in the goal must be a
metavariable. -/
macro "growth_step" : tactic => `(tactic| with_reducible first
  | assumption
  | exact UpExp.const _ | exact UpExp.id
  | apply UpExp.add_max | apply UpExp.sup_max | apply UpExp.mul | apply UpExp.pow | apply UpExp.sub
  | apply UpExp.div_const | apply UpExp.div | apply UpExp.sqrt | apply UpExp.nthRoot
  | apply UpExp.log | apply UpExp.clog
  | apply LowExp.const | exact LowExp.id
  | apply LowExp.add_max | apply LowExp.mul | apply LowExp.pow | apply LowExp.sub
  | apply LowExp.div_const | apply LowExp.div | apply LowExp.sqrt | apply LowExp.nthRoot
  | apply LowExp.eventually_pos)

/-- The tactic `growth` handles goals of the forms `UpExp f α`, `LowExp g β`, `∀ᶠ n in atTop, f n ≤ g n`
(likewise with `<` or `≤ 2 ^ g n`) and `Tendsto g atTop atTop`. The sequences may be formed from constants,
the index and sequences having an `UpExp` / `LowExp` hypothesis in the context, using `+ * ^ / -`, `max`,
roots and logarithms. Inequalities between exponents are passed to `norm_num`, `positivity` and `linarith`;
whatever these do not close remains as a goal. -/
macro (name := growthTac) (priority := low) "growth" : tactic => `(tactic| focus (
  with_reducible first
    | apply UpExp.mono | apply LowExp.mono | apply LowExp.tendsto
    | apply UpExp.eventually_le_two_pow | apply UpExp.eventually_le | apply UpExp.eventually_lt
  repeat' growth_step
  all_goals try first
    | positivity | linarith
    | ((try simp only [add_max, max_add, max_le_iff, max_lt_iff]); push_cast; (repeat' apply And.intro);
        all_goals first | positivity | linarith | exact le_max_of_le_right (by linarith))
    | (norm_num; done) | (norm_num; linarith)
    | (simp only [max_def]; split_ifs <;> push_cast <;> linarith)))

-- Where `Pke` is open, it takes precedence over the shared library's tactic of the same name.
attribute [scoped tactic_parser high] growthTac

/-! ## Statements in direct form -/

theorem eventually_mul_pow_le_two_pow_div (c k : ℕ) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, c * (n + 1) ^ k ≤ 2 ^ (n / q) := by growth

theorem eventually_mul_log_pow_le (c b k : ℕ) : ∀ᶠ n : ℕ in atTop, c * (Nat.log 2 n + b) ^ k ≤ n := by growth

end Pke
