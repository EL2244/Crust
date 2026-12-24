import MerklePuzzles.Cost.Calls
import MerklePuzzles.Cost.Noticeable

/-!
# Choosing parameters

Costs are counted with the calculus of the companion note 000076. There `Grows f a` says that `f ≤ N ^ (a + o(1))`, `Small f`
that `f ≤ N ^ o(1)`, and `Param f` that the algorithm can compute `f` from `N`. (The calculus allows powers of any
`scale N`. For us that is `N`.) This file adds lower bounds, which are needed to divide by a parameter.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

variable [Scale] {f g : ℕ → ℕ} {a b x y : ℝ}

/-- `f = N ^ (a + o(1))`, from above and from below. -/
structure About (f : ℕ → ℕ) (a : ℝ) : Prop where
  grows : Grows f a
  ge : ∀ b < a, ∀ᶠ N in atTop, (scale N : ℝ) ^ b ≤ f N

namespace About

theorem of_le (h : About f a) (grows : Grows g a) (le : ∀ N, f N ≤ g N) : About g a :=
  ⟨grows, fun b lt => (h.ge b lt).mono fun N ge => ge.trans (Nat.cast_le.2 (le N))⟩

theorem exceeds (h : About g b) (hf : Grows f a) (lt : a < b) : ∀ᶠ N in atTop, f N ≤ g N := by
  obtain ⟨c, above, below⟩ := exists_between lt
  filter_upwards [hf.le c above, h.ge c below] with N small large using Nat.cast_le.1 (small.trans large)

theorem tendsto (h : About g b) (pos : 0 < b) : Tendsto g atTop atTop :=
  tendsto_atTop.2 fun c => h.exceeds (.const c) pos

theorem le_of_grows (h : About g b) (hg : Grows g a) : b ≤ a := not_lt.1 fun lt =>
  have := hg.nonneg
  have more : Grows (fun N => g N + 1) a := .infer
  let ⟨_, impossible⟩ := (h.exceeds more lt).exists
  Nat.not_succ_le_self _ impossible

theorem grows_div (h : About g b) (hf : Grows f a) (le : b ≤ a) : Grows (fun N => f N / g N) (a - b) := by
  refine ⟨sub_nonneg.2 le, fun c lt => ?_⟩
  obtain ⟨b', above, below⟩ := exists_between (show a - c < b by linarith)
  exact (hf.div_of_rpow_le (below.le.trans le) (h.ge b' below)).le c (by linarith)

theorem grows_pow_sub {q : ℕ → ℕ} [∀ N, NeZero (q N)] (h : About (fun N => q N ^ g N) b)
    (hf : Grows (fun N => q N ^ f N) a) (le : b ≤ a) : Grows (fun N => q N ^ (f N - g N)) (a - b) := by
  have := h.grows_div hf le
  have quotient : Grows (fun N => q N ^ f N / q N ^ g N + 1) (a - b) := .infer
  refine quotient.of_le fun N => ?_
  rcases le_total (g N) (f N) with le | ge
  · exact (Nat.pow_div le (NeZero.pos _)).ge.trans (Nat.le_succ _)
  · simp [Nat.sub_eq_zero_of_le ge]

end About

theorem eventually_rpow_le (h : Grows f a) (nonneg : 0 ≤ x) (lt : a * x < y) :
    ∀ᶠ N in atTop, (f N : ℝ) ^ x ≤ (scale N : ℝ) ^ y := by
  obtain ⟨δ, pos, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) x
  filter_upwards [h.le (a + δ) (by linarith), eventually_one_le_scale] with N le one
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) le nonneg).trans ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le one (by linarith)

theorem grows_floor_rpow (h : Grows f a) (nonneg : 0 ≤ x) : Grows (fun N => ⌊(f N : ℝ) ^ x⌋₊) (a * x) :=
  ⟨mul_nonneg h.nonneg nonneg, fun _ lt =>
    (eventually_rpow_le h nonneg lt).mono fun _ => (Nat.floor_le (by positivity)).trans⟩

theorem about_floor_rpow (pos : 0 < x) : About (fun N => ⌊(scale N : ℝ) ^ x⌋₊) x := by
  refine ⟨(grows_floor_rpow .scale pos.le).mono, fun b lt => ?_⟩
  filter_upwards [eventually_mul_rpow_le 2 lt, eventually_le_rpow 2 pos] with N twice two
  linarith [Nat.lt_floor_add_one ((scale N : ℝ) ^ x)]

theorem grows_comp {P : ℕ → ℕ} (upper : Shared.ExponentAtMost P x) (nonneg : 0 ≤ x) (h : Grows f a)
    (large : Tendsto f atTop atTop) : Grows (fun N => P (f N)) (a * x) := by
  refine ⟨mul_nonneg h.nonneg nonneg, fun y lt => ?_⟩
  obtain ⟨δ, pos, room⟩ := exists_pos_mul_lt (sub_pos.2 lt) a
  filter_upwards [large.eventually (upper δ pos),
    eventually_rpow_le (x := x + δ) (y := y) h (by linarith) (by linarith)] with N using le_trans

variable [Model]

/-- Binary search: a number that can be compared with any other is computed bit by bit. -/
theorem param_of_comparison (grows : Grows f a) (compare : Local fun N (v : ℕ) => v ≤ f N) : Param f := by
  obtain ⟨L, _, _, words, enough⟩ : ∃ L, Param L ∧ Small L ∧ Poly (fun N => 2 ^ L N) ∧ ∀ N, f N < 2 ^ L N := by
    obtain ⟨c, bound⟩ := grows.poly.exists_lt_pow
    obtain ⟨_, power⟩ := Param.poly (m := fun N => (scale N + 2) ^ c)
    obtain ⟨L, param, small, words, enough⟩ := exists_two_pow_ge _ power
    exact ⟨L, param, small, words.poly, fun N => (bound N).trans_le (enough N)⟩
  have place : Local fun N (p : Unit × ℕ × ℕ) => 2 ^ (L N - (p.2.1 + 1)) :=
    .pow words fun _ _ => Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
  have bit := compare.comp (f := fun N (p : Unit × ℕ × ℕ) => (2 * p.2.2 + 1) * 2 ^ (L N - (p.2.1 + 1))) (by locality)
  have search := Fast.loop_of_bound (a := 0) L (fun N (_ : Unit) t => f N / 2 ^ (L N - t))
    ((Fast.of_local (f := fun _ _ => 0)).of_eq fun N _ => (Nat.div_eq_of_lt (enough N)).symm)
    (Fast.of_local (bit.ite (dec := fun _ _ => inferInstance) (f := fun _ p => 2 * p.2.2 + 1)
      (g := fun _ p => 2 * p.2.2) (by locality) (by locality)))
    (fun N _ t lt => by
      simp only [← Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      rw [show L N - t = L N - (t + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
      split_ifs <;> omega)
    grows.poly fun N _ t _ i => by
      show ite .. ≤ _
      split_ifs
      exacts [Nat.div_le_self .., Nat.zero_le _]
  exact .of_local grows.poly (search.toLocal.of_eq fun _ _ => by simp)

/-- A rational power is compared with an integer by raising both to the denominator. -/
theorem param_floor_rpow {σ : ℚ} (pos : (0 : ℝ) < σ) : Param fun N => ⌊(scale N : ℝ) ^ (σ : ℝ)⌋₊ := by
  have power (k : ℕ) : Local fun _ (v : ℕ) => v ^ k := by
    induction k with
    | zero => exact .param fun _ => 1
    | succ k ih => exact ih.mul .id
  obtain ⟨k, numerator⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (Rat.cast_pos.1 pos).le)
  have cleared : (σ : ℝ) * σ.den = k := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 σ.den_nz), numerator, Int.cast_natCast]
  refine param_of_comparison (about_floor_rpow pos).grows
    (((power σ.den).le (.param fun N => scale N ^ k)).of_iff fun N v => ?_)
  rw [Nat.le_floor_iff (by positivity), ← pow_le_pow_iff_left₀ (a := (v : ℝ)) (by positivity) (by positivity) σ.den_nz,
    ← Real.rpow_mul_natCast (by positivity), cleared, Real.rpow_natCast]
  norm_cast

/-- A probability of `n ^ (-x)` is at least `1 / T`, for a number `T` that can be computed. -/
theorem exists_reciprocal {n : ℕ → ℕ} (h : Grows n a) (large : Tendsto n atTop atTop) (nonneg : 0 ≤ x)
    (lt : a * x < y) : ∃ T, Param T ∧ Grows T y ∧ ∀ᶠ N in atTop, 1 ≤ T N * (n N : ℝ) ^ (-x) := by
  obtain ⟨z, above, below⟩ := exists_between lt
  obtain ⟨T, param, grows, enough⟩ := exists_param_between ((mul_nonneg h.nonneg nonneg).trans above.le) below
  refine ⟨T, param, grows, ?_⟩
  filter_upwards [eventually_rpow_le h nonneg above, large.eventually (eventually_gt_atTop 0)] with N le pos
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos (Nat.cast_pos.2 pos) _)]
  exact le.trans (enough N).2

variable (q : ℕ → ℕ) [Param q] [Small q]

/-- Rounding up to a power of `q`. -/
theorem exists_pow_ge (f : ℕ → ℕ) [Param f] (grows : Grows f a := by exact .infer)
    (base : ∀ N, 2 ≤ q N := by exact fun _ => Nat.Prime.two_le Fact.out) :
    ∃ ν, Param ν ∧ Small ν ∧ Grows (fun N => q N ^ ν N) a ∧ ∀ N, f N ≤ q N ^ ν N :=
  ⟨_, param_digitCount q f base, inferInstance, grows.round_up q, fun N => (lt_pow_digitCount (base N) _).le⟩

variable {q} in
omit [Param q] in
/-- Dividing one power of `q` by another, with `c` digits to spare. -/
theorem About.exists_quotient [∀ N, NeZero (q N)] [Param f] [Small f] [Param g]
    (divisor : About (fun N => q N ^ g N) b) (whole : Grows (fun N => q N ^ f N) a) (le : b ≤ a) (c : ℕ) :
    ∃ κ, Param κ ∧ Small κ ∧ Grows (fun N => q N ^ κ N) (a - b) ∧ ∀ N, c + f N ≤ g N + κ N :=
  have spare : Grows (fun N => q N ^ c * q N ^ f N) a := .infer
  ⟨fun N => c + f N - g N, inferInstance, inferInstance,
    divisor.grows_pow_sub (spare.of_le fun _ => (pow_add ..).le) le, fun _ => le_add_tsub⟩

/-- Between any two exponents lies that of the size of a vector space. -/
theorem exists_dimension [∀ N, Fact (q N).Prime] (nonneg : 0 ≤ x) (lt : x < y) :
    ∃ σ ν, x ≤ σ ∧ σ ≤ y ∧ Param ν ∧ Small ν ∧ About (fun N => q N ^ ν N) σ := by
  obtain ⟨σ, lower, upper⟩ := exists_rat_btwn lt
  have power := about_floor_rpow (nonneg.trans_lt lower)
  have := param_floor_rpow (nonneg.trans_lt lower)
  obtain ⟨ν, param, small, grows, longer⟩ := exists_pow_ge q _ power.grows
  exact ⟨σ, ν, lower.le, upper.le, param, small, power.of_le grows longer⟩

end AverageThreeSum
