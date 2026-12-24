import ShiftConjugacy.Background.PowerSeries
/-!
The norm |x| = Σ |x_k| r^k of Section 6.2, in which long edges are small, and the ring 𝒪 of series of finite norm. The
norm may be infinite, so it appears only in bounds: `NormLE x a` says that |x| ≤ a. What makes it useful over ℤ is that
a small series has no short terms at all (`NormLE.dvd`).
-/
namespace ShiftConjugacy
open PowerSeries Finset Filter
noncomputable section

/-- The radius r, with 0 < r < 1. -/
class Radius where
  r : ℝ
  pos : 0 < r
  lt_one : r < 1
export Radius (r)
variable [Radius]

theorem r_pow_pos (k : ℕ) : 0 < r ^ k := pow_pos Radius.pos k

theorem r_pow_anti {a b : ℕ} (h : a ≤ b) : r ^ b ≤ r ^ a := pow_le_pow_of_le_one Radius.pos.le Radius.lt_one.le h

theorem r_pow_le_one (k : ℕ) : r ^ k ≤ 1 := by simpa using r_pow_anti (Nat.zero_le k)

theorem le_of_r_pow_le {a b : ℕ} (h : r ^ b ≤ r ^ a) : a ≤ b :=
  (pow_le_pow_iff_right_of_lt_one₀ Radius.pos Radius.lt_one).1 h

theorem r_pow_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ k : ℕ in atTop, r ^ k < ε :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one Radius.pos.le Radius.lt_one).eventually_lt_const h

/-! ## The norm -/

section normed
variable {R : Type} [NormedCommRing R] {x y : R⟦X⟧} {a b ε : ℝ}

/-- The norm |x| = Σ |x_k| r^k is at most `a`. -/
def NormLE (x : R⟦X⟧) (a : ℝ) : Prop := ∀ K, ∑ k ∈ range K, ‖coeff k x‖ * r ^ k ≤ a

theorem term_nonneg (z : R) (k : ℕ) : 0 ≤ ‖z‖ * r ^ k := mul_nonneg (norm_nonneg _) (r_pow_pos k).le

theorem partial_mono (x : R⟦X⟧) {K K' : ℕ} (h : K ≤ K') :
    ∑ k ∈ range K, ‖coeff k x‖ * r ^ k ≤ ∑ k ∈ range K', ‖coeff k x‖ * r ^ k :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => term_nonneg _ _

theorem NormLE.nonneg (h : NormLE x a) : 0 ≤ a := by simpa using h 0

theorem NormLE.mono (h : NormLE x a) (hab : a ≤ b) : NormLE x b := fun K => (h K).trans hab

/-- Change the series to an equal one and weaken the bound. -/
theorem NormLE.cast (h : NormLE x a) (hxy : y = x) (hab : a ≤ b) : NormLE y b := hxy ▸ h.mono hab

theorem NormLE.term (h : NormLE x a) (k : ℕ) : ‖coeff k x‖ * r ^ k ≤ a :=
  (single_le_sum (f := fun k => ‖coeff k x‖ * r ^ k) (fun _ _ => term_nonneg _ _) (self_mem_range_succ k)).trans (h _)

theorem NormLE.of_norm_le {R' : Type} [NormedCommRing R'] {y : R'⟦X⟧} (h : NormLE x a)
    (hy : ∀ k, ‖coeff k y‖ ≤ ‖coeff k x‖) : NormLE y a :=
  fun K => (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hy k) (r_pow_pos k).le).trans (h K)

theorem normLE_zero (h : 0 ≤ a) : NormLE (0 : R⟦X⟧) a := fun K => by simpa using h

theorem NormLE.neg (h : NormLE x a) : NormLE (-x) a := h.of_norm_le fun k => by simp

theorem NormLE.add (hx : NormLE x a) (hy : NormLE y b) : NormLE (x + y) (a + b) := fun K => by
  refine le_trans ?_ (add_le_add (hx K) (hy K))
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← add_mul, map_add]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (r_pow_pos k).le

theorem NormLE.sub (hx : NormLE x a) (hy : NormLE y b) : NormLE (x - y) (a + b) := sub_eq_add_neg x y ▸ hx.add hy.neg

theorem NormLE.mul (hx : NormLE x a) (hy : NormLE y b) : NormLE (x * y) (a * b) := fun K => calc
  _ ≤ ∑ k ∈ range K, ∑ i ∈ range (k + 1), (‖coeff i x‖ * r ^ i) * (‖coeff (k - i) y‖ * r ^ (k - i)) := by
    refine sum_le_sum fun k _ => ?_
    rw [coeff_mul_range]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (r_pow_pos k).le).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (by rw [Finset.mem_range] at hi; omega)]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (r_pow_pos k).le
  _ ≤ ∑ i ∈ range K, (‖coeff i x‖ * r ^ i) * b := by
    rw [sum_range_diag_flip K fun i j => (‖coeff i x‖ * r ^ i) * (‖coeff j y‖ * r ^ j)]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hy _) (term_nonneg _ _)
  _ ≤ a * b := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hx K) hy.nonneg

theorem normLE_sum {α : Type} {s : Finset α} {f : α → R⟦X⟧} {w : α → ℝ} (h : ∀ i ∈ s, NormLE (f i) (w i)) :
    NormLE (∑ i ∈ s, f i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact normLE_zero le_rfl
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem normLE_monomial (z : R) (n : ℕ) : NormLE (C z * X ^ n) (‖z‖ * r ^ n) := fun K => by
  refine (partial_mono _ (Nat.le_add_right K (n + 1))).trans ?_
  rw [sum_eq_single_of_mem n (by rw [Finset.mem_range]; omega) fun k _ hk => by
    rw [coeff_C_mul_X_pow, ite_eq_right hk]; simp]
  rw [coeff_C_mul_X_pow, ite_eq_left rfl]

theorem normLE_C (z : R) : NormLE (C z) ‖z‖ := by simpa using normLE_monomial z 0

/-- A bound passes to a limit that is taken coefficient by coefficient. -/
theorem normLE_of_approx (h : ∀ n, ∃ y, X ^ n ∣ x - y ∧ NormLE y a) : NormLE x a := fun K => by
  obtain ⟨y, hy, hb⟩ := h K
  exact (sum_congr rfl fun k hk => by rw [coeff_congr hy (Finset.mem_range.1 hk)]).trans_le (hb K)

theorem NormLE.unshift {n : ℕ} (h : NormLE (X ^ n * x) a) : NormLE x (a / r ^ n) := fun K => by
  rw [le_div_iff₀ (r_pow_pos n), sum_mul]
  refine le_trans ?_ (h (n + K))
  rw [sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => term_nonneg _ _) (sum_le_sum fun k _ => ?_)
  rw [add_comm n k, coeff_X_pow_mul, pow_add, mul_assoc]

/-- The tails of a series of finite norm tend to 0. -/
theorem NormLE.tail (h : NormLE x a) (hε : 0 < ε) : ∀ᶠ K in atTop, NormLE (x - truncate K x) ε := by
  obtain ⟨s, small⟩ := (summable_of_sum_range_le (fun _ => term_nonneg _ _) h).vanishing (Iic_mem_nhds hε)
  filter_upwards [s.eventually_all.2 fun k _ => eventually_gt_atTop k] with K beyond K'
  refine le_of_eq_of_le ?_ (small {k ∈ range K' | ¬ k < K} (disjoint_right.2 fun k hk => by simp [beyond k hk]))
  rw [sum_filter]
  exact sum_congr rfl fun k _ => by rw [coeff_sub_truncate]; split_ifs <;> simp

variable [NormOneClass R]

theorem normLE_X_pow (n : ℕ) : NormLE (X ^ n : R⟦X⟧) (r ^ n) := by simpa using normLE_monomial (1 : R) n

theorem normLE_one : NormLE (1 : R⟦X⟧) 1 := by simpa using normLE_X_pow (R := R) 0

theorem normLE_X : NormLE (X : R⟦X⟧) r := by simpa using normLE_X_pow (R := R) 1

theorem NormLE.pow (h : NormLE x a) (n : ℕ) : NormLE (x ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using normLE_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem NormLE.geomSeries (h : NormLE x a) (hx : constantCoeff x = 0) (ha : a < 1) :
    NormLE (geomSeries x) (1 / (1 - a)) :=
  normLE_of_approx fun n => ⟨_, dvd_geomSeries_sub hx n, (normLE_sum fun i _ => h.pow i).mono (by
    rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg h.nonneg n])⟩

/-! ## The ring 𝒪, and convergence in it -/

/-- The ring 𝒪 of series of finite norm. -/
def 𝒪 : Subring R⟦X⟧ where
  carrier := {x | ∃ a, NormLE x a}
  zero_mem' := ⟨0, normLE_zero le_rfl⟩
  one_mem' := ⟨1, normLE_one⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.add h'⟩
  neg_mem' := fun ⟨_, h⟩ => ⟨_, h.neg⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩

theorem NormLE.mem (h : NormLE x a) : x ∈ 𝒪 := ⟨a, h⟩

theorem X_mem_𝒪 : (X : R⟦X⟧) ∈ 𝒪 := normLE_X.mem

theorem C_mem_𝒪 (z : R) : C z ∈ 𝒪 := (normLE_C z).mem

/-- With `Filter.eventually_all` this gives one bound for finitely many series. -/
theorem eventually_normLE (h : x ∈ 𝒪) : ∀ᶠ a in atTop, NormLE x a := by
  obtain ⟨a, ha⟩ := h
  exact (eventually_ge_atTop a).mono fun _ => ha.mono

/-- `f` tends in norm to a limit `x` of finite norm. -/
structure Converges {α : Type} (l : Filter α) (f : α → R⟦X⟧) (x : R⟦X⟧) : Prop where
  mem : x ∈ 𝒪
  near : ∀ ε, 0 < ε → ∀ᶠ n in l, NormLE (f n - x) ε

variable {α : Type} {l : Filter α} {f g : α → R⟦X⟧}

theorem converges_const (h : x ∈ 𝒪) : Converges l (fun _ => x) x :=
  ⟨h, fun ε hε => Eventually.of_forall fun _ => by rw [sub_self]; exact normLE_zero hε.le⟩

theorem Converges.normLE (hf : Converges l f x) (hx : NormLE x a) (hab : a < b) : ∀ᶠ n in l, NormLE (f n) b :=
  (hf.near (b - a) (by linarith)).mono fun n h => (h.add hx).cast (by ring) (by linarith)

theorem Converges.neg (hf : Converges l f x) : Converges l (fun n => -f n) (-x) :=
  ⟨neg_mem hf.mem, fun ε hε => (hf.near ε hε).mono fun n h => h.neg.cast (by ring) le_rfl⟩

theorem Converges.add (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n + g n) (x + y) :=
  ⟨add_mem hf.mem hg.mem, fun ε hε => ((hf.near _ (half_pos hε)).and (hg.near _ (half_pos hε))).mono
    fun n h => (h.1.add h.2).cast (by ring) (by linarith)⟩

theorem Converges.sub (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n - g n) (x - y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Converges.mul (hf : Converges l f x) (hg : Converges l g y) : Converges l (fun n => f n * g n) (x * y) := by
  refine ⟨mul_mem hf.mem hg.mem, fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := hf.mem
  obtain ⟨b, hb⟩ := hg.mem
  have hp : 0 < a + 1 + b := by linarith [ha.nonneg, hb.nonneg]
  filter_upwards [hf.near _ (div_pos hε hp), hg.near _ (div_pos hε hp), hf.normLE ha (lt_add_one a)] with n h1 h2 h3
  exact ((h3.mul h2).add (hb.mul h1)).cast (by ring) (by rw [← add_mul, mul_div_cancel₀ _ hp.ne'])

theorem converges_sum {β : Type} {s : Finset β} {f : α → β → R⟦X⟧} {x : β → R⟦X⟧}
    (h : ∀ i ∈ s, Converges l (f · i) (x i)) : Converges l (fun n => ∑ i ∈ s, f n i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact converges_const (zero_mem _)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem converges_prod {β : Type} {s : Finset β} {f : α → β → R⟦X⟧} {x : β → R⟦X⟧}
    (h : ∀ i ∈ s, Converges l (f · i) (x i)) : Converges l (fun n => ∏ i ∈ s, f n i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact converges_const (one_mem _)
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

theorem Converges.comp {β : Type} {l' : Filter β} {u : β → α} (hf : Converges l f x) (hu : Tendsto u l' l) :
    Converges l' (fun n => f (u n)) x := ⟨hf.mem, fun ε hε => hu.eventually (hf.near ε hε)⟩

theorem converges_truncate (h : x ∈ 𝒪) : Converges atTop (fun K => truncate K x) x :=
  ⟨h, fun _ hε => (h.choose_spec.tail hε).mono fun _ h => h.neg.cast (by ring) le_rfl⟩

theorem converges_X_pow : Converges atTop (fun n : ℕ => (X ^ n : R⟦X⟧)) 0 :=
  ⟨zero_mem _, fun _ hε => (r_pow_small hε).mono fun n h => (normLE_X_pow n).cast (sub_zero _) h.le⟩

end normed

/-! ## Integer coefficients -/

variable {x y : Series} {a b : ℝ}

omit [Radius] in
theorem norm_coeff (h : 0 ≤ x) (k : ℕ) : ‖coeff k x‖ = ((coeff k x : ℤ) : ℝ) := by
  rw [Int.norm_eq_abs, abs_of_nonneg (by exact_mod_cast coeff_nonneg h k)]

theorem NormLE.of_le (h : NormLE y a) (hx : 0 ≤ x) (hxy : x ≤ y) : NormLE x a :=
  h.of_norm_le fun k => by rw [norm_coeff hx, norm_coeff (hx.trans hxy)]; exact_mod_cast hxy k

theorem mem_𝒪_of_le (h : y ∈ 𝒪) (hx : 0 ≤ x) (hxy : x ≤ y) : x ∈ 𝒪 := (h.choose_spec.of_le hx hxy).mem

theorem mem_𝒪_of_polys (h : x ∈ polys) : x ∈ 𝒪 :=
  polys_induction (p := (· ∈ 𝒪)) (zero_mem _) (fun _ a k _ h => add_mem h (normLE_monomial a k).mem) h

/-- A small integer series has high order. This is (6.3) in the paper. -/
theorem NormLE.dvd {n : ℕ} (h : NormLE x a) (ha : a < r ^ n) : X ^ (n + 1) ∣ x := X_pow_dvd_iff.2 fun k hk => by
  by_contra hne
  have h1 : (1 : ℝ) ≤ ‖coeff k x‖ := by rw [Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hne
  nlinarith [h.term k, r_pow_anti (Nat.le_of_lt_succ hk), r_pow_pos k]

theorem NormLE.const (h : NormLE x a) (ha : a < 1) : constantCoeff x = 0 :=
  const_of_dvd (h.dvd (n := 0) (by simpa using ha)) le_rfl

theorem Converges.dvd {α : Type} {l : Filter α} {f : α → Series} (h : Converges l f x) (k : ℕ) :
    ∀ᶠ n in l, X ^ k ∣ f n - x :=
  (h.near _ (half_pos (r_pow_pos k))).mono fun _ h =>
    (pow_dvd_pow X k.le_succ).trans (h.dvd (half_lt_self (r_pow_pos k)))

/-- A bound on the positive coefficients only: x_k r^k ≤ a for all k. -/
def PositivePartLE (x : Series) (a : ℝ) : Prop := ∀ k, ((coeff k x : ℤ) : ℝ) * r ^ k ≤ a

theorem PositivePartLE.mono (h : PositivePartLE x a) (hab : a ≤ b) : PositivePartLE x b := fun k => (h k).trans hab

theorem PositivePartLE.of_le (h : PositivePartLE y a) (hxy : x ≤ y) : PositivePartLE x a := fun k =>
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hxy k) (r_pow_pos k).le).trans (h k)

theorem PositivePartLE.add (hx : PositivePartLE x a) (hy : PositivePartLE y b) :
    PositivePartLE (x + y) (a + b) := fun k => by
  rw [map_add, Int.cast_add, add_mul]; exact add_le_add (hx k) (hy k)

theorem NormLE.positivePart (h : NormLE x a) : PositivePartLE x a := fun k =>
  (mul_le_mul_of_nonneg_right (by rw [Int.norm_eq_abs]; exact le_abs_self _) (r_pow_pos k).le).trans (h.term k)

theorem positivePart_of_nonpos (h : x ≤ 0) (ha : 0 ≤ a) : PositivePartLE x a := (normLE_zero ha).positivePart.of_le h

end
end ShiftConjugacy
