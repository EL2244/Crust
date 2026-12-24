import Mathlib
/-! Lazy sampling of a random oracle; moment tools. -/
open Finset BigOperators
namespace OracleChains
set_option linter.unusedSectionVars false

open Classical in
noncomputable def χ (p : Prop) : ℝ := if p then 1 else 0
lemma χ_nonneg (p) : 0 ≤ χ p := by unfold χ; split_ifs <;> norm_num
lemma χ_le_one (p) : χ p ≤ 1 := by unfold χ; split_ifs <;> norm_num
lemma χ_pos {p : Prop} (h : p) : χ p = 1 := if_pos h
lemma χ_neg {p : Prop} (h : ¬ p) : χ p = 0 := if_neg h
lemma χ_le {p : Prop} {a : ℝ} (h0 : 0 ≤ a) (h : p → 1 ≤ a) : χ p ≤ a := by
  by_cases hp : p
  · rw [χ_pos hp]; exact h hp
  · rwa [χ_neg hp]
lemma χ_mono {p q : Prop} (h : p → q) : χ p ≤ χ q := χ_le (χ_nonneg _) fun hp => (χ_pos (h hp)).ge
lemma χ_or {p q r : Prop} (h : p → q ∨ r) : χ p ≤ χ q + χ r :=
  χ_le (add_nonneg (χ_nonneg _) (χ_nonneg _)) fun hp => by
    rcases h hp with h | h <;> rw [χ_pos h] <;> simp [χ_nonneg]
lemma χ_ex {ι : Type} {p : Prop} (s : Finset ι) (q : ι → Prop) (h : p → ∃ i ∈ s, q i) :
    χ p ≤ ∑ i ∈ s, χ (q i) :=
  χ_le (sum_nonneg fun _ _ => χ_nonneg _) fun hp => by
    obtain ⟨i, hi, hq⟩ := h hp
    exact (χ_pos hq).ge.trans (single_le_sum (f := fun i => χ (q i)) (fun _ _ => χ_nonneg _) hi)

variable {S Y : Type} [Fintype Y] [Nonempty Y]
/-- probability over one uniform answer -/
noncomputable def Pr (p : Y → Prop) : ℝ := 𝔼 y, χ (p y)
lemma Pr_eq (p : Y → Prop) : Pr p = {y | p y}.ncard / Fintype.card Y := by
  classical
  rw [Pr, Fintype.expect_eq_sum_div_card, Set.ncard_eq_toFinset_card']
  simp [χ]
lemma Pr_mono {p q : Y → Prop} (h : ∀ y, p y → q y) : Pr p ≤ Pr q :=
  expect_le_expect fun y _ => χ_mono (h y)
lemma Pr_ex {ι : Type} {p : Y → Prop} (s : Finset ι) (q : ι → Y → Prop) (h : ∀ y, p y → ∃ i ∈ s, q i y)
    {π : ℝ} (hq : ∀ i ∈ s, Pr (q i) ≤ π) : Pr p ≤ s.card * π := by
  refine (expect_le_expect fun y _ => χ_ex s _ (h y)).trans ?_
  rw [expect_sum_comm]
  exact (sum_le_card_nsmul s _ π hq).trans_eq (by simp)
lemma Pr_false {p : Y → Prop} (h : ∀ y, ¬ p y) : Pr p = 0 := by simp [Pr, χ_neg (h _)]

variable (nx : S → Y → S)
noncomputable def T : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f s := 𝔼 y, f (nx s y)
  map_add' f g := by funext s; simp [expect_add_distrib]
  map_smul' c f := by funext s; simp [mul_expect]
/-- expectation of f after n steps from s -/
noncomputable def Ex (n : ℕ) (f : S → ℝ) (s : S) : ℝ := (T nx ^ n) f s
variable {nx}
lemma Ex_first (n f s) : Ex nx (n + 1) f s = 𝔼 y, Ex nx n f (nx s y) := by
  rw [Ex, pow_succ']; rfl
lemma Ex_last (n f s) : Ex nx (n + 1) f s = Ex nx n (fun s => 𝔼 y, f (nx s y)) s := by
  rw [Ex, pow_succ]; rfl
lemma Ex_mono (n) {f g : S → ℝ} (h : ∀ s, f s ≤ g s) (s) : Ex nx n f s ≤ Ex nx n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => rw [Ex_first, Ex_first]; exact expect_le_expect fun y _ => ih _
lemma Ex_add (n) (f g : S → ℝ) (s) : Ex nx n (fun s => f s + g s) s = Ex nx n f s + Ex nx n g s :=
  congrFun (map_add (T nx ^ n) f g) s
lemma Ex_mul (n) (c : ℝ) (f : S → ℝ) (s) : Ex nx n (fun s => c * f s) s = c * Ex nx n f s :=
  congrFun (map_smul (T nx ^ n) c f) s
lemma Ex_sum {ι : Type} (n) (t : Finset ι) (f : ι → S → ℝ) (s) :
    Ex nx n (fun s => ∑ i ∈ t, f i s) s = ∑ i ∈ t, Ex nx n (f i) s := by
  have := congrFun (map_sum (T nx ^ n) f t) s
  rw [Finset.sum_apply] at this
  exact Eq.trans (congrArg (fun g => (T nx ^ n) g s) (by funext s; simp)) this
lemma Ex_const (n) (c : ℝ) (s) : Ex nx n (fun _ => c) s = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Ex_last]; simpa using ih

lemma mart {Φ : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ s, 𝔼 y, Φ (nx s y) ≤ c * Φ s) (n s) :
    Ex nx n Φ s ≤ c ^ n * Φ s := by
  induction n with
  | zero => simp [Ex]
  | succ n ih =>
    rw [Ex_last, pow_succ', mul_assoc]
    exact (Ex_mono n h s).trans ((Ex_mul ..).trans_le (mul_le_mul_of_nonneg_left ih hc))

/-- factorial-moment tower -/
lemma tower (Φ : ℕ → S → ℝ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (J : ℕ) (s0 : S) (h0 : ∀ s, Φ 0 s ≤ 1)
    (h1 : ∀ j < J, Φ (j + 1) s0 ≤ 0)
    (h : ∀ j < J, ∀ s, 𝔼 y, Φ (j + 1) (nx s y) ≤ Φ (j + 1) s + c j * Φ j s) (n : ℕ) :
    ∀ j ≤ J, Ex nx n (Φ j) s0 ≤ n.choose j * ∏ i ∈ range j, c i := by
  have z : ∀ n, Ex nx n (Φ 0) s0 ≤ n.choose 0 * ∏ i ∈ range 0, c i := fun n => by
    simpa [Ex_const] using Ex_mono (nx := nx) n h0 s0
  induction n with
  | zero => rintro (_ | j) hj; exact z _; simpa [Ex] using h1 j hj
  | succ n ih =>
    rintro (_ | j) hj
    · exact z _
    rw [Ex_last]
    refine (Ex_mono n (h j hj) s0).trans ?_
    rw [Ex_add, Ex_mul, Nat.choose_succ_succ']
    refine (add_le_add (ih _ hj) (mul_le_mul_of_nonneg_left (ih j (by omega)) (hc j))).trans_eq ?_
    rw [prod_range_succ]; push_cast; ring

/-- an event entered with probability ≤ a + b·X per step, X a step counter -/
lemma enter {Φ X : S → ℝ} {a b : ℝ} (hb : 0 ≤ b) (s0 : S) (h0 : Φ s0 ≤ 0) (x0 : X s0 ≤ 0)
    (hX : ∀ s y, X (nx s y) ≤ X s + 1) (h : ∀ s, 𝔼 y, Φ (nx s y) ≤ Φ s + (a + b * X s)) (n : ℕ) :
    Ex nx n Φ s0 ≤ n * a + n.choose 2 * b := by
  have e : ∀ n : ℕ, Ex nx n X s0 ≤ n := fun n => by
    simpa using tower (nx := nx) (fun j => if j = 0 then 1 else X) (fun _ => 1) (by simp) 1 s0 (by simp)
      (by simpa) (by simpa using fun s => expect_le univ_nonempty fun y _ => hX s y) n 1 le_rfl
  induction n with
  | zero => simpa [Ex]
  | succ n ih =>
    rw [Ex_last]
    refine (Ex_mono n h s0).trans ?_
    rw [Ex_add, Ex_add, Ex_mul, Ex_const, Nat.choose_succ_succ' n 1]
    have := mul_le_mul_of_nonneg_left (e n) hb
    simp only [Nat.choose_one_right, one_add_one_eq_two]; push_cast; linarith

/-- jumps J ≤ K with mean ≤ pK: Pr[X > aK] ≤ (e r / a)^a for any r ≥ n p -/
lemma tail (Gd : S → Prop) (X : S → ℝ) {K p r : ℝ} {a n : ℕ} (hK : 0 ≤ K) (hp : 0 ≤ p) (hr : 0 < r)
    (hn : n * p ≤ r) (ha : r ≤ a) (s0 : S) (h0 : X s0 ≤ 0)
    (h : ∀ s, ∃ J : Y → ℝ, (∀ y, 0 ≤ J y ∧ J y ≤ K) ∧ 𝔼 y, J y ≤ p * K ∧
      ∀ y, Gd (nx s y) → Gd s ∧ X (nx s y) ≤ X s + J y) :
    Ex nx n (fun s => χ (Gd s ∧ a * K < X s)) s0 ≤ (Real.exp 1 * r / a) ^ a := by
  have a0 : (0 : ℝ) < a := hr.trans_le ha
  rcases hK.eq_or_lt with rfl | hK
  · refine (mart zero_le_one (fun s => ?_) n s0).trans ?_
    · obtain ⟨J, h1, -, h3⟩ := h s
      rw [one_mul]
      exact expect_le univ_nonempty fun y _ => χ_mono fun q =>
        ⟨(h3 y q.1).1, by linarith [(h3 y q.1).2, (h1 y).2, q.2]⟩
    · rw [χ_neg fun q => by linarith [q.2]]; simp only [mul_zero]; positivity
  set t := a / r with ht
  have t1 : 1 ≤ t := (one_le_div hr).2 ha
  have t0 : 0 < t := by linarith
  have m := mart (nx := nx) (Φ := fun s => χ (Gd s) * t ^ (X s / K)) (c := Real.exp (p * t))
    (Real.exp_pos _).le (fun s => by
      obtain ⟨J, h1, h2, h3⟩ := h s
      have w : 0 ≤ χ (Gd s) * t ^ (X s / K) := mul_nonneg (χ_nonneg _) (by positivity)
      have b : ∀ y, t ^ (J y / K) ≤ 1 + (t - 1) / K * J y := fun y => by
        have := rpow_one_add_le_one_add_mul_self (s := t - 1) (p := J y / K) (by linarith)
          (div_nonneg (h1 y).1 hK.le) ((div_le_one hK).2 (h1 y).2)
        rw [add_sub_cancel] at this
        exact this.trans_eq (by ring)
      calc _ ≤ 𝔼 y, χ (Gd s) * t ^ (X s / K) * (1 + (t - 1) / K * J y) := by
            refine expect_le_expect fun y _ => ?_
            refine le_trans ?_ (mul_le_mul_of_nonneg_left (b y) w)
            by_cases q : Gd (nx s y)
            · rw [χ_pos q, χ_pos (h3 y q).1, mul_assoc, ← Real.rpow_add t0, ← add_div]
              gcongr; exact (h3 y q).2
            · rw [χ_neg q, zero_mul]; positivity
        _ ≤ _ := by
            rw [← mul_expect, mul_comm, expect_add_distrib, ← mul_expect, Fintype.expect_const]
            refine mul_le_mul_of_nonneg_right (le_trans ?_ (Real.add_one_le_exp _)) w
            have := mul_le_mul_of_nonneg_left h2 (div_nonneg (sub_nonneg.2 t1) hK.le)
            rw [show (t - 1) / K * (p * K) = p * t - p by field_simp] at this
            linarith) n s0
  refine (Ex_mono n (g := fun s => (t ^ a)⁻¹ * (χ (Gd s) * t ^ (X s / K))) (fun s => ?_) s0).trans ?_
  · refine χ_le (by have := χ_nonneg (Gd s); positivity) fun q => ?_
    rw [χ_pos q.1, one_mul, ← div_eq_inv_mul, one_le_div (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le t1 ((le_div_iff₀ hK).2 q.2.le)
  rw [Ex_mul]
  have e1 : χ (Gd s0) * t ^ (X s0 / K) ≤ 1 := mul_le_one₀ (χ_le_one _) (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos t1 (div_nonpos_of_nonpos_of_nonneg h0 hK.le))
  have e2 : Real.exp (p * t) ^ n ≤ Real.exp 1 ^ a := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hn t0.le).trans_eq (by rw [ht]; field_simp)
  refine (mul_le_mul_of_nonneg_left (m.trans ((mul_le_of_le_one_right (by positivity) e1).trans e2))
    (by positivity)).trans_eq ?_
  rw [← inv_pow, ← mul_pow, ht]; congr 1; field_simp

/-! ### the random oracle -/
variable {In : Type}
open Classical in
/-- one step: A names the next query from the log; naming an old query means halting -/
noncomputable def step (A : List (In × Y) → In) (D : List (In × Y)) (y : Y) : List (In × Y) :=
  if ∃ y', (A D, y') ∈ D then D else (A D, y) :: D
/-- log after n steps against the function h -/
noncomputable def run (A : List (In × Y) → In) (h : In → Y) : ℕ → List (In × Y) → List (In × Y)
  | 0, D => D
  | n + 1, D => run A h n (step A D (h (A D)))

lemma run_congr (A : List (In × Y) → In) (h h' : In → Y) (n D)
    (e : ∀ z, (¬ ∃ y, (z, y) ∈ D) → h z = h' z) : run A h n D = run A h' n D := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    unfold run step
    split_ifs with q
    · exact ih D e
    · rw [e _ q]; exact ih _ fun z hz => e z fun ⟨y, hy⟩ => hz ⟨y, List.mem_cons_of_mem _ hy⟩

/-- **lazy sampling = uniformly random function** -/
theorem lazy [Fintype In] [DecidableEq In] (A : List (In × Y) → In) (f : List (In × Y) → ℝ) (n D) :
    𝔼 h : In → Y, f (run A h n D) = Ex (step A) n f D := by
  induction n generalizing D with
  | zero => simp [run, Ex]
  | succ n ih =>
    rw [Ex_first]
    simp only [← ih]
    have hi : Function.Involutive fun p : (In → Y) × Y => (Function.update p.1 (A D) p.2, p.1 (A D)) :=
      fun p => by simp
    have e := Fintype.expect_equiv hi.toPerm (fun p => f (run A p.1 n (step A D p.2)))
      (fun p => f (run A p.1 (n + 1) D)) fun p => by
        show _ = f (run A (Function.update p.1 (A D) p.2) (n + 1) D)
        rw [run, Function.update_self]
        refine congrArg f (run_congr _ _ _ _ _ fun z hz => (Function.update_of_ne ?_ _ _).symm)
        rintro rfl
        unfold step at hz
        split_ifs at hz with q
        · exact hz q
        · exact hz ⟨_, List.mem_cons_self⟩
    rw [← univ_product_univ, expect_product, expect_product, expect_comm] at e
    simpa using e.symm

#print axioms lazy
#print axioms tail
#print axioms enter
end OracleChains
