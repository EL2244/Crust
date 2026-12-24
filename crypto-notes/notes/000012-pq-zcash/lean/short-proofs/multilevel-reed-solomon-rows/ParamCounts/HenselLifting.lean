import ParamCounts.FamilyDefinitions
/-! Lifting, first half: functions given by polynomials of bounded degree, and the lifting recursion. -/
open Finset Polynomial
open scoped Classical
namespace SeedParamCount
variable {K σ ι : Type} [Field K] {P : ι → σ → K} {s t : ℕ} {f g : ι → K}

/-- On the points `P i` the function `f` is a polynomial of degree at most `s`. -/
def Pol (P : ι → σ → K) (s : ℕ) (f : ι → K) : Prop :=
  ∃ q : MvPolynomial σ K, q.totalDegree ≤ s ∧ ∀ i, f i = MvPolynomial.eval (P i) q

lemma Pol.mono (h : Pol P s f) (hs : s ≤ t) (e : ∀ i, g i = f i) : Pol P t g :=
  let ⟨q, a, b⟩ := h
  ⟨q, a.trans hs, fun i => (e i).trans (b i)⟩

lemma Pol.const (c : K) (e : ∀ i, f i = c) : Pol P s f :=
  ⟨MvPolynomial.C c, by simp, by simpa using e⟩

lemma Pol.add (hf : Pol P s f) (hg : Pol P s g) : Pol P s fun i => f i + g i :=
  let ⟨p, a, b⟩ := hf
  let ⟨q, c, d⟩ := hg
  ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le a c), fun i => by simp [b, d]⟩

lemma Pol.mul (hf : Pol P s f) (hg : Pol P t g) : Pol P (s + t) fun i => f i * g i :=
  let ⟨p, a, b⟩ := hf
  let ⟨q, c, d⟩ := hg
  ⟨p * q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add a c), fun i => by simp [b, d]⟩

lemma Pol.smul (hf : Pol P s f) (c : K) : Pol P s fun i => f i * c :=
  hf.mul (t := 0) (.const c fun _ => rfl)

lemma Pol.sub (hf : Pol P s f) (hg : Pol P s g) : Pol P s fun i => f i - g i :=
  (hf.add (hg.smul (-1))).mono le_rfl fun i => by ring

lemma Pol.pow (hf : Pol P s f) : ∀ n, Pol P (n * s) fun i => f i ^ n
  | 0 => .const 1 fun i => pow_zero _
  | n + 1 => ((hf.pow n).mul hf).mono (by rw [add_mul, one_mul]) fun i => pow_succ _ _

lemma Pol.sum {α : Type} (T : Finset α) {f : α → ι → K} (h : ∀ a ∈ T, Pol P s (f a)) :
    Pol P s fun i => ∑ a ∈ T, f a i := by
  induction T using Finset.induction_on with
  | empty => exact .const 0 fun i => sum_empty
  | insert a T ha ih =>
    exact ((h a (mem_insert_self _ _)).add (ih fun b hb => h b (mem_insert_of_mem hb))).mono le_rfl
      fun i => sum_insert ha

variable {m : ℕ} {η : ι → K}

lemma Pol.raise (hη : Pol P m η) (h : Pol P (s * m) fun i => η i ^ s * f i) (hs : s ≤ t) :
    Pol P (t * m) fun i => η i ^ t * f i := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
  exact (h.mul (hη.pow u)).mono (by rw [add_mul]) fun i => by ring

lemma pow_step {h : ι → K[X]} (h0 : ∀ i, (h i).coeff 0 = 0) {j v : ℕ}
    (H : ∀ u w, u + w = v → j ≤ u → 1 ≤ w →
      (Pol P ((2 * u - j) * m) fun i => η i ^ (2 * u - j) * (h i ^ j).coeff u) ∧
        Pol P ((2 * w - 1) * m) fun i => η i ^ (2 * w - 1) * (h i).coeff w) :
    Pol P ((2 * v - (j + 1)) * m) fun i => η i ^ (2 * v - (j + 1)) * (h i ^ (j + 1)).coeff v := by
  refine (Pol.sum (antidiagonal v) (f := fun a i => η i ^ (2 * v - (j + 1)) *
    ((h i ^ j).coeff a.1 * (h i).coeff a.2)) fun a ha => ?_).mono le_rfl fun i => by
      rw [pow_succ (h i), coeff_mul, mul_sum]
  have e := mem_antidiagonal.1 ha
  by_cases h1 : j ≤ a.1
  · by_cases h2 : 1 ≤ a.2
    · obtain ⟨x, y⟩ := H _ _ e h1 h2
      have : 2 * v - (j + 1) = 2 * a.1 - j + (2 * a.2 - 1) := by omega
      exact (x.mul y).mono (by rw [this, add_mul]) fun i => by rw [this]; ring
    · exact .const 0 fun i => by simp [show a.2 = 0 by omega, h0]
  · exact .const 0 fun i => by
      rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 (h0 i)) j) _ (not_le.1 h1)]; simp

/-- The lifting recursion for a root `h` with `h(0) = 0`; `η` is the coefficient of `Z`. -/
lemma hensel {d : ℕ} {c : ι → ℕ → K[X]} {h : ι → K[X]}
    (hc : ∀ j u, Pol P m fun i => (c i j).coeff u) (hη : ∀ i, η i = (c i 1).coeff 0)
    (h0 : ∀ i, (h i).coeff 0 = 0) (hr : ∀ i, ∑ j ∈ range d, c i j * h i ^ j = 0) (hd : 1 < d) (l : ℕ) :
    Pol P ((2 * l - 1) * m) fun i => η i ^ (2 * l - 1) * (h i).coeff l := by
  have hη' : Pol P m η := (hc 1 0).mono le_rfl hη
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    obtain rfl | hl := l.eq_zero_or_pos
    · exact .const 0 fun i => by simp [h0]
    have pw : ∀ j, ∀ v < l, Pol P ((2 * v - j) * m) fun i => η i ^ (2 * v - j) * (h i ^ j).coeff v := by
      intro j
      induction j with
      | zero => exact fun v _ => ((hη'.pow _).smul ((1 : K[X]).coeff v)).mono le_rfl fun i => by simp
      | succ j hj => exact fun v hv => pow_step h0 fun u w e _ _ => ⟨hj u (by omega), ih w (by omega)⟩
    let c' : ι → ℕ → K[X] := fun i j => (if j = 1 then C (η i) else 0) - c i j
    have hc' : ∀ j u, Pol P m fun i => (c' i j).coeff u := fun j u =>
      ((hη'.smul (if j = 1 ∧ u = 0 then 1 else 0)).sub (hc j u)).mono le_rfl fun i => by
        by_cases a : j = 1 <;> by_cases b : u = 0 <;> simp [c', a, b, coeff_C]
    have e : ∀ i, C (η i) * h i = ∑ j ∈ range d, c' i j * h i ^ j := fun i => by
      simp [c', sub_mul, hr, hd]
    refine (Pol.sum (range d) (f := fun j i => ∑ a ∈ antidiagonal l,
      (c' i j).coeff a.1 * (η i ^ (2 * l - 2) * (h i ^ j).coeff a.2)) fun j _ =>
        Pol.sum _ fun a ha => ?_).mono le_rfl fun i => ?_
    · have e := mem_antidiagonal.1 ha
      have q : m + (2 * l - 2) * m ≤ (2 * l - 1) * m := by
        rw [show 2 * l - 1 = 1 + (2 * l - 2) by omega, add_mul, one_mul]
      by_cases h2 : a.2 < l
      · exact ((hc' _ _).mul (hη'.raise (pw j _ h2) (by omega))).mono q fun _ => rfl
      obtain rfl : a.2 = l := by omega
      match j with
      | 0 => exact .const 0 fun i => by simp [coeff_one, hl.ne']
      | 1 => exact .const 0 fun i => by simp [c', show a.1 = 0 by omega, hη]
      | j + 2 => exact ((hc' _ _).mul (hη'.raise (pow_step h0 fun u w e _ _ =>
          ⟨pw (j + 1) u (by omega), ih w (by omega)⟩) (by omega))).mono q fun _ => rfl
    · have := congrArg (coeff · l) (e i)
      simp only [coeff_C_mul, finsetSum_coeff] at this
      rw [show 2 * l - 1 = 2 * l - 2 + 1 by omega, pow_succ, mul_assoc, this, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [coeff_mul, mul_sum]
      exact sum_congr rfl fun a _ => by ring

/-- From a root of multiplicity `ϖ (μ + 1)` to a simple one. -/
lemma simple {G V : K[X][X]} {h h' : K[X]} {ϖ μ d : ℕ} (hϖ : ϖ ≠ 0)
    (e1 : (X - C h) ^ ϖ = X ^ ϖ - C (expand K ϖ h')) (hG : G = (X - C h) ^ (ϖ * (μ + 1)) * V)
    (hd : G.natDegree < d) (h0 : h'.coeff 0 = 0) :
    ∑ j ∈ range d, contract ϖ ((hasseDeriv μ (contract ϖ G)).coeff j) * h' ^ j = 0 ∧
      (contract ϖ ((hasseDeriv μ (contract ϖ G)).coeff 1)).coeff 0 = (μ + 1 : ℕ) * (V.coeff 0).coeff 0 := by
  have e : contract ϖ G = contract ϖ V * (X - C (expand K ϖ h')) ^ (μ + 1) := by
    rw [← contract_mul_expand hϖ, hG, pow_mul, e1, mul_comm]
    simp
  have hd' : (hasseDeriv μ (contract ϖ G)).natDegree < d :=
    ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (natDegree_le_iff_coeff_eq_zero.2
      fun n hn => by
        rw [coeff_contract hϖ]
        exact coeff_eq_zero_of_natDegree_lt (hn.trans_le (Nat.le_mul_of_pos_right _ hϖ.bot_lt))))).trans_lt hd
  constructor
  · have z : (hasseDeriv μ (contract ϖ G)).eval (expand K ϖ h') = 0 := by
      rw [← taylor_coeff, e, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
        coeff_mul_X_pow']
      simp
    rw [eval_eq_sum_range' hd'] at z
    ext n
    have := congrArg (coeff · (n * ϖ)) z
    simp only [finsetSum_coeff, coeff_zero] at this ⊢
    rw [← this]
    exact sum_congr rfl fun j _ => by rw [← map_pow, ← coeff_contract hϖ, contract_mul_expand hϖ]
  · have := congrArg (fun q => (q.map constantCoeff).coeff (0 + (μ + 1))) e
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
      constantCoeff_apply, coeff_expand hϖ.bot_lt, dvd_zero, ite_true, Nat.zero_div, h0, C_0, sub_zero,
      coeff_mul_X_pow, coeff_map, coeff_contract hϖ V, zero_mul] at this
    rw [coeff_contract hϖ, zero_mul, hasseDeriv_coeff, ← this, add_comm 1 μ, Nat.choose_succ_self_right,
      ← C_eq_natCast, coeff_C_mul, zero_add]

lemma taylor_sum {S : Type} [CommRing S] (r : S) {f : S[X]} {n : ℕ} (hn : f.natDegree < n) (v : ℕ) :
    (taylor r f).coeff v = ∑ j ∈ range n, f.coeff j * (r ^ (j - v) * j.choose v) := by
  conv_lhs => rw [f.as_sum_range' n hn]
  simp [coeff_X_add_C_pow]

end SeedParamCount
