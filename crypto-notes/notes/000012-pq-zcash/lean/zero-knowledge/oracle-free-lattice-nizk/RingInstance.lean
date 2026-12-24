import ExtractionRelation
/-! The hypotheses of `ext` at the prototype's ring, field, base and bounds. -/
set_option linter.unusedSectionVars false
namespace RingExtraction
open Finset
section
variable {R d κ ι ρ : Type} [CommRing R] [Fintype d] [Fintype κ] [Fintype ι] (bs : Module.Basis d ℤ R)
theorem co_sum (x : ι → R) (k : d) : co bs (∑ i, x i) k = ∑ i, co bs (x i) k := by simp [co]
/-- Digits with coefficients at most b act with norm at most √l d b. -/
theorem gop_of_digits (cs : ∀ x y k, |co bs (x * y) k| ≤ √(n2 bs x) * √(n2 bs y)) (g e : ι → R) (b : ℝ) (b0 : 0 ≤ b)
    (hg : ∀ i k, |co bs (g i) k| ≤ b) :
    √(n2 bs (∑ i, g i * e i)) ≤ √(Fintype.card ι) * Fintype.card d * b * √(∑ i, n2 bs (e i)) := by
  have S : 0 ≤ ∑ i, n2 bs (e i) := sum_nonneg fun _ _ => n2_nn bs _
  have a : ∀ i, n2 bs (g i) ≤ Fintype.card d * b ^ 2 := fun i =>
    (sum_le_sum fun k _ => sq_le_sq' (abs_le.1 (hg i k)).1 (abs_le.1 (hg i k)).2).trans (by simp)
  have c : ∀ k, co bs (∑ i, g i * e i) k ^ 2 ≤ Fintype.card ι * (Fintype.card d * b ^ 2) * ∑ i, n2 bs (e i) := fun k => by
    rw [← sq_abs, co_sum]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => cs _ _ k)) 2).trans
      ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp only [Real.sq_sqrt (n2_nn bs _)]
    exact mul_le_mul_of_nonneg_right ((sum_le_sum fun i _ => a i).trans (by simp)) S
  refine Real.sqrt_le_iff.2 ⟨by positivity, (sum_le_sum fun k _ => c k).trans (le_of_eq ?_)⟩
  simp only [mul_pow, Real.sq_sqrt S, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) _), sum_const, card_univ, nsmul_eq_mul]; ring
/-- The linear rows, from an integer matrix on coefficients. -/
noncomputable def rows (Lt : ρ → κ → d → ℤ) : (κ → R) →ₗ[ℤ] ρ → ℤ where
  toFun x j := ∑ k, ∑ c, Lt j k c * bs.repr (x k) c
  map_add' x y := by ext j; simp [mul_add, sum_add_distrib]
  map_smul' z x := by ext j; simp [mul_sum, mul_left_comm, -zsmul_eq_mul]
theorem rows_le (Lt : ρ → κ → d → ℤ) (Lo : ℝ) (L0 : 0 ≤ Lo) (h : ∀ j, ∑ k, ∑ c, (Lt j k c : ℝ) ^ 2 ≤ Lo ^ 2) (x j) :
    |(rows bs Lt x j : ℝ)| ≤ Lo * √(∑ k, n2 bs (x k)) := by
  have S : 0 ≤ ∑ k, n2 bs (x k) := sum_nonneg fun _ _ => n2_nn bs _
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  have := sum_mul_sq_le_sq_mul_sq univ (fun z : κ × d => (Lt j z.1 z.2 : ℝ)) fun z => co bs (x z.1) z.2
  simp only [Fintype.sum_prod_type] at this
  rw [mul_pow, Real.sq_sqrt S]
  refine le_trans (le_of_eq ?_) (this.trans (mul_le_mul_of_nonneg_right (h j) S))
  simp [rows, co]
theorem rows_mod {p : ℕ} {μ : Type} [Fintype μ] (sl : μ → R →+* ZMod p) (L : ρ → κ → μ → ZMod p) (Lt : ρ → κ → d → ℤ)
    (h : ∀ j k c, (Lt j k c : ZMod p) = ∑ m, L j k m * sl m (bs c)) (x j) :
    (rows bs Lt x j : ZMod p) = ∑ k, ∑ m, L j k m * sl m (x k) := by
  simp only [rows, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul, h]
  refine sum_congr rfl fun k _ => ?_
  simp only [sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  conv_rhs => rw [← bs.sum_repr (x k)]
  simp [mul_sum, mul_comm, mul_left_comm, mul_assoc]
theorem digits (b : ℤ) (b0 : 0 < b) (l : ℕ) (z : ℤ) (h : |z| ≤ b * (2 * b) ^ l) :
    ∃ g : Fin (l + 1) → ℤ, (∀ i, |g i| ≤ b) ∧ z = ∑ i, g i * (2 * b) ^ i.1 := by
  induction l generalizing z with
  | zero => exact ⟨fun _ => z, fun _ => by simpa using h, by simp⟩
  | succ l ih =>
    have e := Int.emod_add_mul_ediv (z + b) (2 * b)
    have r0 := Int.emod_nonneg (z + b) (by omega : 2 * b ≠ 0)
    have r1 := Int.emod_lt_of_pos (z + b) (by omega : 0 < 2 * b)
    obtain ⟨g, hg, hz⟩ := ih ((z + b) / (2 * b)) (by
      rw [pow_succ] at h
      have := abs_le.1 h
      rw [abs_le]; constructor <;> by_contra c <;> nlinarith)
    refine ⟨Fin.cons ((z + b) % (2 * b) - b) g, fun i => Fin.cases (by simp [abs_le]; omega) (by simpa using hg) i, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ, ← mul_assoc, ← sum_mul, Fin.val_zero, pow_zero]
    simp only [mul_assoc] at hz ⊢
    rw [← hz]; linarith
/-- For 0 < q ≤ 2^149, every ring element has five digits in base 2^30 modulo q, with coefficients at most 2^29. -/
theorem ring_digits (q : ℤ) (q0 : 0 < q) (hq : q ≤ 2 ^ 149) (x : R) :
    ∃ g : Fin 5 → R, (∀ i k, |co bs (g i) k| ≤ 2 ^ 29) ∧ (q : R) ∣ x - ∑ i, g i * (2 ^ 30) ^ i.1 := by
  choose g hg hz using fun k => digits (2 ^ 29) (by norm_num) 4 (bs.repr x k % q) (by
    rw [abs_of_nonneg (Int.emod_nonneg _ q0.ne')]; have := Int.emod_lt_of_pos (bs.repr x k) q0; omega)
  refine ⟨fun i => bs.equivFun.symm fun k => g k i, fun i k => ?_, bs.equivFun.symm fun k => bs.repr x k / q, ?_⟩
  · have : bs.repr (bs.equivFun.symm fun k => g k i) k = g k i := by rw [← bs.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [co, this]; exact_mod_cast hg k i
  · have s : ∀ (i : ℕ) (y : R), y * (2 ^ 30) ^ i = ((2 * 2 ^ 29 : ℤ) ^ i) • y := fun i y => by
      rw [zsmul_eq_mul, mul_comm]; norm_num
    simp only [s]
    rw [← zsmul_eq_mul]
    refine bs.equivFun.injective (funext fun k => ?_)
    simp only [map_sub, map_sum, map_zsmul, LinearEquiv.apply_symm_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, bs.equivFun_apply x]
    have := Int.emod_add_mul_ediv (bs.repr x k) q
    rw [hz k] at this
    simp only [mul_comm (g k _)] at this
    linarith
end

theorem odd_root {F : Type} [CommRing F] (n : ℕ) (z : F) (h : z ^ (n + 1) = -1) (m : ℕ) :
    Polynomial.eval₂ (Int.castRingHom F) (z ^ (2 * m + 1)) (Polynomial.X ^ (n + 1) + 1) = 0 := by
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
  rw [← pow_mul, mul_comm, pow_mul, h, Odd.neg_one_pow ⟨_, rfl⟩, neg_add_cancel]
instance : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
/-- Evaluation at the odd powers of 81, the roots of X^8192 + 1 modulo 65537. -/
noncomputable def slot (m : Fin 8192) : Rd 8191 →+* ZMod 65537 :=
  AdjoinRoot.lift (Int.castRingHom _) (81 ^ (2 * m.1 + 1)) (odd_root 8191 81 (by reduce_mod_char) m.1)

/-- For d = 8192, p = 65537, five digits in base 2^30, q ≥ 2^148 and bounds above those of all four sizes, `Cond` holds
for every string, ciphertext and relation whose rows have norm at most 2^38. Such digits exist by `ring_digits`. -/
theorem cond_at_prototype {κ σ ρ : Type} [Fintype κ] [Fintype σ] [Fintype ρ] (q ip : ℤ) (q1 : 2 ^ 148 ≤ q)
    (hp : q ∣ (65537 : ℕ) * ip - 1) (a t : κ → Rd 8191) (h f1 f2 : Fin 5 → Rd 8191) (wa wb wc : σ → κ)
    (L : ρ → κ → Fin 8192 → ZMod 65537) (Lt : ρ → κ → Fin (pb 8191).dim → ℤ)
    (hL : ∀ j k c, (Lt j k c : ZMod 65537) = ∑ m, L j k m * slot m ((pb 8191).basis c))
    (hn : ∀ j, ∑ k, ∑ c, (Lt j k c : ℝ) ^ 2 ≤ (2 ^ 38) ^ 2) (τ : ρ → ℤ) (hτ : ∀ j, |(τ j : ℝ)| ≤ (65537 : ℕ))
    (g : σ → Fin 5 → Rd 8191) (hg : ∀ r i k, |co (pb 8191).basis (g r i) k| ≤ 2 ^ 29)
    (hd : ∀ r, (q : Rd 8191) ∣ a (wa r) * a (wb r) - ∑ i, g r i * (2 ^ 30) ^ i.1) :
    Cond (pb 8191).basis ⟨ip, a, t, h, fun i => (2 ^ 30) ^ i.1, f1, f2, g, wa, wb, wc, rows (pb 8191).basis Lt, τ⟩
      65537 q slot L 42598 (2 ^ 41) (2 ^ 68) (2 ^ 46) (2 ^ 113) (2 ^ 104) (√5 * 8192 * 2 ^ 29) (2 ^ 38) := by
  have q' : (2 : ℝ) ^ 148 ≤ q := by exact_mod_cast q1
  have s5 : √5 ≤ (3 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨cs_neg 8191, hp, hd, fun r e => ?_, rows_le _ Lt _ (by positivity) hn, rows_mod _ slot L Lt hL, hτ,
    by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity, by norm_num, ?_, ?_⟩
  · simpa [pb_dim] using gop_of_digits _ (cs_neg 8191) (g r) e (2 ^ 29) (by positivity) (hg r)
  · push_cast; linarith
  · push_cast; linarith

theorem n2_int (z : ℤ) : n2 (pb 8191).basis (z : Rd 8191) = z ^ 2 := by
  have d : 0 < (pb 8191).dim := by rw [pb_dim]; norm_num
  have e : (z : Rd 8191) = z * (pb 8191).basis ⟨0, d⟩ := by simp
  rw [e, n2]
  simp only [co_int]
  rw [sum_eq_single ⟨0, d⟩ (fun k _ h => by simp [co, -PowerBasis.coe_basis, Finsupp.single_apply, h.symm]) (by simp)]
  simp [co, -PowerBasis.coe_basis]
/-- All hypotheses of `ext` hold together at q = 2^148 + 1, for one triple on three wires, any string and any linear row:
the ciphertexts encrypt 2, 3 and 6 under s = s' = 1 with unit noise. -/
theorem ext_instance (a : Fin 3 → Rd 8191) (h : Fin 5 → Rd 8191) (L : Unit → Fin 3 → Fin 8192 → ZMod 65537) :
    ∃ (P : Pub (Rd 8191) (Fin 3) (Fin 5) Unit Unit) (ek : Unit → ℤ),
      let q : ℤ := 2 ^ 148 + 1
      let bs := (pb 8191).basis
      let φ : Fin 3 → Rd 8191 := fun k => (![2, 3, 6] k : ℤ)
      P.a = a ∧ P.h = h ∧ (P.wa (), P.wb (), P.wc ()) = (0, 1, 2) ∧
      Cond bs P 65537 q slot L 42598 (2 ^ 41) (2 ^ 68) (2 ^ 46) (2 ^ 113) (2 ^ 104) (√5 * 8192 * 2 ^ 29) (2 ^ 38) ∧
      (∀ k, (q : Rd 8191) ∣ (1 : ℕ) * P.t k - P.a k * 1 - φ k) ∧
      (∀ i, (q : Rd 8191) ∣ (1 : ℕ) * P.f1 i - (P.h i * 1 + P.Bg i * P.ip * 1) - 1) ∧
      (∀ i, (q : Rd 8191) ∣ (1 : ℕ) * P.f2 i - P.h i * 1 - 1) ∧
      (∀ r, (q : Rd 8191) ∣ (1 : ℕ) * P.us r - P.ps r 1 1 - 0) ∧
      (∀ j, q ∣ (1 : ℕ) * (P.ip * (P.LN P.t j - P.τ j)) - P.ip * P.LN (fun k => P.a k * 1) j - ek j) ∧
      (n2 bs 1 + n2 bs 1) / (2 ^ 41) ^ 2 + (∑ k, n2 bs (φ k)) / (2 ^ 68) ^ 2
        + (∑ _ : Fin 5, n2 bs 1 + ∑ _ : Fin 5, n2 bs 1) / (2 ^ 46) ^ 2 + (∑ _ : Unit, n2 bs 0) / (2 ^ 113) ^ 2
        + (∑ j, (ek j : ℝ) ^ 2) / (2 ^ 104) ^ 2 ≤ 1 := by
  obtain ⟨g, hg, hd⟩ := ring_digits (pb 8191).basis (2 ^ 148 + 1) (by norm_num) (by norm_num) (a 0 * a 1)
  let ip : ℤ := 166512593778015002984141088582187768936363897
  have hp : (2 ^ 148 + 1 : ℤ) ∣ (65537 : ℕ) * ip - 1 := by norm_num [ip]
  let φ : Fin 3 → Rd 8191 := fun k => (![2, 3, 6] k : ℤ)
  let Lt : Unit → Fin 3 → Fin (pb 8191).dim → ℤ := fun j k c => (∑ m, L j k m * slot m ((pb 8191).basis c)).val
  let v := rows (pb 8191).basis Lt φ ()
  have c := cond_at_prototype (σ := Unit) (2 ^ 148 + 1) ip (by norm_num) hp a (a + φ) h
    (fun i => h i + (2 ^ 30) ^ i.1 * ip + 1) (fun i => h i + 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) L Lt
    (fun j k c => (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)) (fun j => by
      have : ∀ x : ZMod 65537, ((x.val : ℤ) : ℝ) ^ 2 ≤ 65537 ^ 2 := fun x =>
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast x.val_lt.le) 2
      refine (sum_le_sum fun k _ => sum_le_sum fun c _ => this _).trans ?_
      simp only [sum_const, card_univ, Fintype.card_fin, pb_dim, nsmul_eq_mul]
      norm_num)
    (fun _ => v % 65537) (fun _ => by
      have : |v % 65537| ≤ 65537 := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast this) (fun _ => g) (fun _ => hg) fun _ => hd
  have n : ∑ k, n2 (pb 8191).basis (φ k) = 7 ^ 2 := by
    simp only [φ, n2_int, Fin.sum_univ_three]; norm_num
  refine ⟨_, fun _ => v / 65537, rfl, rfl, rfl, c, fun k => by simp [φ], fun i => by simp, fun i => by simp, fun r => ?_, fun j => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hd
    have s1 : ∑ i, g i * (h i + (2 ^ 30) ^ i.1 * ip + 1) = ∑ i, g i * (h i + 1) + ip * ∑ i, g i * (2 ^ 30) ^ i.1 := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    refine ⟨-(ip * z), ?_⟩
    have e0 : φ 0 = 2 := by simp [φ]
    have e1 : φ 1 = 3 := by simp [φ]
    have e2 : φ 2 = 6 := by simp [φ]
    simp only [Pub.us, Pub.ps, s1, Pi.add_apply, e0, e1, e2]
    linear_combination (-ip : Rd 8191) * hz
  · obtain ⟨z, hz⟩ := hp
    refine ⟨z * (v / 65537), ?_⟩
    have := Int.emod_add_mul_ediv v 65537
    simp only [mul_one, map_add, Pi.add_apply]
    push_cast at hz ⊢
    change _ * (_ * (_ + v - _)) - _ - _ = _
    linear_combination (v / 65537) * hz - ip * this
  · have l := c.Lop φ ()
    rw [n, Real.sqrt_sq (by norm_num)] at l
    have l : |v| ≤ 2 ^ 38 * 7 := by exact_mod_cast l
    have l : |v / 65537| ≤ 2 ^ 41 := by rw [abs_le] at l ⊢; omega
    have l : ((v / 65537 : ℤ) : ℝ) ^ 2 ≤ (2 ^ 41) ^ 2 := by exact_mod_cast sq_le_sq' (abs_le.1 l).1 (abs_le.1 l).2
    have o := n2_int 1
    have z := n2_int 0
    simp only [Int.cast_one, Int.cast_zero] at o z
    simp only [n, o, z, sum_const, card_univ, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
    have : ((v / 65537 : ℤ) : ℝ) ^ 2 / (2 ^ 104) ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    norm_num at this ⊢
    linarith
end RingExtraction
#print axioms RingExtraction.gop_of_digits
#print axioms RingExtraction.ring_digits
#print axioms RingExtraction.cond_at_prototype
#print axioms RingExtraction.ext_instance
