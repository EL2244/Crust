import Vrf.Lattice.Statement.Moves
import Vrf.Math.Ring
/-! # Coefficient forms: shifts, parts, strides and a layer of Fan -/
namespace Vrf.Lattice
open Finset

@[simp] theorem coef_apply (f : ℤ → ℤ) (a : R) (u : Fin 256) : coef f a u = f (a u) := rfl
@[simp] theorem at'_val (a : R) (u : Fin 256) : at' a u = a u := dif_pos u.2
theorem at'_of_lt (a : R) {n : ℕ} (h : n < 256) : at' a n = a ⟨n, h⟩ := dif_pos h
theorem at'_of_le (a : R) {n : ℕ} (h : 256 ≤ n) : at' a n = 0 := dif_neg (by omega)
@[simp] theorem at'_zero (n : ℕ) : at' 0 n = 0 := by unfold at'; split_ifs <;> rfl
theorem at'_add (a b : R) (n : ℕ) : at' (a + b) n = at' a n + at' b n := by unfold at'; split_ifs <;> rfl
theorem at'_sub (a b : R) (n : ℕ) : at' (a - b) n = at' a n - at' b n := by unfold at'; split_ifs <;> rfl
theorem at'_neg (a : R) (n : ℕ) : at' (-a) n = -at' a n := by unfold at'; split_ifs <;> rfl
theorem smul_apply' (m : ℤ) (a : R) (u : Fin 256) : (m • a) u = m * a u := by
  rw [zsmul_eq_mul, Vrf.Math.Ring.intCast_mul_apply]; rfl
theorem intCast_mul_apply (m : ℤ) (a : R) (u : Fin 256) : ((m : R) * a) u = m * a u := Vrf.Math.Ring.intCast_mul_apply m a u
theorem at'_intCast_mul (m : ℤ) (a : R) (n : ℕ) : at' ((m : R) * a) n = m * at' a n := by
  unfold at'; split_ifs; exacts [intCast_mul_apply .., (mul_zero _).symm]
theorem at'_smul (m : ℤ) (a : R) (n : ℕ) : at' (m • a) n = m * at' a n := by rw [zsmul_eq_mul, at'_intCast_mul]
theorem at'_coef {f : ℤ → ℤ} (h : f 0 = 0) (a : R) (n : ℕ) : at' (coef f a) n = f (at' a n) := by
  unfold at'; split_ifs; exacts [rfl, h.symm]
/-- What holds of 0 and of each coefficient holds of `at'`. -/
theorem at'_prop {p : ℤ → Prop} (h0 : p 0) {a : R} (h : ∀ u, p (a u)) (n : ℕ) : p (at' a n) := by
  unfold at'; split_ifs; exacts [h _, h0]
theorem coef_mul (m : ℤ) (a : R) : coef (m * ·) a = (m : R) * a := Digest.Poly.ext fun u => (intCast_mul_apply m a u).symm

section Low
variable {T : ℕ}
theorem low_apply (c : Fin T → ℤ) (u : Fin 256) : low c u = if h : u.val < T then c ⟨u, h⟩ else 0 := rfl
theorem at'_low (hT : T ≤ 256) (c : Fin T → ℤ) (n : ℕ) : at' (low c) n = if h : n < T then c ⟨n, h⟩ else 0 := by
  unfold at'; split_ifs with h h' h' <;> first | omega | simp [low_apply, h']
theorem at'_low_val (hT : T ≤ 256) (c : Fin T → ℤ) (j : Fin T) : at' (low c) j = c j := by rw [at'_low hT, dif_pos j.2]
theorem low_add (c c' : Fin T → ℤ) : low (c + c') = low c + low c' := Digest.Poly.ext fun u => by
  simp only [Digest.Poly.add_apply, low_apply]; split_ifs <;> rfl
@[simp] theorem low_zero : low (0 : Fin T → ℤ) = 0 := Digest.Poly.ext fun u => by rw [low_apply]; split_ifs <;> rfl
end Low

theorem X_eq : X = Vrf.Math.Ring.X := Digest.Poly.ext fun u => by simp [X, Vrf.Math.Ring.X]
theorem X_pow_256 : X ^ 256 = -1 := by rw [X_eq]; exact Vrf.Math.Ring.X_pow_d
/-- X^k·f shifts the coefficients, with a sign on those that come round. -/
theorem X_pow_mul_apply {k : ℕ} (hk : k ≤ 256) (f : R) (n : Fin 256) :
    (X ^ k * f) n = if k ≤ n then at' f (n - k) else -at' f (256 + n - k) := by
  have hn := n.2
  rcases hk.eq_or_lt with rfl | hk
  · rw [X_pow_256, if_neg (by omega)]; simp
  · have := Vrf.Math.Ring.mul_X_pow_apply f ⟨k, hk⟩ n
    rw [mul_comm, X_eq, this, ← at'_val f (n - _), Digest.Poly.sub_val, Digest.Poly.sign]
    simp only [Fin.le_def]; split_ifs <;> simp
theorem X_pow_apply {k : ℕ} (hk : k < 256) (n : Fin 256) : (X ^ k) n = if n.val = k then 1 else 0 := by
  rw [X_eq, show k = ((⟨k, hk⟩ : Fin 256) : ℕ) from rfl, Vrf.Math.Ring.X_pow_eq_mono, Vrf.Math.Ring.mono_apply]
  simp [Fin.ext_iff]
theorem abs_X_pow_mul_le {k : ℕ} (hk : k ≤ 256) {f : R} {b : ℤ} (h : ∀ u, |f u| ≤ b) (n : Fin 256) : |(X ^ k * f) n| ≤ b := by
  have h0 : |(0 : ℤ)| ≤ b := by simpa using (abs_nonneg _).trans (h 0)
  rw [X_pow_mul_apply hk]; split_ifs
  · exact at'_prop (p := (|·| ≤ b)) h0 h _
  · rw [abs_neg]; exact at'_prop (p := (|·| ≤ b)) h0 h _
/-- c = Σ c[j]·X^j. -/
theorem low_eq_sum {T : ℕ} (hT : T ≤ 256) (c : Fin T → ℤ) : low c = ∑ j, c j • X ^ j.val := Digest.Poly.ext fun u => by
  rw [Digest.Poly.sum_apply, low_apply]
  have e (j : Fin T) : (c j • X ^ j.val) u = if u.val = j then c j else 0 := by
    rw [smul_apply', X_pow_apply (by omega)]; simp
  simp only [e]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨u, h⟩ fun j hj => if_neg fun e => hj (Fin.ext e.symm), if_pos rfl]
  · exact (sum_eq_zero fun j _ => if_neg (by omega)).symm

theorem part_apply (τ r a : ℕ) (f : R) (u : Fin 256) : part τ r a f u = if u.val / τ % r = 0 then at' f (u + a * τ) else 0 := rfl
theorem at'_part (τ r a : ℕ) (f : R) (n : ℕ) : at' (part τ r a f) n = if n / τ % r = 0 then at' f (n + a * τ) else 0 := by
  by_cases h : n < 256
  · rw [at'_of_lt _ h, part_apply]
  · rw [at'_of_le _ (by omega), at'_of_le _ (by omega), ite_self]
theorem part_add (τ r a : ℕ) (f g : R) : part τ r a (f + g) = part τ r a f + part τ r a g := Digest.Poly.ext fun u => by
  simp only [Digest.Poly.add_apply, part_apply, at'_add]; split_ifs <;> rfl
theorem part_sub (τ r a : ℕ) (f g : R) : part τ r a (f - g) = part τ r a f - part τ r a g := Digest.Poly.ext fun u => by
  simp only [Digest.Poly.sub_apply, part_apply, at'_sub]; split_ifs <;> rfl
theorem strided_apply (τ j : ℕ) (c : R) (u : Fin 256) : strided τ j c u = if u.val % τ = 0 then at' c (j + u) else 0 := rfl
theorem at'_strided (τ j : ℕ) (c : R) (n : ℕ) : at' (strided τ j c) n = if n % τ = 0 then at' c (j + n) else 0 := by
  by_cases h : n < 256
  · rw [at'_of_lt _ h, strided_apply]
  · rw [at'_of_le _ (by omega), at'_of_le _ (by omega), ite_self]
theorem strided_add (τ j : ℕ) (f g : R) : strided τ j (f + g) = strided τ j f + strided τ j g := Digest.Poly.ext fun u => by
  simp only [Digest.Poly.add_apply, strided_apply, at'_add]; split_ifs <;> rfl
@[simp] theorem strided_one (c : R) : strided 1 0 c = c := Digest.Poly.ext fun u => by simp [strided_apply, Nat.mod_one]
/-- At a stride that passes T, c^(j) is the constant c[j]. -/
theorem strided_low {T τ : ℕ} (hT : T ≤ τ) (h : T ≤ 256) (c : Fin T → ℤ) (j : Fin T) : strided τ j (low c) = (c j : R) :=
  Digest.Poly.ext fun u => by
    rw [strided_apply, Vrf.Math.Ring.intCast_apply]
    have hj := j.2
    by_cases h0 : u = 0
    · simp [h0, at'_low_val h]
    · rw [if_neg h0]
      split_ifs with hu
      · have := Nat.le_of_dvd (Fin.pos_iff_ne_zero.2 h0) (Nat.dvd_of_mod_eq_zero hu)
        rw [at'_low h, dif_neg (by omega)]
      · rfl

/-- Of the shifted parts, one alone reaches coefficient n. -/
theorem sum_shift_part {τ r : ℕ} (h : r * τ ∣ 256) (d : ℕ) (g : Fin r → R) (n : Fin 256) (a : Fin r) (ha : a.val = n.val / τ % r) :
    (∑ a : Fin r, X ^ (a.val * τ) * part τ r d (g a)) n = at' (g a) (n - a * τ + d * τ) := by
  obtain ⟨m, hm⟩ := h
  have hτ : 0 < τ := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hle (b : Fin r) : b.val * τ ≤ 256 := by have := b.2; rw [hm]; nlinarith [Nat.mul_le_mul_right τ this.le]
  have hdiv (b : ℕ) : b * τ ≤ n.val ↔ b ≤ n.val / τ := (Nat.le_div_iff_mul_le hτ).symm
  have hsub (x b : ℕ) : (x - b * τ) / τ = x / τ - b := by rw [mul_comm]; exact Nat.sub_mul_div ..
  rw [Digest.Poly.sum_apply, Fintype.sum_eq_single a]
  · rw [X_pow_mul_apply (hle a), if_pos ((hdiv a).2 (ha ▸ Nat.mod_le ..)), at'_part, if_pos]
    rw [hsub, ha]; exact Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod ..).symm
  · intro b hb
    have hb' : b.val ≠ n.val / τ % r := fun e => hb (Fin.ext (e.trans ha.symm))
    have hbr := b.2
    rw [X_pow_mul_apply (hle b)]
    split_ifs with hc
    · rw [at'_part, if_neg]
      rw [hsub]
      intro e
      have := (Nat.modEq_iff_dvd' ((hdiv b).1 hc)).2 (Nat.dvd_of_mod_eq_zero e)
      exact hb' (by rw [← this, Nat.mod_eq_of_lt hbr])
    · rw [at'_part, if_neg, neg_zero]
      have hlt : n.val / τ < b := by rw [hdiv] at hc; omega
      have e256 : (256 + n.val) / τ = r * m + n.val / τ := by
        rw [← Nat.mul_add_div hτ, show τ * (r * m) = r * τ * m by ring, ← hm]
      rw [hsub, e256]
      intro e
      have hrm : r ≤ r * m := Nat.le_mul_of_pos_right _ hm0
      have := (Nat.modEq_iff_dvd' ((hbr.le.trans hrm).trans (Nat.le_add_right _ (n.val / τ)))).2 (Nat.dvd_of_mod_eq_zero e)
      exact hb' (by rw [← Nat.mul_add_mod r m, ← this, Nat.mod_eq_of_lt hbr])

section Fan
variable {q Δ p τ r n n' : ℕ} (K : Layer r n n') (c : R) (z : ℕ → Vec n')
theorem fanPhase_apply (j : ℕ) (a : Fin r) (i : Fin n) (k : Fin 256) :
    fanPhase q τ K c z j a i k = K.phase (strided τ j c) (z j) a i k % q := rfl
theorem fanPhase_nonneg (hq : 0 < q) (j : ℕ) (a : Fin r) (i : Fin n) (k : Fin 256) : 0 ≤ fanPhase q τ K c z j a i k :=
  Int.emod_nonneg _ (by omega)
theorem fanPhase_lt (hq : 0 < q) (j : ℕ) (a : Fin r) (i : Fin n) (k : Fin 256) : fanPhase q τ K c z j a i k < q :=
  Int.emod_lt_of_pos _ (by omega)
/-- The new vector j at coefficient k is ⌊φ/Δ⌋ for one coefficient of the block a = ⌊k/τ⌋ mod r. -/
theorem fanLayer_apply (h : r * τ ∣ 256) (j : ℕ) (i : Fin n) (k : Fin 256) (a : Fin r) (ha : a.val = k.val / τ % r) :
    fanLayer q Δ τ K c z j i k = at' (fanPhase q τ K c z (j % τ) a i) (k - a * τ + j / τ * τ) / Δ := by
  rw [fanLayer, sum_shift_part h (j / τ) (fun a => coef (· / (Δ : ℤ)) (fanPhase q τ K c z (j % τ) a i)) k a ha,
    at'_coef (f := (· / (Δ : ℤ))) (Int.zero_ediv _)]
/-- For j < rτ that coefficient lies below degree 256. -/
theorem fan_place_lt (h : r * τ ∣ 256) {j k : ℕ} (hj : j < r * τ) (hk : k < 256) : k - k / τ % r * τ + j / τ * τ < 256 := by
  obtain ⟨m, hm⟩ := h
  have hτ : 0 < τ := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have h1 : j / τ < r := (Nat.div_lt_iff_lt_mul hτ).2 hj
  have h2 : k / τ / r < m := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith
  have h3 := Nat.div_add_mod k τ
  have h4 := Nat.div_add_mod (k / τ) r
  have h5 := Nat.mod_lt k hτ
  have h6 : k - k / τ % r * τ = τ * (r * (k / τ / r)) + k % τ := by
    generalize k / τ / r = x at *; generalize k / τ % r = y at *; generalize k % τ = w at *
    rw [← h4] at h3; rw [← h3]
    have : τ * (r * x + y) = τ * (r * x) + y * τ := by ring
    omega
  have h7 : r * (k / τ / r + 1) ≤ r * m := Nat.mul_le_mul_left _ h2
  have h8 : τ * (r * (k / τ / r) + j / τ + 1) ≤ τ * (r * m) := Nat.mul_le_mul_left _ (by nlinarith)
  rw [h6, hm]; nlinarith
theorem radix_pos (h : r * τ ∣ 256) : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
theorem stride_pos (h : r * τ ∣ 256) : 0 < τ := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
theorem fanLayer_apply_lt (h : r * τ ∣ 256) {j : ℕ} (hj : j < r * τ) (i : Fin n) (k : Fin 256) :
    fanLayer q Δ τ K c z j i k = fanPhase q τ K c z (j % τ) ⟨k / τ % r, Nat.mod_lt _ (radix_pos h)⟩ i
      ⟨k - k / τ % r * τ + j / τ * τ, fan_place_lt h hj k.2⟩ / Δ := by
  rw [fanLayer_apply K c z h j i k ⟨k / τ % r, Nat.mod_lt _ (radix_pos h)⟩ rfl, at'_of_lt]
theorem ediv_range (hq : q = p * Δ + 1) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < q) : 0 ≤ x / Δ ∧ x / Δ ≤ p := by
  refine ⟨Int.ediv_nonneg h0 (by omega), ?_⟩
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp
  · exact Int.ediv_le_of_le_mul (by omega) (by rw [hq] at h1; push_cast at h1; omega)
/-- Each coefficient of a new vector lies in [0, p]. -/
theorem fanLayer_range (hq : q = p * Δ + 1) (h : r * τ ∣ 256) (j : ℕ) (i : Fin n) (k : Fin 256) :
    0 ≤ fanLayer q Δ τ K c z j i k ∧ fanLayer q Δ τ K c z j i k ≤ p := by
  have q0 : 0 < q := by omega
  rw [fanLayer_apply K c z h j i k ⟨k / τ % r, Nat.mod_lt _ (radix_pos h)⟩ rfl]
  exact at'_prop (p := fun x => 0 ≤ x / (Δ : ℤ) ∧ x / (Δ : ℤ) ≤ p) (by simp)
    (fun u => ediv_range hq (fanPhase_nonneg K c z q0 ..) (fanPhase_lt K c z q0 ..)) _
end Fan

variable {P : Params} (hP : P.Sized)
include hP
theorem Params.Sized.r6_dvd : P.r6 * 64 ∣ 256 := by rcases hP.tests.2.2 with h | h <;> simp [h]
theorem Params.Sized.T_le : P.T ≤ 256 := by have := hP.tests; omega
variable (K : Head P) (c : R) (z : Vec P.n2) (j : ℕ)
theorem fan3_range (i : Fin P.n2) (k : Fin 256) : 0 ≤ fan3 K c z j i k ∧ fan3 K c z j i k ≤ P.p :=
  fanLayer_range _ _ _ hP.prime.1 (by decide) ..
theorem fan4_range (i : Fin P.n2) (k : Fin 256) : 0 ≤ fan4 K c z j i k ∧ fan4 K c z j i k ≤ P.p :=
  fanLayer_range _ _ _ hP.prime.1 (by decide) ..
theorem fan5_range (i : Fin P.n2) (k : Fin 256) : 0 ≤ fan5 K c z j i k ∧ fan5 K c z j i k ≤ P.p :=
  fanLayer_range _ _ _ hP.prime.1 (by decide) ..
theorem fan_range (i : Fin P.n6) (k : Fin 256) : 0 ≤ fan K c z j i k ∧ fan K c z j i k ≤ P.p :=
  fanLayer_range _ _ _ hP.prime.1 hP.r6_dvd ..
end Vrf.Lattice
