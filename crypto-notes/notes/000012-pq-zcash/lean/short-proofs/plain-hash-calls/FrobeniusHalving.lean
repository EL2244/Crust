import Mathlib
/-! Halving the Frobenius sum. ρ is the square root of F; (ρ ^ n) z is z^(2^(-n)). -/
open Finset
namespace HashRowRounds
variable {F : Type} [Field F] [CharP F 2] {ρ : F →+* F}

theorem root_exists [Finite F] : ∃ ρ : F →+* F, ∀ x, ρ x ^ 2 = x :=
  ⟨(frobeniusEquiv F 2).symm, fun x => frobeniusEquiv_symm_pow_p F 2 x⟩

omit [CharP F 2] in
lemma root_pow (hρ : ∀ x, ρ x ^ 2 = x) (n : ℕ) (x : F) : (ρ ^ n) x ^ 2 ^ n = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' ρ, RingHom.mul_def, RingHom.comp_apply, pow_succ' 2, pow_mul, hρ, ih]

omit [CharP F 2] in
lemma pow_root (hρ : ∀ x, ρ x ^ 2 = x) (n : ℕ) (x : F) : (ρ ^ n) (x ^ 2 ^ n) = x := by
  rw [map_pow, root_pow hρ]

/-- S_h -/
def S (ρ : F →+* F) (h : ℕ) (z : ℕ → F) : F := ∑ n ∈ range h, (ρ ^ n) (z n)
/-- the honest ε -/
def eps (ρ : F →+* F) (h : ℕ) (z : ℕ → F) : F := ∑ n ∈ Ico h (2 * h), (ρ ^ n) (z n)
/-- the new z -/
def half (l : F) (h : ℕ) (z : ℕ → F) (n : ℕ) : F := z n + l ^ 2 ^ n * z (n + h)

omit [CharP F 2] in
theorem eps_pow (hρ : ∀ x, ρ x ^ 2 = x) (h : ℕ) (z : ℕ → F) :
    eps ρ h z ^ 2 ^ h = ∑ n ∈ range h, (ρ ^ n) (z (n + h)) := by
  have : eps ρ h z = (ρ ^ h) (∑ n ∈ range h, (ρ ^ n) (z (n + h))) := by
    rw [eps, sum_Ico_eq_sum_range, map_sum, show 2 * h - h = h by omega]
    exact sum_congr rfl fun n _ => by rw [pow_add, RingHom.mul_def, RingHom.comp_apply, add_comm h n]
  rw [this, root_pow hρ]

theorem halving (hρ : ∀ x, ρ x ^ 2 = x) (l : F) (h : ℕ) (z : ℕ → F) :
    S ρ (2 * h) z + eps ρ h z + l * eps ρ h z ^ 2 ^ h = S ρ h (half l h z) := by
  have e : S ρ (2 * h) z = S ρ h z + eps ρ h z := (sum_range_add_sum_Ico _ (by omega)).symm
  rw [e, add_assoc (S ρ h z), CharTwo.add_self_eq_zero, add_zero, eps_pow hρ, S, S, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [half, map_add, map_mul, pow_root hρ]

/-- The running value c, off v S_(2h) + Λ by Δ, after the message ε + δ and the coin l. -/
theorem new_defect (hρ : ∀ x, ρ x ^ 2 = x) (l v Λ Δ δ c : F) (h : ℕ) (z : ℕ → F)
    (hc : c = v * S ρ (2 * h) z + Λ + Δ) :
    c + v * ((eps ρ h z + δ) + l * (eps ρ h z + δ) ^ 2 ^ h) =
      v * S ρ h (half l h z) + Λ + (Δ + v * (δ + l * δ ^ 2 ^ h)) := by
  rw [← halving hρ, hc, add_pow_char_pow]; ring

omit [CharP F 2] in
theorem one_bad {Δ : F} (hΔ : Δ ≠ 0) (v δ : F) (h : ℕ) : {l | Δ + v * (δ + l * δ ^ 2 ^ h) = 0}.Subsingleton := by
  intro l hl k hk
  simp only [Set.mem_setOf_eq] at hl hk
  have hv : v ≠ 0 := by rintro rfl; simp [hΔ] at hl
  have hd : δ ≠ 0 := by rintro rfl; simp [hΔ] at hl
  have : v * δ ^ 2 ^ h * (l - k) = 0 := by linear_combination hl - hk
  simpa [hv, hd, sub_eq_zero] using this

/-- A halving step as one round: a false claim stays false, whatever is sent, off at most one coin. -/
theorem round (hρ : ∀ x, ρ x ^ 2 = x) (v Λ c e : F) (h : ℕ) (z : ℕ → F) (hc : c ≠ v * S ρ (2 * h) z + Λ) :
    {l | c + v * (e + l * e ^ 2 ^ h) = v * S ρ h (half l h z) + Λ}.Subsingleton := by
  refine (one_bad (sub_ne_zero.mpr hc) v (e - eps ρ h z) h).anti fun l hl => ?_
  have := new_defect hρ l v Λ (c - (v * S ρ (2 * h) z + Λ)) (e - eps ρ h z) c h z (by ring)
  rw [add_sub_cancel, hl] at this
  exact left_eq_add.mp this

/-- z_0 after the steps h = 2^(k-1), …, 1 with the coins l (k-1), …, l 0 -/
def last (l : ℕ → F) : ℕ → (ℕ → F) → F
  | 0, z => z 0
  | k + 1, z => last l k (half (l k) (2 ^ k) z)
/-- Λ_n -/
def Lam (l : ℕ → F) (k n : ℕ) : F := ∏ e ∈ range k, if n.testBit e then l e ^ 2 ^ (n % 2 ^ e) else 1

omit [CharP F 2] in
theorem S_one (z : ℕ → F) : S ρ 1 z = z 0 := by simp [S]

omit [CharP F 2] in
theorem last_eq (l : ℕ → F) (k : ℕ) (z : ℕ → F) : last l k z = ∑ n ∈ range (2 ^ k), Lam l k n * z n := by
  induction k generalizing z with
  | zero => simp [last, Lam]
  | succ k ih =>
    rw [last, ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn := mem_range.mp hn
    have t0 : n.testBit k = false := Nat.testBit_lt_two_pow hn
    have e : Lam l k (2 ^ k + n) = Lam l k n := prod_congr rfl fun e he => by
      have he := mem_range.mp he
      rw [Nat.testBit_two_pow_add_gt he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 he.le), zero_add, Nat.mod_mod]
    have e1 : Lam l (k + 1) n = Lam l k n := by rw [Lam, prod_range_succ, t0]; simp [Lam]
    have e2 : Lam l (k + 1) (2 ^ k + n) = Lam l k n * l k ^ 2 ^ n := by
      rw [Lam, prod_range_succ, ← Lam, e, Nat.testBit_two_pow_add_eq, t0, Nat.add_mod_left, Nat.mod_eq_of_lt hn]; simp
    rw [e1, e2, half, add_comm n]; ring

/-- the trace of GF(2^N), on its elements inside F -/
def tr (N : ℕ) (u : F) : F := ∑ n ∈ range N, u ^ 2 ^ n
/-- eq(ℓ, k) on m bits -/
def eqw (ℓ : ℕ → F) (m k : ℕ) : F := ∏ e ∈ range m, if k.testBit e then ℓ e else 1 + ℓ e

omit [CharP F 2] in
lemma tr_roots (hρ : ∀ x, ρ x ^ 2 = x) {N : ℕ} {u : F} (hu : u ^ 2 ^ N = u) : tr N u = ∑ n ∈ range N, (ρ ^ n) u := by
  have e : ∑ n ∈ range N, u ^ 2 ^ n = ∑ n ∈ range N, u ^ 2 ^ (n + 1) := by
    have := (sum_range_succ (fun n => u ^ 2 ^ n) N).symm.trans (sum_range_succ' (fun n => u ^ 2 ^ n) N)
    simpa [hu] using this
  rw [tr, e, ← sum_range_reflect]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.mp hn
  rw [← pow_root hρ n (u ^ 2 ^ (N - 1 - n + 1)), ← pow_mul, ← pow_add, show N - 1 - n + 1 + n = N by omega, hu]

omit [CharP F 2] in
lemma eqw_sum (ℓ : ℕ → F) (x : F) (m : ℕ) :
    ∑ k ∈ range (2 ^ m), eqw ℓ m k * x ^ k = ∏ e ∈ range m, (1 + ℓ e * (1 + x ^ 2 ^ e)) := by
  induction m with
  | zero => simp [eqw]
  | succ m ih =>
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have t0 : n.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hn)
    have e : eqw ℓ m (2 ^ m + n) = eqw ℓ m n :=
      prod_congr rfl fun e he => by rw [Nat.testBit_two_pow_add_gt (mem_range.mp he)]
    have e1 : eqw ℓ (m + 1) n = eqw ℓ m n * (1 + ℓ m) := by rw [eqw, prod_range_succ, t0]; simp [eqw]
    have e2 : eqw ℓ (m + 1) (2 ^ m + n) = eqw ℓ m n * ℓ m := by
      rw [eqw, prod_range_succ, ← eqw, e, Nat.testBit_two_pow_add_eq, t0]; simp
    rw [e1, e2, pow_add]; ring

lemma eqw_pow (ℓ : ℕ → F) (m k n : ℕ) : eqw ℓ m k ^ 2 ^ n = eqw (fun e => ℓ e ^ 2 ^ n) m k := by
  rw [eqw, eqw, ← prod_pow]
  refine prod_congr rfl fun e _ => ?_
  split_ifs
  · rfl
  · rw [add_pow_char_pow, one_pow]

variable {ι : Type} (P : Finset ι) (t W : ι → F)
/-- The extension of s* at ℓ is S_N of z_n = A_n ⟨t^(2^n), W⟩ (m = 6, N = 64). -/
theorem dual_sum (hρ : ∀ x, ρ x ^ 2 = x) {N : ℕ} {x : F} (hx : x ^ 2 ^ N = x) (hW : ∀ p ∈ P, W p ^ 2 ^ N = W p)
    (ℓ : ℕ → F) (m : ℕ) :
    ∑ k ∈ range (2 ^ m), eqw ℓ m k * ∑ p ∈ P, t p * tr N (x ^ k * W p) =
      S ρ N fun n => (∏ e ∈ range m, (1 + ℓ e ^ 2 ^ n * (1 + x ^ 2 ^ e))) * ∑ p ∈ P, t p ^ 2 ^ n * W p := by
  have e : ∀ k, ∑ p ∈ P, t p * tr N (x ^ k * W p) = ∑ n ∈ range N, ∑ p ∈ P, t p * (ρ ^ n) (x ^ k * W p) := by
    intro k
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [tr_roots hρ (by rw [mul_pow, pow_right_comm, hx, hW p hp]), mul_sum]
  simp only [e, mul_sum _ _ (eqw ℓ m _)]
  rw [sum_comm, S]
  refine sum_congr rfl fun n _ => ?_
  rw [← eqw_sum (fun e => ℓ e ^ 2 ^ n), sum_mul_sum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← eqw_pow]
  simp only [map_mul, pow_root hρ]
  ring

variable (β : ι → ℕ → F)
omit [CharP F 2] in
lemma bit_pow {u : F} (h : u = 0 ∨ u = 1) (n : ℕ) : u ^ 2 ^ n = u := by rcases h with rfl | rfl <;> simp

/-- s* = H s' for words W_p = Σ β_(p,i) x^i with bits β and s'_i = Σ t_p β_(p,i). -/
theorem hankel (hβ : ∀ p i, β p i = 0 ∨ β p i = 1) (N M k : ℕ) (x : F) :
    ∑ i ∈ range M, tr N (x ^ (i + k)) * ∑ p ∈ P, t p * β p i =
      ∑ p ∈ P, t p * tr N (x ^ k * ∑ i ∈ range M, β p i * x ^ i) := by
  simp only [mul_sum _ _ (tr N _)]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have e : tr N (x ^ k * ∑ i ∈ range M, β p i * x ^ i) = ∑ i ∈ range M, β p i * tr N (x ^ (i + k)) := by
    simp only [tr, mul_sum, sum_pow_char_pow]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun n _ => ?_
    rw [mul_left_comm, mul_pow, bit_pow (hβ p i), ← pow_add, add_comm k]
  rw [e, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- ⟨t^(2^n), W⟩ is a function of s'. -/
theorem from_sent (hβ : ∀ p i, β p i = 0 ∨ β p i = 1) (M n : ℕ) (x : F) :
    ∑ p ∈ P, t p ^ 2 ^ n * ∑ i ∈ range M, β p i * x ^ i = ∑ i ∈ range M, x ^ i * (∑ p ∈ P, t p * β p i) ^ 2 ^ n := by
  simp only [mul_sum, sum_pow_char_pow]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rw [mul_pow, bit_pow (hβ p i)]; ring
end HashRowRounds
