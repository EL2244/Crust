import DegreeFalls.Thresholds.Series
import Shared.LinearAlgebra.Estimates

/-!
# Above the threshold (Section 7.2)

The coefficients of the series satisfy a recurrence, and Lemma 7.1 limits how long they can stay nonnegative. The length
`L` of the run to which the lemma is applied is a free parameter here.
-/

namespace DegreeFalls
open Finset

/-- **Lemma 7.1.** The ratios `tₗ = γₗ / γₗ₊₁` lie in `[0, 1]` and satisfy `cₗ ≤ (1 - tₗ) tₗ₊₁`. So
`2 √cₗ ≤ 1 - tₗ + tₗ₊₁`, and the sum telescopes. -/
theorem descent {γ c : ℕ → ℝ} {L : ℕ} (first : 0 ≤ γ 0) (pos : ∀ l ≤ L, 0 < γ (l + 1)) (last : γ L ≤ γ (L + 1))
    (nonneg : ∀ l, 0 ≤ c l) (step : ∀ l < L, γ l ≤ γ (l + 1) - c l * γ (l + 2)) :
    ∑ l ∈ range L, 2 * √(c l) ≤ L + 1 := by
  have telescope : ∀ k ≤ L, ∑ l ∈ range k, 2 * √(c l) ≤ k + γ k / γ (k + 1) := by
    intro k hk
    induction k with
    | zero => simpa using div_nonneg first (pos 0 hk).le
    | succ l ih =>
      have pos₁ := pos l (by omega)
      have pos₂ := pos (l + 1) hk
      have step := step l hk
      have ratio : γ l / γ (l + 1) ≤ 1 := (div_le_one pos₁).2 (by linarith [mul_nonneg (nonneg l) pos₂.le])
      have product : c l ≤ (1 - γ l / γ (l + 1)) * (γ (l + 1) / γ (l + 1 + 1)) :=
        ((le_div_iff₀ pos₂).2 (by linarith : _ ≤ γ (l + 1) - γ l)).trans_eq (by field_simp)
      have next := div_pos pos₁ pos₂
      have ih := ih (by omega)
      generalize γ l / γ (l + 1) = t at *
      generalize γ (l + 1) / γ (l + 1 + 1) = t' at *
      have mean : 2 * √(c l) ≤ 1 - t + t' :=
        two_mul_le_add_of_sq_le_mul (sub_nonneg.2 ratio) next.le ((Real.sq_sqrt (nonneg l)).trans_le product)
      rw [sum_range_succ, Nat.cast_succ]
      linarith
  linarith [telescope L le_rfl, (div_le_one (pos L le_rfl)).2 last]

variable {M m n L : ℕ}

/-! ## Quadratic forms -/

/-- If the series is nonnegative up to the degree `D > L`, then `D ≤ L + (1 + 1 / L)² n² / (8M)`. -/
theorem le_of_predicted_nonneg {D : ℕ} (hn : 0 < n) (many : n ≤ 2 * M) (hL : L < D)
    (nonneg : ∀ d ≤ D, 0 ≤ predicted M n d) : 8 * M * (D - L) * (L : ℝ) ^ 2 ≤ (L + 1) ^ 2 * (n : ℝ) ^ 2 := by
  have hM : 0 < M := by omega
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, ∀ i, g i = predicted M n i * i.factorial / (n : ℝ) ^ i := ⟨_, fun _ => rfl⟩
  have g_nonneg (i) (hi : i ≤ D) : 0 ≤ g i := by have := Int.cast_nonneg (R := ℝ) (nonneg i hi); rw [hg]; positivity
  have g_zero : g 0 = 1 := by simp [hg, predicted_of_lt_two]
  have g_one : g 1 = 1 := by simp [hg, predicted_of_lt_two, hn.ne']
  have step (i : ℕ) (hi : i + 2 ≤ D) : g (i + 2) ≤ g (i + 1) - 2 * M * (i + 1) / (n : ℝ) ^ 2 * g i := by
    have : ((i + 2) * predicted M n (i + 2) + 2 * M * predicted M n i : ℝ) ≤ n * predicted M n (i + 1) := by
      exact_mod_cast predicted_step many fun j hj => nonneg j (by omega)
    push_cast [hg, Nat.factorial_succ, pow_succ]
    field_simp
    linarith
  have g_pos (i) (hi : i < D) : 0 < g i := by
    have := Int.cast_pos (R := ℝ) |>.2 (predicted_pos (i := i) hM many fun j hj => nonneg j (by omega))
    rw [hg]
    positivity
  have g_anti : ∀ i < D, g (i + 1) ≤ g i
    | 0, _ => by rw [g_zero, g_one]
    | i + 1, hi => (step i hi).trans (sub_le_self _ (mul_nonneg (by positivity) (g_nonneg i (by omega))))
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 + L := ⟨D - L - 1, by omega⟩
  have := descent (γ := fun l => g (k + 1 + L - l)) (c := fun _ => 2 * M * (k + 1) / (n : ℝ) ^ 2) (L := L)
    (g_nonneg _ le_rfl) (fun l _ => g_pos _ (by omega))
    (by convert g_anti k (by omega) using 2 <;> omega) (fun _ => by positivity) fun l hl => by
      obtain ⟨i, hi⟩ : ∃ i, k + 1 + L = i + 2 + l := ⟨k + L - l - 1, by omega⟩
      have le : (k : ℝ) ≤ i := Nat.cast_le.2 (by omega)
      have := g_nonneg i (by omega)
      simp only [show k + 1 + L - l = i + 2 by omega, show k + 1 + L - (l + 1) = i + 1 by omega,
        show k + 1 + L - (l + 2) = i by omega]
      exact (step i (by omega)).trans (by gcongr)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  have := pow_le_pow_left₀ (by positivity) this 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ (by positivity)] at this
  push_cast
  linarith

/-- The series has a negative coefficient a little above `n² / (8M)`. -/
theorem exists_predicted_neg {ε : ℝ} (pos : 0 < ε) : ∃ C : ℝ, ∀ n M : ℕ, 0 < n → n ≤ 2 * M → C * M ≤ (n : ℝ) ^ 2 →
    ∃ d : ℕ, d ≤ (1 + ε) * (n : ℝ) ^ 2 / (8 * M) ∧ predicted M n d < 0 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (6 / ε)
  have L_pos : (0 : ℝ) < L := lt_trans (by positivity) hL
  have L_large : ((L : ℝ) + 1) ^ 2 ≤ (1 + ε / 2) * (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (Nat.cast_pos.1 L_pos)
    linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ pos).1 hL).le L_pos.le]
  refine ⟨16 * (L + 1) / ε, fun n M hn many few => ?_⟩
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  rw [div_mul_eq_mul_div, div_le_iff₀ pos] at few
  obtain ⟨D, le, lt⟩ : ∃ D : ℕ, D ≤ (1 + ε) * (n : ℝ) ^ 2 / (8 * M) ∧ (1 + ε) * (n : ℝ) ^ 2 / (8 * M) < D + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [div_lt_iff₀ (by positivity)] at lt
  have far : (1 + ε / 2) * (n : ℝ) ^ 2 < 8 * M * (D - L) := by linarith
  have LD : (0 : ℝ) < D - L := pos_of_mul_pos_right (lt_trans (by positivity) far) (by positivity)
  by_contra none
  have := le_of_predicted_nonneg (L := L) (D := D) hn many (Nat.cast_lt.1 (sub_pos.1 LD))
    fun d hd => not_lt.1 fun neg => none ⟨d, (Nat.cast_le.2 hd).trans le, neg⟩
  linarith [mul_lt_mul_of_pos_right far (pow_pos L_pos 2), mul_le_mul_of_nonneg_right L_large (sq_nonneg (n : ℝ))]

/-! ## Bilinear forms -/

/-- The inequalities for the normalised coefficients `gᵢⱼ = hᵢⱼ i! j! / (mⁱ nʲ)`, where `ℓ` is the paper's
`λ = mn / M`. -/
private structure Normalised (ℓ : ℝ) (a b : ℕ) (g : ℕ → ℕ → ℝ) : Prop where
  ℓ_pos : 0 < ℓ
  start : 0 < g 0 0
  nonneg : ∀ i j, 0 ≤ g i j
  edge : ∀ i < a, g (i + 1) 0 ≤ g i 0
  step : ∀ i < a, ∀ j < b, g (i + 1) (j + 1) ≤ g i (j + 1) - (j + 1) / ℓ * g i j

variable {a b : ℕ} {ℓ : ℝ} {g : ℕ → ℕ → ℝ}

private theorem Descends.normalised {h : ℕ → ℕ → ℕ} (descends : Descends M m a b h) (one : h 0 0 = 1) (hM : 0 < M)
    (hm : 0 < m) (hn : 0 < n) :
    Normalised (m * n / M) a b fun i j => h i j * (i.factorial / (m : ℝ) ^ i * (j.factorial / (n : ℝ) ^ j)) where
  ℓ_pos := by positivity
  start := by simp [one]
  nonneg _ _ := by positivity
  edge i hi := by
    have : ((i + 1) * h (i + 1) 0 : ℝ) ≤ m * h i 0 := by exact_mod_cast (descends i hi).1
    push_cast [Nat.factorial_succ, pow_succ]
    field_simp
    linarith
  step i hi j hj := by
    have : ((i + 1) * h (i + 1) (j + 1) + M * h i j : ℝ) ≤ m * h i (j + 1) := by exact_mod_cast (descends i hi).2 j hj
    push_cast [Nat.factorial_succ, pow_succ]
    field_simp
    linarith

namespace Normalised

private theorem anti (h : Normalised ℓ a b g) {i : ℕ} (hi : i < a) : ∀ j ≤ b, g (i + 1) j ≤ g i j
  | 0, _ => h.edge i hi
  | j + 1, hj => (h.step i hi j hj).trans (sub_le_self _ (mul_nonneg (by have := h.ℓ_pos; positivity) (h.nonneg i j)))

/-- A zero would propagate down its column. -/
private theorem column_pos (h : Normalised ℓ a b g) {i : ℕ} (hi : i < a) (bottom : 0 < g i 0) : ∀ j ≤ b, 0 < g i j
  | 0, _ => bottom
  | j + 1, hj => by
    have := h.column_pos hi bottom j (by omega)
    have := h.ℓ_pos
    linarith [h.step i hi j hj, h.nonneg (i + 1) (j + 1), (by positivity : 0 < (j + 1) / ℓ * g i j)]

private theorem pos (h : Normalised ℓ a b g) (h' : Normalised ℓ b a fun j i => g i j) (hb : 0 < b) {i j : ℕ}
    (hi : i < a) (hj : j ≤ b) : 0 < g i j :=
  h.column_pos hi (h'.column_pos hb h.start i hi.le) j hj

private theorem degree_le (h : Normalised ℓ a b g) (h' : Normalised ℓ b a fun j i => g i j) (ha : 0 < a) : b ≤ ℓ := by
  cases b with
  | zero => simpa using h.ℓ_pos.le
  | succ j =>
    rw [Nat.cast_succ, ← div_le_one h.ℓ_pos]
    refine le_of_mul_le_mul_right ?_ (h.column_pos ha h.start j j.le_succ)
    linarith [h.step 0 ha j j.lt_succ_self, h.nonneg (0 + 1) (j + 1), h'.edge j j.lt_succ_self]

/-- Lemma 7.1 along the staircase that descends from `(a, b)`. -/
private theorem staircase {p q : ℕ} (h : Normalised ℓ (p + L) (q + L) g)
    (h' : Normalised ℓ (q + L) (p + L) fun j i => g i j) (hp : 0 < p) (hq : 0 < q) :
    L * (2 * √(p / ℓ) + 2 * √(q / ℓ)) ≤ 2 * L + 1 := by
  have := h.ℓ_pos
  have sum (L : ℕ) :
      ∑ l ∈ range (2 * L), 2 * √(if l % 2 = 0 then q / ℓ else p / ℓ) = L * (2 * √(p / ℓ) + 2 * √(q / ℓ)) := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, ite_eq_left (by omega), ite_eq_right (by omega), Nat.cast_succ]
      ring
  rw [← sum]
  refine (descent (γ := fun l => g (p + L - (l + 1) / 2) (q + L - l / 2)) (h.nonneg _ _)
    (fun l _ => h.pos h' (by omega) (by omega) (by omega)) ?_ (fun l => by split_ifs <;> positivity)
    fun l hl => ?_).trans_eq (by simp)
  · convert h.anti (i := p - 1) (by omega) q (by omega) using 2 <;> omega
  generalize hi : p + L - (l + 2 + 1) / 2 = i
  generalize hj : q + L - (l + 2) / 2 = j
  have := h.nonneg i j
  split_ifs with even
  · have le : (q : ℝ) ≤ j + 1 := by exact_mod_cast (by omega : q ≤ j + 1)
    have : g (i + 1) (j + 1) ≤ g i (j + 1) - q / ℓ * g i j := (h.step i (by omega) j (by omega)).trans (by gcongr)
    convert this using 3 <;> omega
  · have le : (p : ℝ) ≤ i + 1 := by exact_mod_cast (by omega : p ≤ i + 1)
    have : g (i + 1) (j + 1) ≤ g (i + 1) j - p / ℓ * g i j := (h'.step j (by omega) i (by omega)).trans (by gcongr)
    convert this using 3 <;> omega

end Normalised

/-- If a list is regular up to `(a, b)`, then `√a + √b ≤ (1 + 1 / (2L)) √λ + 2 √L`. -/
theorem Bilinears.RegularUpTo.sqrt_add_sqrt_le {f : Bilinears M m n} (reg : f.RegularUpTo a b) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) (many : m + n ≤ M) (hL : 0 < L) :
    √a + √b ≤ (1 + 1 / (2 * L)) * √(m * n / M) + 2 * √(L : ℝ) := by
  obtain ⟨h, one, inX, inY⟩ := reg.exists_descends (by omega) (by omega)
  have inX := inX.normalised one (by omega) hm hn
  have inY := inY.normalised one (by omega) hn hm
  simp only [mul_comm (n : ℝ), mul_comm (_ / (n : ℝ) ^ _)] at inY
  generalize (m * n / M : ℝ) = ℓ at inX inY
  have ℓ_pos := inX.ℓ_pos
  have extra : 0 ≤ 1 / (2 * L) * √ℓ + √(L : ℝ) := by positivity
  obtain small | large_a := le_or_gt a L
  · linarith [Real.sqrt_le_sqrt (inX.degree_le inY ha), Real.sqrt_le_sqrt (Nat.cast_le.2 small)]
  obtain small | large_b := le_or_gt b L
  · linarith [Real.sqrt_le_sqrt (inY.degree_le inX hb), Real.sqrt_le_sqrt (Nat.cast_le.2 small)]
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' large_a.le
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' large_b.le
  have stairs := inX.staircase inY (by omega) (by omega)
  rw [Real.sqrt_div' _ ℓ_pos.le, Real.sqrt_div' _ ℓ_pos.le] at stairs
  have : √p + √q ≤ (1 + 1 / (2 * L)) * √ℓ := by
    field_simp at stairs ⊢
    linarith
  push_cast
  linarith [Real.sqrt_add_le p L, Real.sqrt_add_le q L]

/-- **Theorem 1.2(b).** -/
theorem Bilinears.not_regular_above {ε : ℝ} (pos : 0 < ε) (lt : ε < 1) :
    ∃ C : ℝ, ∀ m n M : ℕ, m + n ≤ M → C ≤ m * n / M → ∀ (f : Bilinears M m n) (a b : ℕ), 1 ≤ a → 1 ≤ b →
      (1 + ε) * (m * n / M) ≤ (√a + √b) ^ 2 → ¬ f.RegularUpTo a b := by
  obtain ⟨L, hL⟩ := exists_nat_gt (3 / ε)
  have L_pos : (0 : ℝ) < L := lt_trans (by positivity) hL
  have L_large : 1 / (2 * L) ≤ ε / 6 := (div_le_iff₀ (by positivity)).2 (by linarith [(div_lt_iff₀ pos).1 hL])
  refine ⟨(12 * √L / ε) ^ 2, fun m n M many few f a b ha hb above reg => ?_⟩
  have ℓ_pos : (0 : ℝ) < m * n / M := lt_of_lt_of_le (by positivity) few
  have bound := reg.sqrt_add_sqrt_le ha hb (Nat.pos_of_ne_zero fun h => by simp [h] at ℓ_pos)
    (Nat.pos_of_ne_zero fun h => by simp [h] at ℓ_pos) many (Nat.cast_pos.1 L_pos)
  generalize (m * n / M : ℝ) = ℓ at *
  have : √a + √b ≤ (1 + ε / 3) * √ℓ := by
    linarith [(div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le few), mul_le_mul_of_nonneg_right L_large (Real.sqrt_nonneg ℓ)]
  have := above.trans (pow_le_pow_left₀ (by positivity) this 2)
  rw [mul_pow, Real.sq_sqrt ℓ_pos.le] at this
  linarith [le_of_mul_le_mul_right this ℓ_pos, mul_lt_mul_of_pos_left lt pos]

end DegreeFalls
