import OneKey.Counting.Compression

/-!
# Choosing the sample

A family of `m` chains, in which every inner entry lies on at least `d` chains, uses at most `m / d` entries at each inner
position. We sample a fraction `1 / T` of that number at every position, the two ends included. Since `m` is much larger
than the number of queries, many chains through each answer survive, unless the ends have to be thinned too much.
-/

namespace OneKey.Counting
open Finset

/-- Rates at which each of the sets, of sizes `v i`, keeps at most `b / T` entries. Only the ends `x` and `z` can be larger
than `b`, and `Z` bounds what they cost. -/
theorem exists_rates {J : Finset ℕ} {x z : ℕ} (hx : x ∈ J) (hz : z ∈ J) (ne : x ≠ z) (v : ℕ → ℝ) {b T Z : ℝ} (hb : 0 < b)
    (hT : 1 ≤ T) (inner : ∀ i ∈ J, i ≠ x → i ≠ z → v i ≤ b) (bZ : b ≤ Z) (xZ : v x ≤ Z) (zZ : v z ≤ Z)
    (both : v x * v z ≤ Z * b) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i, v i * p i ≤ b / T) ∧ b ≤ Z * T ^ #J * ∏ i ∈ J, p i := by
  have T0 : 0 < T := by linarith
  have pos (i : ℕ) : 0 < max b (v i) := lt_max_of_lt_left hb
  refine ⟨fun i => b / max b (v i) / T, fun i => ⟨(div_pos (div_pos hb (pos i)) T0).le, ?_⟩, fun i => ?_, ?_⟩
  · exact (div_le_one T0).2 (((div_le_one (pos i)).2 (le_max_left _ _)).trans hT)
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right T0, ← mul_div_assoc, div_le_iff₀ (pos i), mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le
  · have ends : max b (v x) * max b (v z) ≤ Z * b := by
      rcases max_choice b (v x) with h | h <;> rcases max_choice b (v z) with h' | h' <;> rw [h, h'] <;> nlinarith
    rw [prod_div_distrib, prod_const, prod_eq_mul_of_mem x z hx hz ne fun i hi h => by
      rw [max_eq_left (inner i hi h.1 h.2), div_self hb.ne']]
    have px := pos x
    have pz := pos z
    calc b ≤ b * (Z * b / (max b (v x) * max b (v z))) :=
          le_mul_of_one_le_right hb.le ((one_le_div (mul_pos px pz)).2 ends)
      _ = _ := by field_simp

/-- With `W = (64 y) ^ 3` and `T = 2 ^ 14 * y ^ 2`, at least `8 y ^ 2` of `d` chains are expected to survive. -/
theorem exists_dense_rates {J : Finset ℕ} {x z : ℕ} (hx : x ∈ J) (hz : z ∈ J) (ne : x ≠ z) (long : 3 ≤ #J) (v : ℕ → ℕ)
    {y b d Q : ℝ} (hy : 1 ≤ y) (hb : 0 < b) (hd : 0 < d) (inner : ∀ i ∈ J, i ≠ x → i ≠ z → v i ≤ b)
    (vQ : ∀ i, v i ≤ Q) (bQ : b ≤ 8 * y * Q) (many : ((64 * y) ^ 3) ^ #J * Q ≤ 2 * (b * d))
    (spread : d * (((64 * y) ^ 3 / 8) ^ #J * (v x * v z)) ≤ (b * d) ^ 2) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i, v i * p i ≤ b / (2 ^ 14 * y ^ 2)) ∧ 8 * y ^ 2 ≤ d * ∏ i ∈ J, p i := by
  have y0 : 0 < y := by linarith
  have Q0 : 0 ≤ Q := (Nat.cast_nonneg _).trans (vQ x)
  have y23 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy (by norm_num)
  have y2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  rw [show (64 * y) ^ 3 = 16 * y * (2 ^ 14 * y ^ 2) by ring, mul_pow] at many
  rw [show (64 * y) ^ 3 / 8 = 2 * y * (2 ^ 14 * y ^ 2) by ring, mul_pow (2 * y)] at spread
  have TL : 0 < (2 ^ 14 * y ^ 2) ^ #J := by positivity
  generalize hS : (2 ^ 14 * y ^ 2) ^ #J = S at many spread TL
  have room : 8 * y * Q ≤ b * d / (8 * y ^ 2 * S) := by
    have : 128 * y ^ 3 ≤ (16 * y) ^ #J := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) long)
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right this (mul_nonneg TL.le Q0)]
  have both : (v x * v z : ℝ) ≤ b * d / (8 * y ^ 2 * S) * b := by
    have : 8 * y ^ 2 ≤ (2 * y) ^ #J := le_trans (by linarith) (pow_le_pow_right₀ (by linarith) long)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hd
    linarith [mul_le_mul_of_nonneg_right this (show 0 ≤ d * S * (v x * v z) by positivity)]
  have vZ (i : ℕ) := ((vQ i).trans (le_mul_of_one_le_left Q0 (by linarith))).trans room
  obtain ⟨p, hp, rate, survive⟩ := exists_rates hx hz ne (fun i => v i) (T := 2 ^ 14 * y ^ 2) hb (by linarith) inner
    (bQ.trans room) (vZ x) (vZ z) both
  refine ⟨p, hp, rate, ?_⟩
  rw [hS] at survive
  calc 8 * y ^ 2 = b * (8 * y ^ 2 / b) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right survive (by positivity)
    _ = _ := by field_simp

variable {K C α : Type} [DecidableEq K] [Fintype C] [DecidableEq α] {c : ChainSystem K C α}

/-- A fit family that is far larger than the number `Q` of queries, and is spread over many entries, is not much larger than
luck allows. -/
theorem fit_family_le {A B : Finset ℕ} {r n h x z : ℕ} {E : Finset α} {V : ℕ → Finset α} {F : Finset C} {βL βR d m Q : ℝ}
    (hn : 1 ≤ n) (un : c.Unpredicted n h E A B) (sides : Sides h A B x z) (long : 3 ≤ #(A ∪ B)) (short : #(A ∪ B) ≤ r)
    (sub : ∀ i, V i ⊆ c.known i) (whole : V h = c.known h) (into : ∀ f ∈ F, c.entry h f ∈ E)
    (fit : ∀ f ∈ F, Fit c h A B V F βL βR (2 * d) ((r * n) ^ 2) f) (hL : 0 ≤ βL) (hR : 0 ≤ βR)
    (hd : 0 < d ∧ d ≤ n * Q) (hF : m ≤ 4 * (r * n) * #F ∧ #F ≤ 2 * d * Q) (hV : ∀ i, #(V i) ≤ Q)
    (inner : ∀ i ∈ A ∪ B, i ≠ x → i ≠ z → #(V i) * d ≤ m)
    (many : loss r n ^ #(A ∪ B) * Q ≤ 2 * m) (room : loss r n ^ #(A ∪ B) * Q ≤ 2 ^ n)
    (spread : d * ((loss r n / 8) ^ #(A ∪ B) * (#(V x) * #(V z))) ≤ m ^ 2) : m ≤ 2 ^ 11 * (r * n) * (βL * βR) := by
  obtain ⟨d0, dQ⟩ := hd
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Q0 : 0 ≤ Q := (Nat.cast_nonneg _).trans (hV x)
  have hy : (1 : ℝ) ≤ r * n := one_le_mul_of_one_le_of_one_le r1 n1
  replace dQ : d ≤ r * n * Q := dQ.trans (by gcongr; exact le_mul_of_one_le_left (by linarith) r1)
  have compress := fun p τ P => survivors_le (p := p) (τ := τ) (P := P) (r := r) un sides sub whole into fit
  rw [loss, mul_assoc 64] at many room spread
  generalize (r * n : ℝ) = y at hy dQ hF many room spread compress ⊢
  have y0 : 0 < y := by linarith
  have y2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
  -- The sample will have `τ` entries at each position.
  obtain ⟨τ, rfl⟩ : ∃ τ, m = τ * (2 ^ 14 * y ^ 2) * d := ⟨m / (2 ^ 14 * y ^ 2 * d), by field_simp⟩
  have once : (64 * y) ^ 3 * Q ≤ ((64 * y) ^ 3) ^ #(A ∪ B) * Q :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) (by omega)) Q0
  have yQ : y * Q ≤ y ^ 2 * (y * Q) := le_mul_of_one_le_left (by positivity) y2
  have τ1 : 1 ≤ τ := le_of_mul_le_mul_right (a := y ^ 2 * d)
    (by linarith [mul_le_mul_of_nonneg_left dQ (sq_nonneg y), show 0 ≤ y ^ 2 * d by positivity]) (by positivity)
  have τQ : τ * (2 ^ 14 * y ^ 2) ≤ 8 * y * Q :=
    le_of_mul_le_mul_right (by linarith [hF.1, mul_le_mul_of_nonneg_left hF.2 y0.le]) d0
  have τy : τ ≤ τ * y ^ 2 := le_mul_of_one_le_right (by linarith) y2
  obtain ⟨p, hp, rate, dense⟩ := exists_dense_rates (mem_union_left B sides.left) (mem_union_right A sides.right)
    (fun eq => disjoint_left.1 sides.disjoint sides.left (eq ▸ sides.right)) long (fun i => #(V i)) hy (by positivity) d0
    (fun i hi hx hz => le_of_mul_le_mul_right (inner i hi hx hz) d0) hV τQ many spread
  have bound := compress p τ _ hp rfl (fun i _ => (rate i).trans_eq (by field_simp)) (Nat.cast_le.2 short) r1 hL hR y2
    ⟨τ1, by linarith⟩ ⟨d0.le, by linarith⟩ dense
  generalize ∏ i ∈ A ∪ B, p i = P at bound dense
  have P0 : 0 < P := pos_of_mul_pos_right (by linarith : 0 < d * P) d0.le
  have small : τ * 8 ≤ τ * (y * (d * P)) :=
    mul_le_mul_of_nonneg_left (le_trans (by linarith) (le_mul_of_one_le_left (by positivity) hy)) (by linarith)
  have luck : 8 * y * τ * d ≤ βL * βR := by
    have survivors : 2 ^ 12 * y * τ * d ≤ #F := le_of_mul_le_mul_left (by linarith [hF.1]) y0
    exact le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right survivors P0.le]) P0
  linarith [mul_le_mul_of_nonneg_left luck y0.le]

end OneKey.Counting
