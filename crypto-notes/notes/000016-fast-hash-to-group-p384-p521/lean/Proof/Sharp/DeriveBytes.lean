import Proof.Sharp.Derive
import Proof.Decimal

/-! # DERIVE on bytes: the distance from both sides, and the game -/
namespace HashToGroup.Proof
open NistP Finset Game
open scoped Classical

/-- If the preimages of g dominate those of f by a factor c, then f is at most 1 - c |α| / |γ| further
from uniform than g. -/
theorem tv_le_of_le_fibre {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β]
    [Nonempty γ] {f : α → β} {g : γ → β} (c : ℕ) (h : ∀ y, c * fibre f y ≤ fibre g y) :
    tv f ≤ tv g + (1 - c * (Fintype.card α : ℝ) / Fintype.card γ) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hγ : (0 : ℝ) < Fintype.card γ := by exact_mod_cast Fintype.card_pos
  have hle : c * (Fintype.card α : ℝ) ≤ Fintype.card γ := by
    rw [← sum_fibre f, ← sum_fibre g]
    have := sum_le_sum fun y (_ : y ∈ univ) => h y
    rw [← mul_sum] at this
    exact_mod_cast this
  have hd : (c : ℝ) / Fintype.card γ ≤ 1 / Fintype.card α := by
    rw [div_le_div_iff₀ hγ hα]; linarith
  rw [tv_eq_sum_pos, tv_eq_sum_pos]
  calc ∑ y, max (1 / (Fintype.card β : ℝ) - (fibre f y : ℝ) / Fintype.card α) 0
      ≤ ∑ y, (max (1 / (Fintype.card β : ℝ) - (fibre g y : ℝ) / Fintype.card γ) 0
          + ((fibre g y : ℝ) - c * fibre f y) / Fintype.card γ) := by
        refine sum_le_sum fun y _ => ?_
        have h0 : (0 : ℝ) ≤ ((fibre g y : ℝ) - c * fibre f y) / Fintype.card γ :=
          div_nonneg (sub_nonneg.2 (by exact_mod_cast h y)) hγ.le
        have h1 := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (fibre f y))
        have h2 := le_max_left (1 / (Fintype.card β : ℝ) - (fibre g y : ℝ) / Fintype.card γ) 0
        have h3 := le_max_right (1 / (Fintype.card β : ℝ) - (fibre g y : ℝ) / Fintype.card γ) 0
        have h4 : ((fibre g y : ℝ) - c * fibre f y) / Fintype.card γ
            = fibre g y / Fintype.card γ - fibre f y * (c / Fintype.card γ) := by ring
        rw [mul_one_div] at h1
        exact max_le (by linarith) (by linarith)
    _ = _ := by
        rw [sum_add_distrib, ← sum_div, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_fibre,
          sum_fibre, sub_div, div_self hγ.ne']

variable {C : Curve} [C.Layout]

/-- The reduction of bytes changes the distance by at most 2 (2^k - p) / 2^k. -/
theorem abs_tv_fromBytes_sub_le (f : C.F × C.F → C.Point) :
    |tv (fromBytes f) - tv f| ≤ 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have h := tv_le_of_le_fibre (f := f) (g := fromBytes f)
    (2 ^ (8 * C.bytes - C.bits) * 2 ^ (8 * C.bytes - C.bits)) fun y => by
      have := card_le_card_of_injOn
        (s := (univ.filter fun a => f a = y) ×ˢ (univ : Finset (Pad C × Pad C)))
        (t := univ.filter fun b => fromBytes f b = y) encode
        (fun a ha => by
          simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
          rw [fromBytes_encode]; exact ha.1)
        encode_injective.injOn
      rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm] at this
      rw [fibre_eq, fibre_eq]; exact this
  have h1 : tv f ≤ tv (fromBytes f) + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
    refine h.trans (add_le_add_right (le_trans (le_of_eq ?_) one_sub_sq_le) _)
    rw [Fintype.card_prod, Fintype.card_prod, card_F]
    push_cast
    rw [card_bytes]; field_simp
  have h2 := tv_fromBytes_le f
  rw [abs_le]; constructor <;> linarith

/-- DERIVE on uniform bytes is at distance |trace| / 4p from uniform, up to 25 / p and
2 (2^k - p) / 2^k. -/
theorem abs_tv_derive_sub_le (k : Consts C) :
    |tv (derive k) - |(trace C : ℝ)| / (4 * C.p)| ≤ 25 / C.p + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have h1 := abs_tv_fromBytes_sub_le k.mapMixed
  rw [← tv_derive, k.tv_mapMixed] at h1
  exact (abs_sub_le _ _ _).trans (add_le_add h1 k.abs_tv_mapCore_sub_le) |>.trans_eq (add_comm _ _)

/-! ## Numbers -/

private theorem upper (C : Curve) (a d : ℕ) (hd : 0 < d)
    (h : (((trace C).natAbs + 100) * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ a * (4 * C.p * 2 ^ C.bits)) :
    |(trace C : ℝ)| / (4 * C.p) + (25 / C.p + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)) ≤ a / d := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast [Nat.cast_sub C.p_upper.le, Nat.cast_natAbs] at h'
  rw [← div_le_div_iff₀ (by positivity) (by exact_mod_cast hd)] at h'
  refine le_trans (le_of_eq ?_) h'
  field_simp; ring

private theorem lower (C : Curve) (a d : ℕ) (hd : 0 < d)
    (h : a * (4 * C.p * 2 ^ C.bits) + (100 * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ (trace C).natAbs * 2 ^ C.bits * d) :
    (a : ℝ) / d ≤ |(trace C : ℝ)| / (4 * C.p) - (25 / C.p + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)) := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast [Nat.cast_sub C.p_upper.le, Nat.cast_natAbs] at h'
  rw [← le_sub_iff_add_le, ← sub_mul, ← div_le_div_iff₀ (by exact_mod_cast hd) (by positivity)] at h'
  refine h'.trans_eq ?_
  field_simp; ring

private theorem between (k : Consts C) (a d : ℕ) (hd : 0 < d)
    (h1 : a * (4 * C.p * 2 ^ C.bits) + (100 * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ (trace C).natAbs * 2 ^ C.bits * d)
    (h2 : (((trace C).natAbs + 100) * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ (a + 1) * (4 * C.p * 2 ^ C.bits)) :
    (a : ℝ) / d ≤ tv (derive k) ∧ tv (derive k) ≤ (a + 1 : ℕ) / d := by
  have h := abs_le.1 (abs_tv_derive_sub_le k)
  have := lower C a d hd h1
  have := upper C (a + 1) d hd h2
  constructor <;> linarith

omit [C.Layout] in
private theorem bound (k : Consts C) (a d : ℕ) (hd : 0 < d)
    (h : (((trace C).natAbs + 100) * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ a * (4 * C.p * 2 ^ C.bits)) :
    tv k.mapMixed + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) ≤ a / d := by
  have h1 := upper C a d hd h
  have h2 := abs_le.1 k.abs_tv_mapCore_sub_le
  rw [k.tv_mapMixed]; linarith

private theorem jointDist_bytes (k : Consts C) (hp : C.p % 8 = 7) (a d i j : ℕ) (hd : 0 < d)
    (h : (((trace C).natAbs + 100) * 2 ^ C.bits + 8 * C.p * (2 ^ C.bits - C.p)) * d
      ≤ a * (4 * C.p * 2 ^ C.bits))
    (ht : (((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ j + 5 / C.n ≤ 1 / 2 ^ i)
    (h2 : (2 ^ C.bits + j * (2 ^ C.bits - C.p) * 2 ^ i) * d ≤ 1 * (2 ^ i * 2 ^ C.bits)) :
    jointDist (derive k) (toBytes k.attemptBytes j) ≤ (a + 1 : ℕ) / d := by
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  push_cast [Nat.cast_sub C.p_upper.le] at h3
  rw [← div_le_div_iff₀ (by positivity) (by exact_mod_cast hd)] at h3
  have e : ((2 : ℝ) ^ C.bits + j * (2 ^ C.bits - C.p) * 2 ^ i) / (2 ^ i * 2 ^ C.bits)
      = 1 / 2 ^ i + j * ((2 ^ C.bits - C.p) / 2 ^ C.bits) := by field_simp
  have := k.jointDist_bytes_le j
  have := k.jointDist_le hp j
  have := bound k a d hd h
  rw [Nat.cast_succ, add_div]
  linarith

/-- P-384: the distance on uniform bytes lies between 2^-196.177 and 2^-196.176. -/
theorem tv_derive_sharp_384 :
    tv (derive k384.toConsts) ∈ Set.Icc (2 ^ (-196.177 : ℝ)) (2 ^ (-196.176 : ℝ)) :=
  have h := between k384.toConsts 88456 (10 ^ 5 * 2 ^ 196) (by positivity) (by decide +kernel) (by decide +kernel)
  ⟨(rpow_le_div (m := 196177) (by norm_num) (by decide +kernel)).trans h.1,
    h.2.trans (div_le_rpow (m := 196176) (by norm_num) (by decide +kernel))⟩

/-- P-521: the distance on uniform bytes lies between 2^-264.494 and 2^-264.493. -/
theorem tv_derive_sharp_521 :
    tv (derive k521.toConsts) ∈ Set.Icc (2 ^ (-264.494 : ℝ)) (2 ^ (-264.493 : ℝ)) :=
  have h := between k521.toConsts 71019 (10 ^ 5 * 2 ^ 264) (by positivity) (by decide +kernel) (by decide +kernel)
  ⟨(rpow_le_div (m := 264494) (by norm_num) (by decide +kernel)).trans h.1,
    h.2.trans (div_le_rpow (m := 264493) (by norm_num) (by decide +kernel))⟩

/-! ## The game -/

/-- P-384, with a simulator whose coins are uniform bits: at most 2^-196.176. -/
theorem jointDist_bytes_sharp_384 :
    jointDist (derive k384.toConsts) (toBytes k384.toConsts.attemptBytes 256) ≤ 2 ^ (-196.176 : ℝ) :=
  ((jointDist_bytes _ (by decide +kernel) 88457 (10 ^ 5 * 2 ^ 196) 255 256
    (by positivity) (by decide +kernel) (tail_le P384 256 255 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)).trans (div_le_rpow (m := 196176) (by norm_num) (by decide +kernel)))

/-- P-521, with a simulator whose coins are uniform bits: at most 2^-264.493. -/
theorem jointDist_bytes_sharp_521 :
    jointDist (derive k521.toConsts) (toBytes k521.toConsts.attemptBytes 320) ≤ 2 ^ (-264.493 : ℝ) :=
  ((jointDist_bytes _ (by decide +kernel) 71020 (10 ^ 5 * 2 ^ 264) 319 320
    (by positivity) (by decide +kernel) (tail_le P521 320 319 (by decide +kernel) (by decide +kernel))
    (by decide +kernel)).trans (div_le_rpow (m := 264493) (by norm_num) (by decide +kernel)))

end HashToGroup.Proof
