import ThresholdCircuits.Simulation.Modulo
import ThresholdCircuits.Shrink.Mosaic
import ThresholdCircuits.Expansions.Truncation

/-!
# The program adds up the accepted terms of a mosaic

Validity and acceptance are linear inequalities in the totals of the labels, so the program can test them. It also tests
that its input stands for the power of 2 in front of the term. If that power is out of range, then the term is an
integer or tiny. So if a function expands into the mosaic, then the program has nearly the same weighted sum, modulo 1.
-/

noncomputable section

namespace ThresholdCircuits.Simulation

open Finset Counters Classical
open Nat (ofBits)

variable {F : Frame} {Branch Check : Type} [Fintype Branch] [Fintype Check]

/-- In the branch `b`, the region `v` has the children `child b v`. All regions of a branch use the same formulas. -/
abbrev Frame.layout (F : Frame) (child : Branch → F.V → F.Child → F.Top) (place : Branch → F.V → F.Place → Bool) :
    Layout ((F.Top → F.Own → Bool) × Bits F.w) Branch F.V where
  Kind := Branch
  View := F.View
  Cell _ := F.Child × (F.Own ⊕ Fin F.w) ⊕ F.Place
  kind b _ := b
  view b v ω := (fun c => Sum.elim (ω.1 (child b v c)) ω.2, place b v)
  cells _ := F.cells

/-- The checks of a mosaic, two tests for each of `n` rounds, and two for the exponent. -/
abbrev Tests (Check : Type) (n : ℕ) : Type := (Check ⊕ Fin n × Bool) ⊕ Bool

variable {child : Branch → F.V → F.Child → F.Top} {place : Branch → F.V → F.Place → Bool}
  (M : Mosaic (F.layout child place) F.act Check F.N F.B) (n e H : ℕ)

/-- The branch `b` of a mosaic with `n` rounds, whose value is to be divided by `2 ^ e`. -/
@[reducible] def mosaicRun (b : Branch) : Run F (Tests Check n) where
  Label := M.Label
  child := child b
  place := place b
  entry := M.entry b
  length := M.length
  degree := M.degree
  length_le := M.length_le
  short := M.short b
  stat l
    | .inl (.inl k) => M.check l k
    | .inl (.inr (r, true)) => -(M.counters l r .place + exponent 0 r (M.counters l))
    | .inl (.inr (r, false)) => -M.counters l r .weight
    | .inr s => (bif s then 1 else -1) * (exponent 0 n (M.counters l) + F.N * (Fintype.card F.Gen * (M.length l + 1)))
  least
    | .inl (.inl k) => M.least b k
    | .inl (.inr (_, true)) => H - e + 1
    | .inl (.inr (_, false)) => -(2 * F.w)
    | .inr s => (bif s then 1 else -1) * (e - F.reserved (Tests Check n))
  inner := Sum.elim (Sum.elim 0 fun p => bif p.2 then 1 else 0) fun s => bif s then -1 else 1
  outer := Sum.elim 0 fun s => bif s then 1 else -1

/-- A term passes if it is valid and accepted, and the input stands for its exponent. -/
theorem passes_iff (b : Branch) (X X' : Bits F.w) (d : F.V → M.Label) : (mosaicRun M n e H b).Passes X X' d ↔
    (M.Valid b d ∧ Accepted n (ofBits X + e - H) (2 * F.w) (∑ v, M.counters (d v))) ∧
      ofBits X' = ofBits X + e - exponent 0 n (∑ v, M.counters (d v)) -
        (F.reserved (Tests Check n) + (mosaicRun M n e H b).written d : ℕ) := by
  simp only [Run.Passes, Sum.forall, Prod.forall, Bool.forall_bool, Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false,
    Pi.zero_apply, zero_mul, zero_add, Accepted, Fin.forall_iff, exponent_sum, Finset.sum_apply, Run.written]
  push_cast
  simp only [← mul_sum, sum_neg_distrib, sum_add_distrib]
  exact and_congr (and_congr .rfl (forall₂_congr fun r _ => by omega)) (by omega)

variable {H}

/-- The program gives an accepted term its due weight, unless that weight is an integer or below `2 ^ (-H)`. -/
theorem weight_close (middle : 2 * H = 2 ^ F.w) (b : Branch) (X : Bits F.w) (d : F.V → M.Label)
    (room : F.reserved (Tests Check n) + (mosaicRun M n e H b).written d ≤ H) :
    ∃ z : ℤ, |(if M.Valid b d ∧ Accepted n (ofBits X + e - H) (2 * F.w) (∑ v, M.counters (d v))
      then 2 ^ (exponent 0 n (∑ v, M.counters (d v)) - (ofBits X + e - H)) else 0) -
        (mosaicRun M n e H b).weight H X d - z| ≤ 2 ^ (-H : ℤ) := by
  have passes := (passes_iff M n e H b X · d)
  have pos : (0 : ℝ) ≤ 2 ^ (-H : ℤ) := by positivity
  rw [Run.weight]
  generalize F.reserved (Tests Check n) + (mosaicRun M n e H b).written d = W at passes room ⊢
  generalize ∑ v, M.counters (d v) = κ at passes ⊢
  split_ifs with h
  swap
  · rw [sum_eq_zero fun X' _ => by exact ite_eq_right fun p => h ((passes X').1 p).1]
    exact ⟨0, le_of_eq_of_le (by simp) pos⟩
  rw [sum_word _ (fun X' => (passes X').trans (and_iff_right h)) fun a => 2 ^ (H - a - W), ← middle,
    show H - (ofBits X + e - exponent 0 n κ - W) - W = exponent 0 n κ - (ofBits X + e - H) by ring]
  split_ifs with inRange
  · exact ⟨0, le_of_eq_of_le (by simp) pos⟩
  obtain tiny | whole := lt_or_ge (exponent 0 n κ - (ofBits X + e - H)) 0
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero, sub_zero, sub_zero, abs_of_pos (by positivity)]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le whole
    exact ⟨2 ^ p, le_of_eq_of_le (by simp [hp]) pos⟩

/-- Errors modulo 1 add up. -/
theorem exists_sum_close {α : Type} [Fintype α] {x y ε : α → ℝ} (h : ∀ a, ∃ z : ℤ, |x a - y a - z| ≤ ε a) :
    ∃ z : ℤ, |∑ a, x a - ∑ a, y a - z| ≤ ∑ a, ε a := by
  choose z h using h
  refine ⟨∑ a, z a, ?_⟩
  rw [Int.cast_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => h a)

/-- **The branches of a mosaic add up to the weighted sum of the function that it represents,** modulo 1 and up to an
error of less than one half. -/
theorem weighted_close {f : Bits F.w → ℤ} {L : ℕ} {ξ : F.Top → F.Own → Bool} (middle : 2 * H = 2 ^ F.w)
    (expands : ∀ X, Expands n (f X) (fun t : M.Term => ∑ v, M.counters (t.2 v).1) (M.value (ξ, X)) 1)
    (room : ∀ b d, F.reserved (Tests Check n) + (mosaicRun M n e H b).written d ≤ H)
    (mass : ∀ X, ∑ t : M.Term, |tileValue F.act (M.tile t.1 (ξ, X)) t.2| ≤ 2 ^ L)
    (hL : L + 2 * F.w ≤ H) (hn : n + 1 < H) :
    ∃ z : ℤ, |weighted H (fun X => f X / 2 ^ e) - ∑ b, (mosaicRun M n e H b).total H ξ - z| < 1 / 2 := by
  let part (X : Bits F.w) (t : M.Term) : ℝ :=
    (mosaicRun M n e H t.1).weight H X (fun v => (t.2 v).1) * tileValue F.act (M.tile t.1 (ξ, X)) t.2
  have term (X : Bits F.w) (t : M.Term) : ∃ z : ℤ,
      |(if Accepted n (ofBits X + e - H) (2 * F.w) (∑ v, M.counters (t.2 v).1) then
        2 ^ (exponent 0 n (∑ v, M.counters (t.2 v).1) - (ofBits X + e - H)) * (M.value (ξ, X) t : ℝ) else 0) -
        part X t - z| ≤ 2 ^ (-H : ℤ) * |(tileValue F.act (M.tile t.1 (ξ, X)) t.2 : ℝ)| := by
    obtain ⟨z, close⟩ := weight_close M n e middle t.1 X (fun v => (t.2 v).1) (room ..)
    refine ⟨z * tileValue F.act (M.tile t.1 (ξ, X)) t.2,
      le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right close (abs_nonneg _))⟩
    rw [← abs_mul, sub_mul, sub_mul, Int.cast_mul, Mosaic.value]
    refine congrArg (|· - _ - _|) ?_
    split_ifs <;> first | rfl | tauto | simp
  have each (X : Bits F.w) : ∃ z : ℤ,
      |2 ^ (H - ofBits X : ℤ) * (f X / 2 ^ e) - ∑ t, part X t - z| ≤ (n + 1) * 2 ^ (-(2 * F.w) : ℤ) := by
    obtain ⟨z, truncated⟩ := (expands X).truncate (ofBits X + e - H) (2 * F.w)
    obtain ⟨z', outOfRange⟩ := exists_sum_close (term X)
    have tiny : (2 : ℝ) ^ (-H : ℤ) * 2 ^ L ≤ 2 ^ (-(2 * F.w) : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    rw [← mul_sum] at outOfRange
    replace outOfRange := outOfRange.trans ((mul_le_mul_of_nonneg_left (mod_cast mass X) (by positivity)).trans tiny)
    rw [show -(ofBits X + e - H : ℤ) = H - ofBits X - e by ring, zpow_sub₀ two_ne_zero (_ - _), zpow_natCast,
      div_mul_eq_mul_div, mul_div_assoc] at truncated
    refine ⟨z + z', ?_⟩
    rw [abs_le] at truncated outOfRange ⊢
    rw [Int.cast_add]
    constructor <;> linarith only [truncated.1, truncated.2, outOfRange.1, outOfRange.2]
  rw [show ∑ b, (mosaicRun M n e H b).total H ξ = ∑ X, ∑ t, part X t from
    sum_comm.trans (sum_congr rfl fun X _ => (Fintype.sum_prod_type (part X)).symm)]
  refine (exists_sum_close each).imp fun z close => close.trans_lt ?_
  have hn : (n + 1 : ℝ) < H := mod_cast hn
  have H0 : (0 : ℝ) < H := lt_trans (by positivity) hn
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← middle, nsmul_eq_mul, zpow_neg,
    show (2 : ℝ) ^ (2 * F.w : ℤ) = (2 * H) ^ 2 by norm_cast; rw [middle, pow_mul'], ← mul_assoc, ← div_eq_mul_inv,
    div_lt_iff₀ (by positivity)]
  push_cast
  linarith only [mul_lt_mul_of_pos_left hn H0]

end ThresholdCircuits.Simulation
