import CliqueToHypergraph.Circuits.Tactic

/-!
# The binary digits of an easy number are easy

A digit is the parity of an integer part. Reducing the coefficients of an easy function modulo 2 does not change this
parity, and leaves so few possible integer parts that we can compare with each. So the solver is given the exact digits
of its input, however far from the point they are.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {X : Type} [Bits X] {s W : ℕ} {f : X → ℝ}

theorem EasyReal.exists_mod_two (h : EasyReal s f) :
    ∃ g : X → ℝ, EasyReal s g ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 2 * s ∧ ∃ k : ℤ, f x = g x + (2 * k : ℤ) := by
  classical
  obtain ⟨ι, _, a, p, few, easy, e⟩ := h
  refine ⟨_, ⟨ι, _, fun i => 2 * Int.fract (a i / 2), p, few, easy, fun _ => rfl⟩, fun x => ?_⟩
  simp only [e, ← sum_filter]
  refine ⟨sum_nonneg fun i _ => mul_nonneg zero_le_two (Int.fract_nonneg _), ?_, ∑ i with p i x, ⌊a i / 2⌋, ?_⟩
  · refine (sum_le_sum fun i _ => mul_le_of_le_one_right zero_le_two (Int.fract_lt_one (a i / 2)).le).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 ((card_le_univ _).trans few)) zero_le_two
  · push_cast
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Int.fract]; ring

theorem EasyReal.odd_floor (h : EasyReal s f) : Easy ((s + 1) * (34 * (s + 3) ^ 4 + 3)) fun x => ⌊f x⌋ % 2 = 1 := by
  obtain ⟨g, hg, reduced⟩ := h.exists_mod_two
  refine ((Easy.any fun j : Fin (s + 1) => ((EasyReal.const ((2 * j.val + 1 : ℤ) : ℝ)).le hg).and
    (hg.lt (.const (((2 * j.val + 1 : ℤ) : ℝ) + 1)))).congr fun x => ?_).mono (le_of_eq ?_)
  · obtain ⟨low, high, k, e⟩ := reduced x
    have low := Int.floor_nonneg.2 low
    have high : ⌊g x⌋ ≤ 2 * s := by exact_mod_cast (Int.floor_le (g x)).trans high
    simp only [← Int.floor_eq_iff, e, Int.floor_add_intCast]
    exact ⟨fun odd => ⟨⟨(⌊g x⌋ / 2).toNat, by omega⟩, by dsimp only; omega⟩, fun ⟨j, hj⟩ => by omega⟩
  · rw [Fintype.card_fin]; ring

/-- Writing an easy number in binary. -/
theorem EasyReal.numeral (W : ℕ) (h : EasyReal s f) : LocalCirc (fun x => Numeral.of W (f x))
    (17 * (s + 1 + 2) ^ 4 + (20 * (2 * s + 2) ^ 5 + 1) * (34 * (20 * (2 * s + 2) ^ 5 + 3) ^ 4 + 3)) := by
  refine localCirc_pair (h.lt (.const 0)).localCirc (.pi fun j => ?_)
  refine ((h.abs.const_mul (2 ^ W)).div_const (2 ^ j.val : ℕ)).odd_floor.localCirc.congr fun x => ?_
  have nonneg : 0 ≤ ⌊2 ^ W * |f x| / (2 ^ j.val : ℕ)⌋ := Int.floor_nonneg.2 (by positivity)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide, ← Nat.floor_div_natCast, ← Int.floor_toNat, mul_comm |f x|]
  omega

/-- Reading a number in binary. -/
theorem EasyReal.value {b : X → Numeral W} (h : LocalCirc b s) :
    EasyReal (((s + 3) * 4 + 1) * (2 * W * (s + 1) + 1)) fun x => (b x).value := by
  have digits := EasyReal.sum univ fun j : Fin (2 * W) =>
    .indicator (.bit (localCirc_apply (IsProj.id.snd.comp_local h) j)) (2 ^ j.val / 2 ^ W)
  rw [Fintype.card_fin] at digits
  exact (EasyReal.ite (.bit (IsProj.id.fst.comp_local h)) (.const (-1)) (.const 1)).mul digits

end CliqueToHypergraph
