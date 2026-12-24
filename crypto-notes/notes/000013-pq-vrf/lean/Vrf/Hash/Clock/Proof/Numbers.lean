import Vrf.Hash.Clock.Statement
import Vrf.Hash.Clock.Proof.Chains
import Common.Tools.Calls
import Common.Tools.Law
import Quantum.Lift.Proof.Gains
/-! The page's numbers, the count of the verifier's hashes, and the bounds at the two kinds of thief. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

theorem numbers : Numbers := by
  refine ⟨fun g => ⟨?_, ?_, ?_⟩, ?_, fun g => ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [Shape.clash, Shape.N, Shape.tries, Shape.checks, eights, singles, Chains.bytes, Chains.top, Chains.sum,
      Chains.L] <;> first | rfl | norm_num
theorem pointwise : Pointwise := by
  rintro Q Msg R S win (x | x) u h
  · exact ⟨call x, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
  · cases h

/-- The sum in forfeit and its divisor, cleared of denominators. -/
def lost (w : ℕ) : ℕ := ∑ k ∈ Finset.range (w + 2), (Nat.descFactorial (w + 1) k / k.factorial) * 999 ^ (w + 1 - k) * (k - 8)
def wins (w : ℕ) : ℕ := 1000 ^ w * (w + 1)
theorem lost_bounds : 0 < wins 1023 ∧ wins 1023 ^ 2 < 2 ^ 39 * lost 1023 ^ 2 ∧ 2 ^ 19 * lost 1023 < wins 1023 := by decide +kernel
theorem forfeit_eq (w : ℕ) : forfeit (w + 1) 8 (1 / 1000) = lost w / wins w := by
  have e : ∀ k ∈ Finset.range (w + 1 + 1), ((w + 1).choose k : ℝ) * (1 / 1000) ^ k * (1 - 1 / 1000) ^ (w + 1 - k) * (k - 8 : ℕ) =
      ((Nat.descFactorial (w + 1) k / k.factorial * 999 ^ (w + 1 - k) * (k - 8) : ℕ) : ℝ) / 1000 ^ (w + 1) := fun k hk => by
    have : (1000 : ℝ) ^ (w + 1) = 1000 ^ k * 1000 ^ (w + 1 - k) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hk; omega
    rw [← Nat.choose_eq_descFactorial_div_factorial, this, show (1 - 1 / 1000 : ℝ) = 999 / 1000 by norm_num, div_pow, div_pow, one_pow]
    push_cast; field_simp
  have f : ∀ S : Finset (Fin (w + 1)), S.card - min S.card 8 = S.card - 8 := fun _ => by omega
  have g := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin (w + 1))))
    fun k => (1 / 1000 : ℝ) ^ k * (1 - 1 / 1000) ^ (w + 1 - k) * (k - 8 : ℕ)
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at g
  simp only [forfeit, f]
  rw [g, Finset.sum_congr rfl e, ← Finset.sum_div, ← Nat.cast_sum, div_div, wins]
  congr 1; push_cast; ring
theorem forfeits : Forfeits := by
  obtain ⟨p, a, b⟩ := lost_bounds
  rw [Forfeits, forfeit_eq 1023]
  generalize wins 1023 = x, lost 1023 = y at *
  have p : (0 : ℝ) < x := by exact_mod_cast p
  have a : (x : ℝ) ^ 2 < 2 ^ 39 * (y : ℝ) ^ 2 := by exact_mod_cast a
  have b : (2 : ℝ) ^ 19 * y < x := by exact_mod_cast b
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, show (-19.5 * (2 : ℕ) : ℝ) = -(39 : ℕ) by norm_num,
      Real.rpow_neg two_pos.le, Real.rpow_natCast, div_pow, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ (by positivity)]
    exact a
  · rw [show (-19 : ℝ) = -(19 : ℕ) by norm_num, Real.rpow_neg two_pos.le, Real.rpow_natCast, div_lt_iff₀ p,
      lt_inv_mul_iff₀ (by positivity)]
    exact b

theorem Shape.clash_le (s : Shape) : s.clash ≤ 1 / 2 ^ 128 := by
  have a : (2 : ℝ) ^ s.h ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two s.hg.2
  have b : (2 : ℝ) ^ (s.h - s.a) ≤ 2 ^ 27 := pow_le_pow_right₀ one_le_two ((Nat.sub_le ..).trans s.hg.2)
  calc s.clash ≤ ((2 ^ 27) ^ 2 + (2 ^ 27) ^ 2) / 2 ^ 256 := by unfold Shape.clash; gcongr
    _ ≤ _ := by norm_num
theorem Shape.checks_ge (s : Shape) : (1022 : ℝ) ≤ s.checks := by
  exact_mod_cast (by have := s.c.steps_ge; unfold Shape.checks; omega : 1022 ≤ s.checks)
theorem bound_counted (s : Shape) (q : ℕ) : s.bound (.counted q) = (3 * q + s.checks + 2) / 2 ^ 128 + s.clash := by
  simp only [Shape.bound, Gains.counted, add_zero, Nat.cast_one, Nat.cast_zero, one_mul]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
theorem counted_of (h : FromRule) : Counted := fun s X Msg Pk Aux _ _ e other pk off A q hA => by
  have k := (Lifting.bothWays _ _ _ _ _ _ (h s X Msg Pk Aux e other pk off)).1 A q hA
  replace k := k.trans_eq (bound_counted s q)
  refine ⟨k, k.trans ((add_le_add_right s.clash_le _).trans ?_)⟩
  have := s.checks_ge
  rw [← add_div]; gcongr; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
theorem bound_quantum (s : Shape) (q d c : ℕ) : s.bound (.quantum q d c) ≤
    ((√(s.checks + c) + 2 * √(d * q)) ^ 2 + (2 * √(1 + c) + 4 * √(d * q)) ^ 2) / 2 ^ 128 + s.clash := by
  simp only [Shape.bound, Gains.quantum, Nat.cast_one, Nat.cast_zero, one_mul, zero_add]
  generalize hμ : (1 / 2 ^ 128 : ℝ) = μ
  have p : 0 ≤ μ := by rw [← hμ]; positivity
  have e1 : √(s.checks * μ + c * μ) = √(s.checks + c) * √μ := by rw [← add_mul, Real.sqrt_mul (by positivity)]
  have e2 : √(μ + c * μ) = √(1 + c) * √μ := by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have e3 : √(d * q * μ) = √(d * q) * √μ := Real.sqrt_mul (by positivity) _
  have e4 : √((√(1 + c) * √μ + 2 * (√(d * q) * √μ)) ^ 2 + μ + c * μ) ≤ (√(1 + c) * √μ + 2 * (√(d * q) * √μ)) + √(1 + c) * √μ := by
    have : μ + c * μ = (√(1 + c) * √μ) ^ 2 := by rw [← e2, Real.sq_sqrt (by positivity)]
    rw [add_assoc, this]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg (by positivity : 0 ≤ √(1 + c : ℝ) * √μ) (by positivity : 0 ≤ √(1 + c : ℝ) * √μ + 2 * (√(d * q) * √μ))]⟩
  rw [e1, e2, e3, div_eq_mul_one_div, hμ]
  have e5 : μ = √μ ^ 2 := (Real.sq_sqrt p).symm
  have e6 : (√((√(1 + c) * √μ + 2 * (√(d * q) * √μ)) ^ 2 + μ + c * μ) + 2 * (√(d * q) * √μ)) ^ 2 ≤
      ((2 * √(1 + c) + 4 * √(d * q)) * √μ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have e7 : ∀ a b : ℝ, (a ^ 2 + b ^ 2) * μ = (a * √μ) ^ 2 + (b * √μ) ^ 2 := fun a b => by rw [mul_pow, mul_pow, ← e5]; ring
  rw [e7, add_mul]; linarith [e6, mul_assoc 2 √(d * q : ℝ) √μ ▸ le_refl ((√(s.checks + c) * √μ + 2 * √(d * q : ℝ) * √μ) ^ 2)]
theorem twenty (s : Shape) {q d : ℕ} (c : ℕ) (l : d ≤ q) :
    (√(s.checks + c) + 2 * √(d * q)) ^ 2 + (2 * √(1 + c) + 4 * √(d * q)) ^ 2 ≤ (20 * (q + c + s.checks) ^ 2 : ℝ) := by
  have n := s.checks_ge
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a : √(d * q : ℝ) ≤ q := Real.sqrt_le_iff.2 ⟨q0, by rw [sq]; gcongr⟩
  have b : √(s.checks + c : ℝ) ≤ s.checks + c := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have b' : √(1 + c : ℝ) ≤ s.checks + c := (Real.sqrt_le_sqrt (by linarith)).trans b
  calc _ ≤ (2 * (q + c + s.checks : ℝ)) ^ 2 + (4 * (q + c + s.checks)) ^ 2 := by gcongr <;> linarith
    _ = _ := by ring
theorem superposed_of (h : FromRule) : Superposed := fun s X Msg Pk Aux _ _ e other pk off A q d c hA => by
  have k := ((Lifting.bothWays _ _ _ _ _ _ (h s X Msg Pk Aux e other pk off)).2 A q d c hA).1.trans (bound_quantum s q d c)
  refine ⟨k, fun l => ?_⟩
  have n := s.checks_ge
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have k := k.trans (add_le_add_left (div_le_div_of_nonneg_right (twenty s c l) (by positivity)) _)
  refine ⟨k, k.trans ((add_le_add_right s.clash_le _).trans ?_)⟩
  rw [← add_div]; gcongr; nlinarith
theorem upper_le (s : Shape) : ((2 * 2 ^ (s.h - s.g) + (s.h - s.g) : ℕ) : ℝ) ≤ 2 ^ 29 := by
  have := s.hg.2
  have := Nat.pow_le_pow_right two_pos (show s.h - s.g ≤ 27 by omega)
  exact_mod_cast (by omega : 2 * 2 ^ (s.h - s.g) + (s.h - s.g) ≤ 2 ^ 29)
theorem hungFigures_of (h : Hung) : HungFigures := fun s X Msg Pk Aux _ _ e t other pk dis off off' => by
  obtain ⟨-, a, b⟩ := h s X Msg Pk Aux e t other pk dis off off'
  have v := s.checks_ge
  have u := upper_le s
  have z := s.clash_le
  generalize 2 * 2 ^ (s.h - s.g) + (s.h - s.g) = n at a b u
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  refine ⟨fun A q hA => ?_, fun A q d c hA l => ?_⟩
  · have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
    by_cases w : (2 : ℝ) ^ 126 ≤ q
    · exact (Env.pr_le_one ..).trans ((one_le_div (by positivity)).2 (by linarith))
    refine (a A q hA).trans ?_
    rw [bound_counted]
    simp only [Gains.counted, Nat.cast_one, one_mul]
    have : (q + n : ℝ) * (q + n - 1) ≤ (q + 2 ^ 29) * (2 ^ 126 + 2 ^ 29) := by
      have := mul_le_mul (show (q + n : ℝ) ≤ q + 2 ^ 29 by linarith) (show (q + n : ℝ) ≤ 2 ^ 126 + 2 ^ 29 by linarith) (by positivity)
        (by positivity)
      linarith
    have : (q + n : ℝ) * (q + n - 1) ≤ q * (2 ^ 126 + 2 ^ 30) + 2 ^ 58 := by nlinarith
    linarith
  · have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
    have c0 : (0 : ℝ) ≤ c := c.cast_nonneg
    have l' : (d : ℝ) ≤ q := by exact_mod_cast l
    have k := (bound_quantum s q d c).trans (add_le_add_left (div_le_div_of_nonneg_right (twenty s c l) (by positivity)) _)
    have k' := (b A q d c hA).1
    simp only [Gains.quantum, Nat.cast_one, mul_one, show max (2 - 1 : ℝ) 0 = 1 by norm_num, one_mul] at k k'
    have r : √(2 * (d + c) * (q + c) : ℝ) ≤ 2 * (q + c) := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    generalize hT : (q + c + s.checks : ℝ) = T at k
    have T0 : 1022 ≤ T := by linarith
    by_cases w : (2 : ℝ) ^ 62 ≤ T
    · exact (Env.pr_le_one ..).trans ((one_le_div (by positivity)).2 (by nlinarith))
    have f : (2 * √(2 * (d + c) * (q + c) : ℝ) + n) ^ 2 * ((q + c + n) * (1 / 2 ^ 256)) ≤ (2 ^ 30 * T) ^ 2 * (2 ^ 63 * (1 / 2 ^ 256)) := by
      gcongr <;> linarith
    have : 1 ≤ T ^ 2 := by nlinarith
    linarith
end Vrf.Hash.Clock
