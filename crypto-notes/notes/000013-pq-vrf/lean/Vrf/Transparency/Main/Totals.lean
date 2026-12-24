import Vrf.Transparency.Main.Figures
import Vrf.Transparency.Main.Bytes
/-! # The bounds in numbers -/
set_option exponentiation.threshold 600
noncomputable section
namespace Vrf.Transparency
/-- The terms of `zkErr` for salts and counters, at two proofs a salt. -/
theorem zkErr_two (c r q n : ℕ) (hc : 2 ^ 20 ≤ c) (hn : n ≤ 2 ^ 40) : ∃ x : ℝ, 0 ≤ x ∧ x ≤ n / 2 ^ 159 ∧
    zkErr (padded 8 9 106 c 2) r q n = 2 * q / 2 ^ 128 + x + 4 * (q + 2 * n * (90752 + 2 * r)) ^ 2 / 2 ^ 256 := by
  have h := (givingUp c 2 0 hc).1
  have h₀ : 0 ≤ (padded 8 9 106 c 2).faker.stuck := ENNReal.toReal_nonneg
  have n₀ : (0 : ℝ) ≤ n := n.cast_nonneg
  have k : (n.choose 3 : ℝ) ≤ n * (2 ^ 40) ^ 2 := by
    exact_mod_cast (Nat.choose_le_pow _ _).trans ((pow_succ' n 2).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)))
  refine ⟨n.choose 3 / (2 ^ 128) ^ 2 + n * (padded 8 9 106 c 2).faker.stuck, by positivity, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left h n₀; linarith
  · simp only [zkErr, (paddedSized _ _).2.2, show (padded 8 9 106 c 2).t = 2 from rfl]; push_cast; ring
theorem hidingFigure : HidingFigure := fun ν q hν => by
  obtain ⟨x, x₀, x₁, e⟩ := zkErr_two (2 ^ 20) (25 * ν + 608) (q + 2 ^ 40 * (2 * 2 ^ 20 + 50 * ν + 91968)) (2 ^ 40) le_rfl le_rfl
  have v : (ν : ℝ) ≤ 20 := by exact_mod_cast hν
  have v₀ : (0 : ℝ) ≤ ν := ν.cast_nonneg
  simp only [hiding2, e]; push_cast at *
  have s : (q + 2 ^ 40 * (2 * 2 ^ 20 + 50 * ν + 91968) + 2 * 2 ^ 40 * (90752 + 2 * (25 * ν + 608)) : ℝ) ^ 2 ≤ (q + 2 ^ 62) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have s₀ := sq_nonneg (q + 2 ^ 40 * (2 * 2 ^ 20 + 50 * ν + 91968) + 2 * 2 ^ 40 * (90752 + 2 * (25 * ν + 608)) : ℝ)
  constructor <;> linarith
theorem bytesFigure : BytesFigure := fun cap q hc => by
  have h := Bytes.givesUp cap (2 ^ 20) hc le_rfl (by norm_num)
  have h₀ : 0 ≤ ((Bytes.lookup (cap := cap) false 0 true).faker (2 ^ 20)).stuck := ENNReal.toReal_nonneg
  have k : ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) ≤ (2 ^ 40) ^ 3 := by exact_mod_cast Nat.choose_le_pow _ _
  have k₀ : (0 : ℝ) ≤ (2 ^ 40 : ℕ).choose (2 + 1) := Nat.cast_nonneg _
  simp only [Bytes.hiding2, Bytes.most]
  generalize ((2 ^ 40 : ℕ).choose (2 + 1) : ℝ) = x at *
  generalize ((Bytes.lookup (cap := cap) false 0 true).faker (2 ^ 20)).stuck = s at *
  have := q.cast_nonneg (α := ℝ)
  push_cast; constructor <;> nlinarith [sq_nonneg (q : ℝ)]
theorem theorem3Figure : Theorem3Figure := fun c t ν q n q' p εs hν s₀ s₁ => by
  have v : (ν : ℝ) ≤ 20 := by exact_mod_cast hν
  have := ν.cast_nonneg (α := ℝ); have := q.cast_nonneg (α := ℝ); have := n.cast_nonneg (α := ℝ)
  have := q'.cast_nonneg (α := ℝ); have := p.cast_nonneg (α := ℝ)
  have a : (q' + n : ℝ) * εs ≤ (q' + n) / 2 ^ 128 := (mul_le_mul_of_nonneg_left s₁ (by positivity)).trans_eq (by ring)
  simp only [bound3Few, bound3Known, bound3, extErr, (paddedSized _ _).2.2]; push_cast
  refine ⟨fun N h h' => ?_, fun M h h' => ?_, ?_⟩
  · have h₁ : (q + 2 ^ 17 * p + n : ℝ) ≤ N := by exact_mod_cast (by omega : q + 2 ^ 17 * p + n ≤ N)
    have h₂ : (q' + n : ℝ) ≤ N := by exact_mod_cast (by omega : q' + n ≤ N)
    have h₃ : (N : ℝ) ≤ 2 ^ 123 := by exact_mod_cast h'
    have b : (q + (0 + p) * (90752 + 2 * (39 * ν + 1110)) : ℝ) ≤ N := by nlinarith
    have d := (pow_le_pow_left₀ (by positivity) b 2).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left h₃ N.cast_nonneg))
    linarith
  · have h₁ : (q + q' + p + n : ℝ) ≤ M := by exact_mod_cast h
    have h₃ : (M : ℝ) ≤ 2 ^ 106 := by exact_mod_cast h'
    have b : (q + (0 + (p + 2 * (q' + n))) * (90752 + 2 * (39 * ν + 1110)) : ℝ) ≤ 189064 * M := by nlinarith
    have d := (pow_le_pow_left₀ (by positivity) b 2).trans ((mul_pow ..).trans_le (mul_le_mul_of_nonneg_left
      ((sq _).trans_le (mul_le_mul_of_nonneg_left h₃ M.cast_nonneg)) (by positivity)))
    linarith
  · have b : 185944 * (q' : ℝ) ≤ q + (0 + (p + 2 * (q' + n))) * (90752 + 2 * (39 * ν + 1110)) := by nlinarith
    have := sq_nonneg (q + (0 + (p + 2 * (q' + n))) * (90752 + 2 * (39 * ν + 1110)) : ℝ)
    have : 0 ≤ (q' + n : ℝ) * εs := by positivity
    linarith
theorem idealValue_holds : IdealValue := fun _ _ _ _ _ _ _ _ _ _ _ h s hp hm => (h.2 s hp).2.1 hm (Nat.zero_le _)
theorem stray_le (long : Bool) : (0 : ℝ) ≤ 2 ^ (128 + 8 * long.toNat) / 2 ^ 320 ∧ (2 : ℝ) ^ (128 + 8 * long.toNat) / 2 ^ 320 ≤ 1 / 2 ^ 184 := by
  cases long <;> norm_num
theorem theorem2Figure : Theorem2Figure := fun long ν p q m hν hm => by
  intro v b
  obtain ⟨lo, hi⟩ := hidingFigure ν q hν
  obtain ⟨k₀, k₁⟩ := stray_le long
  have w : (ν : ℝ) ≤ 20 := by exact_mod_cast hν
  have := ν.cast_nonneg (α := ℝ); have := q.cast_nonneg (α := ℝ); have := p.cast_nonneg (α := ℝ)
  have m₁ : (m : ℝ) ^ 2 ≤ (2 ^ 118) ^ 2 := pow_le_pow_left₀ m.cast_nonneg (by exact_mod_cast hm) 2
  have m₀ := sq_nonneg (m : ℝ)
  have e : ∑ _ : Bool, ∑ _ : Bool, ∑ test, ∑ _ : Fin 12, v test = 2.01 * (96 * p + 384 * (q + 2 ^ 40 * (2 * 2 ^ 20 + 50 * ν + 91968))) / 2 ^ 128 +
      96 * m ^ 2 / 2 ^ 318 := by simp [v, idealValue]; ring
  refine ⟨fun ε h hq => ?_, ?_⟩
  · have s := (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun two _ => Finset.sum_le_sum fun test _ =>
      Finset.sum_le_sum fun j _ => h b two test j).trans_eq e
    have q₁ : (q : ℝ) ≤ 2 ^ 117 := by exact_mod_cast (by omega : q ≤ 2 ^ 117)
    have : (q + 2 ^ 62 : ℝ) ^ 2 ≤ (2 ^ 117 + 2 ^ 63) * q + 2 ^ 124 := by nlinarith
    simp only [b, bound2]; push_cast; linarith
  · simp only [b, bound2, e]; push_cast; linarith
theorem theorem4Figure : Theorem4Figure := fun long c ν q n a q' p m N ε hν hc hn => by
  intro hashes b η h h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨x, x₀, x₁, e⟩ := zkErr_two c (39 * ν + 1110) hashes n hc hn
  obtain ⟨k₀, k₁⟩ := stray_le long
  have s := (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun test _ => Finset.sum_le_sum fun j _ => h b test j).trans_eq
    (show ∑ _ : Bool, ∑ test : Bool, ∑ _ : Fin 12, idealValue (p + if test then 8 * hashes else 0) m =
      2.01 * (48 * p + 192 * hashes) / 2 ^ 128 + 48 * m ^ 2 / 2 ^ 318 by simp [idealValue]; ring)
  have N₁ : (N : ℝ) ≤ 2 ^ 118 := by exact_mod_cast h₆
  have sq' {y : ℕ} (l : y ≤ N) : (y : ℝ) ^ 2 ≤ N * 2 ^ 118 :=
    (pow_le_pow_left₀ y.cast_nonneg (by exact_mod_cast l) 2).trans ((sq _).trans_le (mul_le_mul_of_nonneg_left N₁ N.cast_nonneg))
  have g₁ := sq' h₁; have g₂ := sq' h₂; have g₄ := sq' h₄
  have g₃ : (2 * (a * 12) * (q' + a * 12) : ℝ) ≤ 2 * (q' + 12 * a) ^ 2 := by nlinarith [a.cast_nonneg (α := ℝ), q'.cast_nonneg (α := ℝ)]
  have n₁ : (n : ℝ) ≤ N := by exact_mod_cast (by nlinarith : n ≤ N)
  have t₁ : (hashes : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_right ..).trans h₁
  have p₁ : (p : ℝ) ≤ N := by exact_mod_cast h₃
  have N₀ : (1 : ℝ) ≤ N := by exact_mod_cast h₅
  have main (z : ℝ) : b z ≤ 507 * N / 2 ^ 128 + z := by
    have : (hashes + 2 * n * (90752 + 2 * (39 * ν + 1110 : ℕ)) : ℝ) = (hashes + 2 * n * (78 * ν + 92972) : ℕ) := by push_cast; ring
    rw [this] at e
    simp only [b, bound4]; erw [e]; push_cast at g₂ ⊢; push_cast at g₁; linarith
  refine ⟨fun s' h' => (main _).trans ?_, fun s' h' => (main _).trans ?_, ?_⟩
  · have := h' true; have := h' false
    simp only [idealValue, Fintype.sum_bool] at *; linarith
  · have := (Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => Finset.sum_le_card_nsmul (Finset.range (62 * 10 ^ 8)) _ _ fun i _ => h' b i)
    simp only [Finset.card_range, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, η] at this
    push_cast at this; linarith
  · simp only [Finset.card_range, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, η]
    push_cast; linarith [p.cast_nonneg (α := ℝ)]
end Vrf.Transparency
