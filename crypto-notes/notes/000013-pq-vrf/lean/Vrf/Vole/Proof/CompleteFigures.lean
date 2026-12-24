import Vrf.Vole.Proof.CompleteHashed
/-! # The chance that all counters fail, in numbers -/
namespace Vrf.Vole
open Classical Common
open scoped ENNReal
theorem pow_small {p : ℝ} (h : 905 / 2 ^ 32 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ 1 / 2 ^ 1300 := by
  have l2 := Real.log_two_lt_d9
  calc (1 - p) ^ 2 ^ 32 ≤ Real.exp (-p) ^ 2 ^ 32 := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((2 ^ 32 : ℕ) * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((1300 : ℕ) * Real.log 2)) := Real.exp_le_exp.2 (by push_cast; nlinarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
theorem stallFigures : StallFigures := fun b d hb hb' hd hd' => by
  have lo : 2 ^ 45 / 9 ≤ 2 ^ (b - 64) / d := Nat.div_le_div (Nat.pow_le_pow_right two_pos (by omega)) hd' hd.ne'
  have hi : 2 ^ (b - 64) / d ≤ 2 ^ 64 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  generalize 2 ^ (b - 64) / d = n at lo hi
  have big : (2 : ℝ) ^ 109 ≤ 2 ^ b := pow_le_pow_right₀ one_le_two hb
  have pos : (0 : ℝ) < 2 ^ b := by positivity
  have s0 : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ 109 := one_div_le_one_div_of_le (by positivity) big
  have s1 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  rw [sub_div, div_self pos.ne']
  generalize (1 : ℝ) / 2 ^ b = s at s0 s1
  have lo' : (3909374676536 : ℝ) ≤ n := by exact_mod_cast lo
  have hi' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  rw [Nat.cast_sub (by omega)]
  push_cast
  constructor <;> apply pow_small <;> nlinarith
theorem leanFigure : LeanFigure := fun G z b d q hb hb' hd hd' hc h1 h2 h3 h4 => by
  have hi : 2 ^ (b - 64) / d ≤ 2 ^ 64 := (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
  have e : Nat.card {c : G.Chal // c ≠ 0 ∧ True} = 2 ^ b - 1 := by
    simp only [and_true]
    rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have := (stallFigures b d hb hb' hd hd').1
  rw [stall, valid, e, hc, h1, h2, h3, h4, min_eq_left hi, Nat.cast_sub Nat.one_le_two_pow]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  calc _ ≤ (2 ^ 256 : ℝ) * (1 / 2 ^ 1300) :=
        mul_le_mul (by exact_mod_cast min_le_right _ _) this (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _) (by positivity)
    _ = _ := by rw [show 1300 = 256 + 1044 from rfl, pow_add]; field_simp
theorem mean_each_all {β : Type} (p : PMF β) (E : β → Prop) (n : ℕ) :
    mean (each n fun _ => p) (fun v => ind (∀ i, E (v i))) = mean p (fun b => ind (E b)) ^ n := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, Fin.forall_fin_succ, ind_and, mean_mul, mean_mul_const, ih, pow_succ']
theorem hashedStuck : HashedStuck := fun S R X T e C sa co d n short o path => by
  rw [← ENNReal.toReal_ofReal (invalid_nonneg short), ← ENNReal.toReal_pow, ← mean_invalid, ← mean_each_all, ← unif_pi, mean_ind]
  simp only [Faker.stuck, hashedFaker, Option.map_eq_none_iff, List.find?_eq_none, List.mem_finRange, forall_const, decide_eq_true_eq]
  congr!
end Vrf.Vole
