import Vrf.Symmetric.Rows.Statement.Table
import Vrf.Symmetric.Rows.Proof.AnyKey
import Vrf.Vole.Proof.CompleteFigures
/-! # The chance that all counters fail, at the sets of the rows -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vole Fintype

/-- At least 512 of the 2^32 counters are valid on average. -/
def Ample (b d : ℕ) : Prop := 0 < d ∧ d * 2 ^ 9 ≤ 2 ^ (b - 96) ∧ b ≤ 128
instance (b d) : Decidable (Ample b d) := by unfold Ample; infer_instance
theorem pow_tiny {p : ℝ} (h : 490 / 2 ^ 32 ≤ p) (h1 : p ≤ 1) : (1 - p) ^ 2 ^ 32 ≤ 1 / 2 ^ 700 := by
  have l2 := Real.log_two_lt_d9
  calc (1 - p) ^ 2 ^ 32 ≤ Real.exp (-p) ^ 2 ^ 32 := pow_le_pow_left₀ (sub_nonneg.2 h1) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((2 ^ 32 : ℕ) * -p) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-((700 : ℕ) * Real.log 2)) := Real.exp_le_exp.2 (by push_cast; nlinarith)
    _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos, one_div]
theorem Ample.range {b d} (h : Ample b d) : 105 ≤ b ∧ 2 ^ 41 ≤ 2 ^ (b - 64) / d ∧ 2 ^ (b - 64) / d ≤ 2 ^ 64 := by
  obtain ⟨d0, a, u⟩ := h
  have l : 9 ≤ b - 96 := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ d0).trans a)
  refine ⟨by omega, (Nat.le_div_iff_mul_le d0).2 ?_, (Nat.div_le_self _ _).trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  rw [show b - 64 = 32 + (b - 96) by omega, pow_add, show 2 ^ 41 * d = 2 ^ 32 * (d * 2 ^ 9) by ring]
  exact Nat.mul_le_mul_left _ a
theorem Ample.small {b d} (h : Ample b d) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1 / 2 ^ 96) :
    (1 - (((2 ^ (b - 64) / d : ℕ) : ℝ) / 2 ^ 64 - c) * (1 - 1 / 2 ^ b)) ^ 2 ^ 32 ≤ 1 / 2 ^ 700 := by
  obtain ⟨l, lo, hi⟩ := h.range
  generalize 2 ^ (b - 64) / d = n at lo hi
  have s0 : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ 105 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two l)
  have s1 : (0 : ℝ) ≤ 1 / 2 ^ b := by positivity
  generalize (1 : ℝ) / 2 ^ b = s at s0 s1
  have lo' : (2 ^ 41 : ℝ) ≤ n := by exact_mod_cast lo
  have hi' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hi
  apply pow_tiny <;> nlinarith
theorem invalid_small {Γ : Gadget} {b d} (h : Ample b d) (hc : Nat.card Γ.Chal = 2 ^ b) :
    (1 - valid Γ (sizes b d) fun _ => True) ^ (sizes b d).counters ≤ 1 / 2 ^ 700 := by
  have e : Nat.card {c : Γ.Chal // c ≠ 0 ∧ True} = 2 ^ b - 1 := by
    simp only [and_true]
    rw [← hc, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_subtype_compl, card_subtype_eq]
  have := h.small le_rfl (by positivity)
  rw [valid, e, hc, Nat.cast_sub Nat.one_le_two_pow]
  simp only [sizes, min_eq_left h.range.2.2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rwa [sub_div, div_self (by positivity), ← sub_zero (_ / (2 : ℝ) ^ 64)]
theorem stuck_small (F : LeanForm) {b d} (h : Ample b d) (hc : Nat.card F.G.Chal = 2 ^ b) (hz : F.z = sizes b d) : F.faker.stuck ≤ 1 / 2 ^ 700 := by
  have : F.faker.stuck = (1 - valid F.G F.z fun _ => True) ^ F.z.counters := hashedStuck ..
  rw [this, hz]; exact invalid_small h hc
theorem Priced.chal {Γ : Gadget} {d c b s} (h : Priced Γ d c b s) : Nat.card Γ.Chal = 2 ^ b :=
  Nat.card_eq_fintype_card.trans (card_chal (sets_pos _ h.set) h.lead h.depth)
theorem times_le {x : ℝ} (h : x ≤ 1 / 2 ^ 700) : 2 ^ 256 * x ≤ 1 / 2 ^ 444 :=
  (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by rw [show 700 = 256 + 444 from rfl, pow_add]; field_simp)
theorem Correct.mono {Q : Type} {A : Q → Type} {S : Core.Scheme Q A} {E δ δ'} (h : Correct S E δ) (l : δ ≤ δ') : Correct S E δ' :=
  ⟨h.errs, fun U d A => (h.gaps U d A).trans l⟩
theorem many_le {n : ℕ} {x : ℝ} (h : x ≤ 1 / 2 ^ 700) : n * x ≤ n / 2 ^ 700 := (mul_le_mul_of_nonneg_left h n.cast_nonneg).trans_eq (mul_one_div ..)
end Vrf.Symmetric.Rows
