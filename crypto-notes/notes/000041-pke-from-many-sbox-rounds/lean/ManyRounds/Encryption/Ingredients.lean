import ManyRounds.Cipher.Rounds
import ManyRounds.Encryption.Levels
import ManyRounds.Encryption.Unpredictable
import ManyRounds.HintProblem
import ManyRounds.SumOfProducts
import ThreeXors.Statements.LocalGenerators

/-! # The two ingredients, at all large scales

Each theorem has a polynomial and a subexponential half. -/

noncomputable section
namespace ManyRounds
open Pke Filter Classical
open BlockCiphers.LargeSBoxes (UnpredictableSumAt UnpredictableSums)
open ThreeXors (polynomialSize subexponentialSize HintHardPolynomially HintHardSubexponentially)

/-- For all large u, some design with r rounds resists N^e known plaintexts and circuits of size 2^(level u). -/
def Resists (r D e : ℕ) (level : ℕ → ℕ) : Prop :=
  ∀ᶠ u in atTop, ∃ C : Design D u, KPA (C.cipher r) ((4 ^ u) ^ e) (2 ^ level u)

variable {r D : ℕ}

theorem hard_hints (rounds : 2 ≤ r) (wide : 300 * r ≤ D) :
    ((∀ J, Resists r D (5 * D * r) (J * ·)) → HintHardPolynomially) ∧
    ∀ s > 0, Resists r D (5 * D * r) (fun u => 2 ^ (u / s)) → ∃ s' > 0, HintHardSubexponentially s' := by
  obtain ⟨F, pos, hard⟩ := hint_problem_is_hard r rounds D wide
  have main {level L : ℕ → ℕ} (resists : Resists r D (5 * D * r) level)
      (fits : ∀ᶠ y in atTop, F * (L y + y) ≤ 2 ^ (y / F) ∧ ∀ u, y ≤ F * u → F * (L y + y) ≤ level u) :
      ∃ y₀, ∀ y ≥ y₀, ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ L y) := by
    obtain ⟨u₀, resists⟩ := eventually_atTop.1 resists
    refine eventually_atTop.1 ?_
    filter_upwards [hard, fits, eventually_ge_atTop (F * u₀)] with y hard fits large
    refine hintIsHard_iff.1 (hard _ fits.1 fun u near _ => ?_)
    obtain ⟨C, secure⟩ := resists u (Nat.le_of_mul_le_mul_left (large.trans near) pos)
    exact ⟨C, secure.mono le_rfl (Nat.pow_le_pow_right two_pos (fits.2 u near))⟩
  refine ⟨fun resists j => main (L := (j * ·)) (resists (F * (j + 1) * F)) ?_,
    fun s s_pos resists => ⟨F * s * 2, by positivity, main (L := fun y => 2 ^ (y / (F * s * 2))) resists ?_⟩⟩
  · filter_upwards [eventually_le_two_pow_div (F * (j + 1)) pos] with y h
    rw [show F * (j * y + y) = F * (j + 1) * y by ring]
    exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans h,
      fun u near => (Nat.mul_le_mul_left _ near).trans (Nat.mul_assoc _ _ _).ge⟩
  · filter_upwards [eventually_le_two_pow_div F (Nat.mul_pos pos s_pos)] with y h
    rw [← Nat.div_div_eq_div_mul y F s] at h
    exact ⟨h.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)),
      fun u near => h.trans (Nat.pow_le_pow_right two_pos (Nat.div_le_div_right (Nat.div_le_of_le_mul near)))⟩

/-- At a large enough width, a bit of the ciphertext is a sum of 2^z products of k = 2^J lookups at z bits each, and it is
hard to predict from 2^(ρz) examples. Here z is about au, where a is about 4D²/k. -/
theorem unpredictable_sums (rounds : 1 ≤ r) {J : ℕ} (factors : 1 ≤ J) : ∀ᶠ D in atTop, ∀ a ρ, 4 * D ^ 2 / 2 ^ J < a →
    0 < ρ → 2 * (ρ * a) < D ^ 2 →
    ((∀ J, Resists r D (ρ * a) (J * ·)) → ∀ j, UnpredictableSums (2 ^ J) ρ 0 (polynomialSize j)) ∧
    ∀ s > 0, Resists r D (ρ * a) (fun u => 2 ^ (u / s)) →
      UnpredictableSums (2 ^ J) ρ 0 (subexponentialSize (a * s * 2)) := by
  filter_upwards [few_products rounds factors, eventually_ge_atTop 1] with D sum D_pos a ρ narrow ρ_pos birthday
  have a_pos : 0 < a := Nat.zero_lt_of_lt narrow
  have main {level : ℕ → ℕ} {Allowed : ℕ → ℕ → Prop} (resists : Resists r D (ρ * a) level)
      (fits : ∀ᶠ z in atTop, ∀ j, Allowed z j → j < level (z / a)) : UnpredictableSums (2 ^ J) ρ 0 Allowed := by
    obtain ⟨u₀, large⟩ := eventually_atTop.1 (sum.and resists)
    refine eventually_atTop.1 ?_
    filter_upwards [fits, eventually_ge_atTop ((u₀ + 4) * a)] with z fits z_large j allowed
    have u_large : u₀ + 4 ≤ z / a := (Nat.le_div_iff_mul_le a_pos).2 z_large
    have below := Nat.mul_div_le z a
    have above : z < 2 * a * (z / a) := lt_two_mul_mul_div (by omega)
    have size := fits j allowed
    generalize z / a = u at *
    obtain ⟨sum, C, secure⟩ := large u (by omega)
    obtain ⟨i, _⟩ := C.K.exists_bit_one
    let o : Idx (State D C.K) := ⟨fun _ => ⟨0, D_pos⟩, 0, i⟩
    obtain ⟨m, few, sum⟩ := sum C o
    have reads : 2 * (2 * u * D ^ 2) / 2 ^ J ≤ z := le_trans (Nat.div_le_of_le_mul (calc
      _ = 4 * D ^ 2 * u := by ring
      _ ≤ a * 2 ^ J * u := Nat.mul_le_mul_right u ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos J)).1 narrow).le
      _ = _ := by ring)) below
    refine unpredictableSumAt sum (few.trans (Nat.pow_le_pow_right two_pos reads)) reads
      ((secure.lookUniform.mono le_rfl (Nat.pow_lt_pow_right one_lt_two size)).hardToPredict ?_ ?_ o
        (Nat.pow_le_pow_right (i := 3) two_pos (le_trans (by omega) ((Nat.le_mul_of_pos_left u a_pos).trans below))))
    · rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
      exact Nat.pow_lt_pow_right one_lt_two ((Nat.mul_lt_mul_of_pos_left above ρ_pos).trans_eq (by ring))
    · rw [C.card_state]
      calc _ ≤ 4 ^ u * ((4 ^ u) ^ (ρ * a)) ^ 2 :=
            Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_right (i := 4) (by decide) (by omega)))
        _ ≤ _ := by rw [← pow_mul (4 ^ u), ← pow_succ']; exact Nat.pow_le_pow_right (by positivity) (by omega)
  refine ⟨fun resists j => main (resists ((j + 1) * (2 * a))) ?_, fun s s_pos resists => main resists ?_⟩
  · filter_upwards [eventually_ge_atTop a] with z large i (allowed : i ≤ j * z)
    rw [Nat.mul_assoc]
    exact (allowed.trans (Nat.mul_le_mul_right z j.le_succ)).trans_lt
      (Nat.mul_lt_mul_of_pos_left (lt_two_mul_mul_div (Nat.div_pos large a_pos)) j.succ_pos)
  · filter_upwards [eventually_le_two_pow_div 1 (Nat.mul_pos a_pos s_pos), eventually_ge_atTop 1]
      with z h large i (allowed : i ≤ 2 ^ (z / (a * s * 2)))
    rw [Nat.div_div_eq_div_mul]
    omega

end ManyRounds
