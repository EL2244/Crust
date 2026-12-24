import Vrf.Vole.Endings.Witness.One
/-! # A hashed salt of 128 bits: the level that each t reaches -/
noncomputable section
namespace Vrf.Vole.Witness
open Classical Common Fintype

/-- The term for shared salts counts the statements that are hashed. At t = 4 it is below 2^-18 for 2^100 of them and above 1 for
2^104. At t = 12 it is below 2^-8 for 2^120. -/
theorem share_levels : (∀ k ≤ 2 ^ 100, (k.choose 5 : ℝ) / 2 ^ 512 ≤ 1 / 2 ^ 18) ∧ 1 < ((2 ^ 104 : ℕ).choose 5 : ℝ) / 2 ^ 512 ∧
    ∀ k ≤ 2 ^ 120, (k.choose 13 : ℝ) / 2 ^ 1536 ≤ 1 / 2 ^ 8 := by
  have up (k m r : ℕ) (h : k ≤ m) : (k.choose r : ℝ) ≤ (m : ℝ) ^ r / r.factorial :=
    (Nat.choose_le_pow_div r k).trans (by gcongr)
  refine ⟨fun k h => le_trans (div_le_div_of_nonneg_right (up k _ 5 h) (by positivity)) ?_, ?_,
    fun k h => le_trans (div_le_div_of_nonneg_right (up k _ 13 h) (by positivity)) ?_⟩
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (2 ^ 100) ^ 5 * 2 ^ 18 ≤ 1 * (Nat.factorial 5 * 2 ^ 512))
  · refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (Nat.pow_le_choose 5 _) (by positivity))
    rw [div_div, one_lt_div (by positivity)]
    exact_mod_cast (by decide +kernel : Nat.factorial 5 * 2 ^ 512 < (2 ^ 104 + 1 - 5) ^ 5)
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : (2 ^ 120) ^ 13 * 2 ^ 8 ≤ 1 * (Nat.factorial 13 * 2 ^ 1536))
@[reducible] def twelve : Whole := { ref with t := 12 }
/-- The set of ref.py for Ascon, with twelve guesses for a query. The error is below 1/6 for N ≤ 2^120. -/
theorem twelve_hides (Q : Type) (RQ : Q → Type) (E : Env Q RQ) (B) (q n : ℕ) (f : B.Fits q n)
    (h : q + 2 * n * nv twelve.S twelve.R ≤ 2 ^ 120) :
    (twelve.systemAt refEnd refOuter.hiding).slack (Nizk.rom E Pt.law) B ≤ 1 / 6 := by
  have bits (k : ℕ) : (card (Bits (Fin k)) : ℝ) = 2 ^ k := by simp [ZMod.card]
  have rate := of_many twelve refEnd refOuter (s := 173) (by decide) many_fit (fun _ _ => trivial) (by
    generalize h : @card twelve.G.Chal (_) = n
    rw [h.symm.trans ref_bits]; norm_num)
  refine (wholeEndHidesShort twelve _ _ _ _ _ _ _ (2 ^ 256) () ref_ok ((directCases _ _).2 _) exact₁.1 (Real.high_graded _)
    rfl rfl rfl (by decide) (by positivity) (bits 256).ge (le_trans (by rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by norm_num))
    (congrArg (· ^ 11) (bits 256)).ge) Q RQ E B q n f).trans ?_
  have m : min ((2 : ℝ) ^ card twelve.Tail) (card twelve.Seed : ℝ) = 2 ^ 128 :=
    (min_eq_right ((bits 128).trans_le (pow_le_pow_right₀ one_le_two (show 128 ≤ card (Fin 832) by simp)))).trans (bits 128)
  have s : (card twelve.z.Salt : ℝ) ^ twelve.t = 2 ^ 1536 := (congrArg (· ^ 12) (bits 128)).trans (by rw [← pow_mul])
  have v : 1 ≤ nv twelve.S twelve.R := le_add_left (by decide)
  have s0 : 0 ≤ (twelve.fakerAt refEnd).stuck := ENNReal.toReal_nonneg
  have r := rate.1
  simp only [m, s, show twelve.t + 1 = 13 from rfl]
  generalize nv twelve.S twelve.R = c at *
  generalize (twelve.fakerAt refEnd).stuck = y at *
  clear rate m s f B
  have k : q + n ≤ 2 ^ 120 := le_trans (by nlinarith) h
  have a := share_levels.2.2 _ k
  have n' : (n : ℝ) ≤ 2 ^ 120 := by exact_mod_cast le_of_add_le_right k
  have h' : (q + 2 * n * c : ℝ) ≤ 2 ^ 120 := by exact_mod_cast h
  calc _ ≤ 3 * (12 : ℕ) * (2 ^ 120 : ℝ) / 2 ^ 128 + 1 / 2 ^ 8 + 2 ^ 120 * (1 / 2 ^ 173) + 4 * (2 ^ 120) ^ 2 / 2 ^ 256 := by gcongr
    _ ≤ _ := by norm_num
end Vrf.Vole.Witness
