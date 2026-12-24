import DecodingToLWE.Statements
import DecodingToLWE.Tools.Enlarging
import DecodingToLWE.Translation.RegularSecrets
import DecodingToLWE.Translation.Stages

/-! # The three statements on subset sum, in both forms

Binary-Lists, Long-Lists and Short-Lists are stated with real exponents and one size of the lists, and are used with integer
exponents and all larger sizes. The two forms agree because more lists and longer lists are harder (Lemma 7.1). -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography Filter
variable {𝒜 : Attackers} {u w e k : ℕ} {x : ℝ}

/-! ## Real and integer exponents -/

private theorem ceil_rpow_le (two : 2 ≤ u) (k₀ : k ≠ 0) (h : u ^ k ≤ w ^ e) (small : x * e ≤ k) : ⌈(u : ℝ) ^ x⌉₊ ≤ w := by
  have e₀ : e ≠ 0 := by rintro rfl; exact absurd h (not_le.2 (Nat.one_lt_pow k₀ two))
  refine Nat.ceil_le.2 (le_of_pow_le_pow_left₀ e₀ w.cast_nonneg ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul u.cast_nonneg]
  refine (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) small).trans ?_
  rw [Real.rpow_natCast]; exact_mod_cast h

private theorem le_ceil_rpow (two : 2 ≤ u) (large : k ≤ x * e) : u ^ k ≤ ⌈(u : ℝ) ^ x⌉₊ ^ e := by
  have := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega : 1 ≤ u)) large
  rw [Real.rpow_mul u.cast_nonneg, Real.rpow_natCast, Real.rpow_natCast] at this
  exact_mod_cast this.trans (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) e)

private theorem ceil_rpow_pos (two : 2 ≤ u) : 0 < ⌈(u : ℝ) ^ x⌉₊ := by positivity

/-- Every `e` has an ε for which `u ≤ w ^ e` gives at least u ^ ε lists. -/
private theorem exists_real_exponent (e : ℕ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ε * e ≤ 1 ∧ ∀ {u w : ℕ}, 2 ≤ u → u ≤ w ^ e → ⌈(u : ℝ) ^ ε⌉₊ ≤ w := by
  have pos : (0 : ℝ) < e + 2 := by positivity
  have small : 1 / (e + 2 : ℝ) * e ≤ 1 := by rw [one_div_mul_eq_div, div_le_one pos]; linarith
  exact ⟨1 / (e + 2), ⟨by positivity, (div_lt_one pos).2 (by linarith [e.cast_nonneg (α := ℝ)])⟩, small, fun two many =>
    ceil_rpow_le two one_ne_zero ((pow_one _).trans_le many) (small.trans Nat.cast_one.ge)⟩

/-- Every ε has an `e` for which u ^ ε lists satisfy `u ≤ w ^ e`. -/
private theorem exists_integer_exponent {ε : ℝ} (range : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ e : ℕ, 1 ≤ ε * e ∧ ∀ {u : ℕ}, 2 ≤ u → u ≤ ⌈(u : ℝ) ^ ε⌉₊ ^ e ∧ ⌈(u : ℝ) ^ ε⌉₊ ≤ u := by
  obtain ⟨e, large⟩ := exists_nat_ge (1 / ε)
  rw [div_le_iff₀ range.1, mul_comm] at large
  exact ⟨e, large, fun two => ⟨(pow_one _).ge.trans (le_ceil_rpow two (Nat.cast_one.trans_le large)),
    ceil_rpow_le (k := 1) (e := 1) two one_ne_zero le_rfl (by push_cast; linarith [range.2])⟩⟩

/-! ## Circuits and programs -/

section
variable {q a w₀ b₀ b : ℕ} [NeZero q] [Bits (ZMod q)] [NeZero b]

/-- From one size of the lists, against circuits, to all larger polynomial sizes, against programs. -/
private theorem to_programs (unary : UnarySize (ZMod q) q) (two : 2 ≤ u) (hq : q ≤ u ^ (a + 1)) (size : w * b ≤ u ^ a)
    (h : 𝒜.DecisionHard (subsetSum q u w₀ b₀) (u ^ ((a + 1) * 30 * 100)) (1 / (u ^ ((a + 1) * 30 * 100) : ℕ)))
    (w₀_pos : 0 < w₀) (more : w₀ ≤ w) (b₀_pos : 0 < b₀) (longer : b₀ ≤ b) :
    letI := 𝒜.subroutines; ProgramHard (subsetSumIn (Fin u → ZMod q) (Fin w) (ZMod b)).adv (u ^ a) := by
  letI := 𝒜.subroutines
  have : NeZero b₀ := ⟨b₀_pos.ne'⟩
  have level : u ^ a ≤ u ^ (a + 1) := by poly
  have hu : u ≤ u ^ (a + 1) := by poly
  rw [pow_mul, pow_mul] at h
  generalize u ^ (a + 1) = K at *
  have hw : w ≤ K := (Nat.le_mul_of_pos_right _ (by omega)).trans (size.trans level)
  have hb : b ≤ K := (Nat.le_mul_of_pos_left _ (by omega)).trans (size.trans level)
  have lists := Attackers.programHard_subsetSum unary w₀_pos (by omega) hq hu (by omega) (by omega) h
  exact lists.subsetSum_mono le_rfl (by simpa using more) (by simpa using longer) (Nat.pow_pos (by omega)) (by poly)

/-- And back. -/
private theorem to_circuits (unary : UnarySize (ZMod q) q) (two : 2 ≤ u) (pos : 0 < w) (hq : q ≤ u ^ (a + 1))
    (size : w * b ≤ u ^ (a + 1)) (le : k ≤ a + 1)
    (h : letI := 𝒜.subroutines; ProgramHard (subsetSumIn (Fin u → ZMod q) (Fin w) (ZMod b)).adv (u ^ ((a + 1) * 2000))) :
    𝒜.DecisionHard (subsetSum q u w b) (u ^ k) (1 / (u ^ k : ℕ)) := by
  rw [pow_mul] at h
  have level : u ^ k ≤ u ^ (a + 1) := by poly
  exact (Attackers.decisionHard_regularSum unary pos (by rw [ZMod.card]) (by poly) hq (by poly) size h).mono level
    (one_div_nat_le (Nat.pow_pos (by omega)) level)

end

/-! ## The three statements -/

theorem BinaryLists.forPrograms (h : BinaryLists 𝒜) : @BinaryListsForPrograms 𝒜.subroutines := fun e a => by
  obtain ⟨ε, range, -, enough⟩ := exists_real_exponent e
  refine eventually_atTop.1 ?_
  filter_upwards [h ε range ((a + 1) * 30 * 100), eventually_ge_atTop 2] with u hard two w b _ many long size
  exact to_programs .f2 two (by poly) size hard (ceil_rpow_pos two) (enough two many) (by omega) long

theorem BinaryLists.ofPrograms (h : @BinaryListsForPrograms 𝒜.subroutines) : BinaryLists 𝒜 := fun ε range k => by
  obtain ⟨e, -, lists⟩ := exists_integer_exponent range
  filter_upwards [eventually_atTop.2 (h e ((k + 2 + 1) * 2000)), eventually_ge_atTop 2] with u hard two
  have : NeZero u := ⟨by omega⟩
  obtain ⟨many, few⟩ := lists two
  exact to_circuits (a := k + 2) .f2 two (ceil_rpow_pos two) (by poly) (by poly) (by omega) (hard _ u many le_rfl (by poly))

theorem LongLists.forPrograms {C : ℕ} (h : LongLists 𝒜 C) : @LongListsForPrograms 𝒜.subroutines C := fun e a => by
  obtain ⟨ε, range, -, enough⟩ := exists_real_exponent e
  refine eventually_atTop.1 ?_
  filter_upwards [h ε range a ((a + 1) * 30 * 100), eventually_ge_atTop 2] with u hard two J w b _ hQ many long size
  exact to_programs (.zmod _) two (by poly) size (hard J hQ) (ceil_rpow_pos two) (enough two many) (Nat.pow_pos (by omega)) long

theorem LongLists.ofPrograms {C : ℕ} (h : @LongListsForPrograms 𝒜.subroutines C) : LongLists 𝒜 C := fun ε range c k => by
  obtain ⟨e, -, lists⟩ := exists_integer_exponent range
  filter_upwards [eventually_atTop.2 (h e ((k + c + C + 1) * 2000)), eventually_ge_atTop 2] with u hard two J hQ
  have : NeZero (u ^ C) := ⟨(Nat.pow_pos (by omega)).ne'⟩
  obtain ⟨many, few⟩ := lists two
  exact to_circuits (a := k + c + C) (.zmod _) two (ceil_rpow_pos two) (by poly) (by poly) (by omega)
    (hard J _ (u ^ C) (by poly) many le_rfl (by poly))

theorem ShortLists.forPrograms (h : ShortLists 𝒜) : @ShortListsForPrograms 𝒜.subroutines := fun e a => by
  obtain ⟨ε, range, small, enough⟩ := exists_real_exponent e
  refine eventually_atTop.1 ?_
  filter_upwards [h ε range a ((a + 1) * 30 * 100), eventually_ge_atTop 2] with u hard two J w b _ hQ many long size
  exact to_programs (.zmod _) two (by poly) size (hard J hQ) (ceil_rpow_pos two) (enough two many) (ceil_rpow_pos two)
    (ceil_rpow_le two e.succ_ne_zero long (by push_cast; linarith))

theorem ShortLists.ofPrograms (h : @ShortListsForPrograms 𝒜.subroutines) : ShortLists 𝒜 := fun ε range c k => by
  obtain ⟨e, large, lists⟩ := exists_integer_exponent range
  filter_upwards [eventually_atTop.2 (h e ((k + c + 2 + 1) * 2000)), eventually_ge_atTop 2] with u hard two J hQ
  have : NeZero ⌈(u : ℝ) ^ (1 + ε)⌉₊ := ⟨(ceil_rpow_pos two).ne'⟩
  obtain ⟨many, few⟩ := lists two
  have short : ⌈(u : ℝ) ^ (1 + ε)⌉₊ ≤ u ^ 2 :=
    ceil_rpow_le (k := 2) (e := 1) two two_ne_zero (pow_one _).ge (by push_cast; linarith [range.2])
  exact to_circuits (a := k + c + 2) (.zmod _) two (ceil_rpow_pos two) (by poly) (by poly) (by omega)
    (hard J _ _ (by poly) many (le_ceil_rpow two (by push_cast; linarith)) (by poly))

end DecodingToLWE
