import BlackBoxHypothesis.ImpagliazzoWigderson.Enumeration
import BlackBoxHypothesis.ImpagliazzoWigderson.Generator
import Shared.Complexity.Circuit.Bridge
import Shared.LinearAlgebra.GrowthTactic

/-!
# The theorem of Impagliazzo and Wigderson (Theorem 3.2)

The paper cites this theorem. It is proved here so that nothing has to be assumed.

To make the `j`-th discrepancy set, take the truth table of the hard language at the length `j b`, for a large constant `b`. Its
multilinear extension is mildly hard on average (`MildHardness`), and so looks partly random (`HardCore`). That gives a generator
with `2 ^ j` output bits and a seed of `O(j)` bits (`Designs`, `Shifts`, `Generator`). The set lists its outputs (`Enumeration`).
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography Filter

namespace ImpagliazzoWigderson

/-- All strings of `O(j)` bits can be listed in time `2 ^ O(j)`. -/
theorem listed_bits {ι : ℕ → Type} [∀ j, Coded (ι j)] [∀ j, Fintype (ι j)] (hι : Listed (budget id) ι) (c : ℕ)
    (length : ∀ j, Fintype.card (ι j) = c * j) : Listed (budget id) fun j => ι j → F2 :=
  .tables hι (ptime_two_pow.pbound.two_pow_of_le_mul c fun j => (length j).le)

/-- For a large constant `b`, the hard language at the length `j b` has no circuit of size `(2 ^ j) ^ 50`, and yet its truth table
can be written down in time `2 ^ O(j)`. -/
theorem exists_hard_tables (h : ERequiresExponentialCircuits) :
    ∃ (b : ℕ) (f : ∀ j, (Fin j → Str b) → F2), PTime (budget id) f ∧ ∀ᶠ j in atTop, ¬HasCirc (f j) ((2 ^ j) ^ 50) := by
  classical
  obtain ⟨L, inE, c, pos, hard⟩ := h
  obtain ⟨n₀, hard⟩ := eventually_atTop.1 hard
  obtain ⟨b, large⟩ := exists_nat_gt (50 / c)
  have b_pos : 0 < b := by exact_mod_cast (by positivity : (0 : ℝ) < 50 / c).trans large
  let word (j : ℕ) (x : Fin j → Str b) : List Bool :=
    List.ofFn fun t : Fin (j * b) => F2.toBool (x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
  refine ⟨b, fun j x => F2.ofBool (decide (word j x ∈ L)), ?_, ?_⟩
  · have level := ptime_level
    have write : PTime (ext (budget id) fun j => Fin j → Str b) fun p => word p.1 p.2 := by
      simp only [word]
      polytime
    have time : PTime (ext (budget id) fun j => Fin j → Str b) fun p => 2 ^ (word p.1 p.2).length :=
      (ptime_two_pow_mul b).weaken.congr fun p => by simp [word, mul_comm]
    exact .lam (.words level ptime_two_pow.pbound)
      (.f2OfBool (.decide ((mem_E_iff.1 inE).pull (fun p : Σ j, Fin j → Str b => word p.1 p.2) (write.pair time))))
  · filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with j long j_pos circ
    have small : HasCirc (atLength L (j * b)) ((2 ^ j) ^ 50) :=
      (circ.comp_proj (f := fun (y : Fin (j * b) → Bool) i k => F2.ofBool (y (finProdFinEquiv (i, k))))
        (by fun_prop)).toBool.congr fun y => by
          simp only [atLength, word, F2.toBool_ofBool, Prod.mk.eta, Equiv.apply_symm_apply]
    refine (hard (j * b) (long.trans (Nat.le_mul_of_pos_right j b_pos)) _ small.inSize).not_gt ?_
    rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    push_cast
    linarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ pos).1 large) (Nat.cast_pos.2 j_pos : (0 : ℝ) < j)]

/-- **Step 1.** There are functions of `O(j)` bits, computable in time `2 ^ O(j)`, that are mildly hard for size `(2 ^ j) ^ 46`. -/
theorem exists_mildlyHard_tables (h : ERequiresExponentialCircuits) : ∃ (a : ℕ) (g : ∀ j, Str (a * j) → F2),
    PTime (budget id) g ∧ ∀ᶠ j in atTop, MildlyHard (g j) ((2 ^ j) ^ 46) (1 / (4 * 2 ^ j)) := by
  obtain ⟨b, f, table, hard⟩ := exists_hard_tables h
  have level := ptime_level
  have arguments := table.listed
  obtain ⟨place, hplace⟩ := Listed.exists_equiv (e := budget id) (ι := fun j => Fin j × Str b) (κ := fun j => Fin (2 ^ b * j))
    (by ptime) (by ptime) (by simp [mul_comm])
  refine ⟨2 ^ b, fun j => extension (place j) (f j), .lam (listed_bits (by ptime) (2 ^ b) (by simp)) ?_, ?_⟩
  · unfold extension
    ptime
  have large : ∀ᶠ j : ℕ in atTop, 8 * (b * j) + 10 ≤ 2 ^ j ∧ 2 ^ b * j * (b + 1) + 1 ≤ 2 ^ j := by growth
  filter_upwards [hard, large] with j hard ⟨votes, wiring⟩
  refine mildlyHard_extension (place j) (f j) le_rfl fun circ => hard (circ.mono ?_)
  generalize 2 ^ j = M at votes wiring ⊢
  have lower (a : ℕ) (lt : a < 50 := by norm_num) : M ^ a * 3 ≤ M ^ 50 :=
    (Nat.mul_le_mul_left _ (by omega : 3 ≤ M)).trans (Nat.pow_le_pow_right (by omega) lt)
  calc _ ≤ M * (M * (M ^ 46 + M)) + M ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))) (Nat.pow_le_pow_left (by omega) 3)
    _ ≤ M ^ 50 := by linarith only [lower 3, lower 48]

/-- **Step 2.** Such functions give generators with seeds of `O(j)` bits, and so explicit discrepancy sets. -/
theorem exists_explicit_of_mildlyHard {a : ℕ} {g : ∀ j, Str (a * j) → F2} (table : PTime (budget id) g)
    (hard : ∀ᶠ j in atTop, MildlyHard (g j) ((2 ^ j) ^ 46) (1 / (4 * 2 ^ j))) : ∃ A : DiscrepancySets, A.IsExplicit := by
  have level := ptime_level
  have length : PTime (budget id) fun j => a * j := by ptime
  -- Each of the `2 ^ j` output bits makes `2 ^ (4 j)` calls.
  have width : PTime (budget id) fun j => 4 * j := by ptime
  have columns : Listed (budget id) fun j => Str (4 * j) := listed_bits (.fin width) 4 (by simp)
  obtain ⟨D, hD, design⟩ := exists_ptime_design (r := fun j => j) (.prod (.fin ptime_two_pow) columns) length (.const (2 * a))
    fun j => by linarith [j.zero_le]
  have seeds : Listed (budget id) fun j => ShiftKey (a * j) (4 * j) × NisanWigderson.Seed (a * j) (2 * a) :=
    .prod (.prod (listed_bits (by ptime) (a + 4) (by simp [add_mul])) (listed_bits (.fin length) a (by simp)))
      (listed_bits (by ptime) (a * (2 * a + 1)) (by simp [mul_right_comm]))
  refine exists_explicit_of_generator (fun j => generator (g j) (D j)) (.lam seeds <|
    ptime_generator length.weaken ptime_two_pow.weaken width.weaken (columns.pull _ ptree_ext) table.weaken hD.weaken .var) ?_
  have large : ∀ᶠ j : ℕ in atTop, a * j + 32 ≤ 2 ^ j := by growth
  filter_upwards [hard, large] with j hard large
  have tables : Fintype.card (Fin (2 ^ j) × Str (4 * j)) * 2 ^ j = (2 ^ j) ^ 6 := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring
  have cast : (2 : ℝ) ^ j = (2 ^ j : ℕ) := by push_cast; rfl
  rw [cast] at hard ⊢
  exact pseudorandom_generator hard (tables ▸ design j) (pow_mul' ..) (by omega) (by omega)

end ImpagliazzoWigderson

/-- **Theorem 3.2** (Impagliazzo and Wigderson). -/
theorem exists_explicit_discrepancySets (h : ERequiresExponentialCircuits) : ∃ A : DiscrepancySets, A.IsExplicit :=
  let ⟨_, _, table, hard⟩ := ImpagliazzoWigderson.exists_mildlyHard_tables h
  ImpagliazzoWigderson.exists_explicit_of_mildlyHard table hard

end BlackBoxHypothesis
