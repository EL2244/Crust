import MaxCutOneWay.Background.Exponential
import MaxCutOneWay.Cliques.Parameters
import MaxCutOneWay.Cliques.SideBySide
import MaxCutOneWay.Function.PolyTime

/-!
# One function for all sizes of cliques

The input of `n` bits is cut into about `log n` blocks, and the block number `h` goes to the function of
Construction 8.2 for cliques of `3 (h + 1)` vertices. Whatever `h` is, that function has only `n ^ (2 σ + o(1))` bits of
input and output, so for large `n` it fits in its block. The output is as long as the input, and therefore need not
state the length as the paper's does.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter
open Complexity (PTime PBound)

/-- An attacker on the function on strings is an attacker on the function itself. -/
theorem Broken.of_onStrings [Scale] [Model] {P : ℕ → Parameters} [Parameters.Tame P] {L : ℕ → ℕ} [Param L]
    {good : Filter ℕ} {δ e x : ℝ} (broken : Broken (fun N => (P N).onStrings (L N)) good e x) (length : Grows L e)
    (vertices : Grows (fun N => (P N).b) δ) (tables : 2 * δ ≤ e)
    (fits : ∀ᶠ N in good, (P N).inputLength ≤ L N ∧ (P N).outputLength ≤ L N) : Broken (fun N => (P N).f) good e x := by
  obtain ⟨A, cost, bound, param, grows, pos, succeeds⟩ := broken
  have input := Parameters.passable_input P vertices tables
  have output := Parameters.passable_output P vertices tables
  have strings : Readable (fun N => Str (L N)) e := .infer
  have asking := cost.comp ((local_resize output.readable strings).fast output.sized cost.input)
  have reading := asking.step (hZ := input.sized) (fun N _ z => resize (Fin (P N).copies → (P N).Seed) z)
    ((local_resize strings input.readable).comp Local.id.snd) le_rfl
  refine ⟨_, reading, bound, param, grows, pos, ?_⟩
  filter_upwards [succeeds, fits] with N succeeds fits
  exact succeeds.trans_eq ((P N).inversion_onStrings fits.1 fits.2 (A N))

attribute [local instance] Scale.polynomial

def blockLength (n : ℕ) : ℕ := n / logScale n

/-- **The function `F` of Theorem 10.1.** -/
def cliqueFunction (σ : ℚ) (n : ℕ) (z : Str n) : Str n :=
  sideBySide (fun h => (cliqueParameters σ h n).onStrings (blockLength n)) z

variable {σ : ℚ}

/-! ## It takes polynomial time -/

section
variable {α : Type} {e : α → Complexity.Tree} {h n : α → ℕ}

theorem ptime_logScale (hn : PTime e n) : PTime e fun a => logScale (n a) := ((PTime.const 2).log hn).addNat (.const 1)

variable (nonneg : (0 : ℝ) ≤ σ) (le_one : (σ : ℝ) ≤ 1)
include nonneg le_one

theorem ptime_approxPow (hn : PTime e n) : PTime e fun a => approxPow (n a) σ := by
  -- The exponent is rational, so the rounding is a division of integers.
  have bits : PTime e fun a => ⌊(σ * logScale (n a) : ℝ)⌋₊ :=
    (((PTime.const σ.num.toNat).mulNat (ptime_logScale hn)).divNat (.const σ.den)).congr fun _ =>
      floor_cast_mul (Rat.cast_nonneg.1 nonneg) _
  have short : PBound e fun a => (n a + 1) * 2 * 2 :=
    (((hn.addNat (.const 1)).mulNat (.const 2)).mulNat (.const 2)).pbound
  refine (PTime.const 2).powNat (bits.addNat (.const 1)) (short.of_le fun a => Nat.mul_le_mul_right 2 ?_)
  calc 2 ^ ⌊(σ * logScale (n a) : ℝ)⌋₊ ≤ 2 ^ logScale (n a) :=
        Nat.pow_le_pow_right two_pos (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) le_one))
    _ ≤ (n a + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.pow_log_le_add_one ..)

theorem computed_cliqueParameters (hh : PTime e h) (hn : PTime e n) :
    Parameters.Computed e fun a => cliqueParameters σ (h a) (n a) where
  k := (PTime.const 3).mulNat (hh.addNat (.const 1))
  a := (hn.divNat (ptime_approxPow nonneg le_one hn)).addNat (.const 1)
  b := ptime_approxPow nonneg le_one hn
  B := (ptime_logScale hn).addNat (.const 1)
  copies := (ptime_logScale hn).mulNat (ptime_logScale hn)

/-- One bit of the output takes polynomial time, even though the size of the cliques depends on its position. -/
theorem ptime_cliqueFunction {z : ∀ a, Str (n a)} {i : ∀ a, Fin (n a)} (hn : PTime e n) (hz : PTime e z)
    (hi : PTime e i) : PTime e fun a => cliqueFunction σ (n a) (z a) (i a) := by
  have length : PTime e fun a => blockLength (n a) := hn.divNat (ptime_logScale hn)
  have block : PTime e fun a => getBlock (blockLength (n a)) ((i a).val / blockLength (n a)) (z a) := by
    unfold getBlock
    ptime
  have parameters := computed_cliqueParameters nonneg le_one (hi.finVal.divNat length) hn
  exact PTime.orZero (.const 0) (parameters.onStrings block) (hi.finVal.modNat length)

theorem efficient_cliqueFunction : Efficient (cliqueFunction σ) :=
  efficient_iff.2 (PTime.lam (by ptime) (ptime_cliqueFunction nonneg le_one (by ptime) (by ptime) (by ptime)))

end

/-! ## An attacker on it is an attacker for every size of cliques -/

theorem eventually_le_blockLength {m : ℕ → ℕ} {a : ℝ} (grows : Grows m a) (lt : a < 1) :
    ∀ᶠ n in atTop, m n ≤ blockLength n :=
  ((Grows.mul (hf := grows) (hg := .logScale)).le 1 (by linarith)).mono fun _ le =>
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).2 (Nat.cast_le.1 (le.trans_eq (Real.rpow_one _)))

theorem Broken.of_cliqueFunction [Model] {good : Filter ℕ} {e x : ℝ} (broken : Broken (cliqueFunction σ) good e x)
    (large : good ≤ atTop) (nonneg : (0 : ℝ) ≤ σ) (short : 2 * (σ : ℝ) < 1) (one : 1 ≤ e)
    (evaluate : Fast e (cliqueFunction σ)) (h : ℕ) : Broken (fun n => (cliqueParameters σ h n).f) good e x := by
  have := cliqueParameters.tame h nonneg (by linarith)
  have : Param blockLength := inferInstanceAs (Param fun n => n / logScale n)
  have length : Grows (fun n => n) e := Grows.length.mono one
  have vertices := cliqueParameters.grows_b h nonneg
  -- For large `n` there is a whole block with the number `h`,
  have onBlock : Broken (fun n => (cliqueParameters σ h n).onStrings (blockLength n)) good e x := by
    refine Broken.component (n := fun n => n) (G := fun n h => (cliqueParameters σ h n).onStrings (blockLength n))
      broken large length evaluate h ?_
    filter_upwards [eventually_le_blockLength (.const 1) one_pos, eventually_le_logScale (h + 1)] with n nonempty many
    exact ⟨nonempty, (Nat.mul_le_mul_left (blockLength n) many).trans (Nat.div_mul_le_self n (logScale n))⟩
  -- and the function fits in it.
  have input := eventually_le_blockLength (Parameters.passable_input _ vertices le_rfl).readable.known.grows short
  have output := eventually_le_blockLength (Parameters.passable_output _ vertices le_rfl).readable.known.grows short
  exact onBlock.of_onStrings (length.of_le fun _ => Nat.div_le_self ..) vertices (by linarith)
    (large (input.and output))

end MaxCutOneWay
