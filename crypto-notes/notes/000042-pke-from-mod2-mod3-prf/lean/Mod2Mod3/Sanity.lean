import BlockCiphers.Standard.Translation.Encryption
import Mod2Mod3.Prediction.FromPseudorandom
import Mod2Mod3.Prediction.HardKey
import Mod2Mod3.ShortKeys.LowDepth
import Mod2Mod3.Statements
import Shared.LinearAlgebra.GrowthTactic

/-! # Checks on the definitions

Nobody can prove the assumptions of the theorems. We can check that the notions in them are met by a random function and
violated by a trivial one, and that the conclusion is as strong as the usual notion of public-key encryption. -/

noncomputable section
namespace Mod2Mod3
open Complexity Cryptography BlockCiphers.Standard Filter

/-! ## The conclusion -/

theorem beyond_polynomial : BeyondPolynomial := fun _ one_lt scheme => scheme.polynomially one_lt

/-! ## The function -/

/-- With the identity matrix as its key, the function counts the ones of its input modulo 3. -/
theorem darkMatter_identity {n : ℕ} (x : Str n) : darkMatter n n 1 x = hammingNorm x := by
  rw [darkMatter, Matrix.one_mulVec]

/-- A circuit sees a residue y as the two bits [y = 1] and [y = 2], as in the paper. -/
theorem bits_of_residue : ∀ y : F3, (fun i : Fin 2 => bit (α := F3) (i.cast (by decide)) y) =
    ![if y = 1 then 1 else 0, if y = 2 then 1 else 0] := by decide

/-! ## The assumptions -/

section
variable {K X Y : Type} [Bits X] [Bits Y] {Z : ℕ} {δ : ℝ}

/-- Hardness on a set P of pairs of a key and a distribution, as in Definition 12.1, gives the hypothesis of `FromShortKeys`. -/
theorem not_predictable_of_pairs {F : K → X → Y} (P : Set (K × Law X))
    (hard : ¬CanLearn (fun f D => ∃ k, (k, D) ∈ P ∧ F k = f) Z δ) : ¬Predictable F Set.univ Z δ :=
  fun easy => hard (CanLearn.mono easy (fun _ _ ⟨k, _, same⟩ => ⟨⟨k, same⟩, trivial⟩) le_rfl le_rfl)

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

/-- A random function is a weak pseudorandom function. -/
theorem weakPRF_random (Z : ℕ) : WeakPRF (fun f : X → Y => f) Z Z 0 := Indist.refl _

/-- It is hard to predict, as long as the examples cover few of the inputs. -/
theorem not_predictable_random [Faithful Y] (lt : δ < 1 - 1 / Fintype.card Y - Z / Fintype.card X) :
    ¬Predictable (fun f : X → Y => f) {unif X} Z δ :=
  MildlyUnpredictable.not_predictable (key := fun f : X → Y => f) (mildlyUnpredictable_of_weakPRF (weakPRF_random _) le_rfl)
    (by linarith)

end

/-- Without rows the mod-2/mod-3 function is zero, and a circuit without gates predicts it. -/
theorem predictable_without_rows (n : ℕ) : Predictable (darkMatter 0 n) Set.univ 0 0 :=
  ⟨0, fun _ _ => 0, fun _ => (IsProj.const 0).hasCirc, fun _ D ⟨⟨k, same⟩, _⟩ => by
    simp [← same, predictionError, darkMatter, hammingNorm]⟩

/-- So it is not hard to predict, at any exponent. -/
theorem not_hardToPredict_without_rows (𝒟 : ∀ n, Set (Law (Str n))) (s : ℝ) :
    ¬HardToPredict (fun n => darkMatter 0 n) 𝒟 s := fun ⟨_, hard⟩ =>
  let ⟨n, hard⟩ := hard.exists
  hard (CanLearn.mono (predictable_without_rows n) (fun _ _ h => ⟨h.1, trivial⟩) (Nat.zero_le _) (by positivity))

/-- Nor is it a weak pseudorandom function with the advantage 1/2 of `MainTheorem`. -/
theorem not_weakPRF_without_rows (n : ℕ) {Z : ℕ} (five : 5 ≤ Z) : ¬WeakPRF (darkMatter 0 n) Z Z (1 / 2) := fun prf =>
  MildlyUnpredictable.not_predictable (F := darkMatter 0 n) (key := fun k => k) (δ' := 0)
    (mildlyUnpredictable_of_weakPRF prf (Z := 0) (by rw [len_F3]; omega)) (by rw [ZMod.card]; norm_num)
    (CanLearn.mono (predictable_without_rows n) (fun _ _ h => ⟨h.1, trivial⟩) le_rfl le_rfl)

/-- The family of all functions is hard to predict at every exponent below 1. -/
theorem hardToPredict_random {s : ℝ} (s_pos : 0 < s) (s_lt : s < 1) :
    HardToPredict (fun n (f : Str n → F3) => f) (fun n => {unif (Str n)}) s := by
  refine ⟨1, ?_⟩
  filter_upwards [show ∀ᶠ n : ℕ in atTop, ⌊(n : ℝ) ^ s⌋₊ + 2 ≤ n by growth, eventually_ge_atTop 4] with n room four
  refine not_predictable_random ?_
  have few : sizeBound s n * 4 ≤ Fintype.card (Str n) := by
    simpa [sizeBound, pow_add] using Nat.pow_le_pow_right two_pos room
  have collision : (sizeBound s n : ℝ) / Fintype.card (Str n) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
    exact_mod_cast few
  have small : 1 / (n : ℝ) ^ 1 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by rw [pow_one]; exact_mod_cast four)
  rw [ZMod.card]
  push_cast
  linarith

theorem hasNoLongGaps_powers : HasNoLongGaps (Set.range fun i : ℕ => 2 ^ i) :=
  (eventually_gt_atTop 0).mono fun y pos =>
    ⟨2 ^ (y.log2 + 1), ⟨_, rfl⟩, Nat.lt_log2_self.le, by have := Nat.log2_self_le pos.ne'; omega⟩

/-- The powers of four are too far apart. -/
theorem not_hasNoLongGaps_powers_of_four : ¬HasNoLongGaps (Set.range fun i : ℕ => 4 ^ i) := fun dense => by
  obtain ⟨y₀, dense⟩ := eventually_atTop.1 dense
  have large : y₀ + 1 < 4 ^ (y₀ + 1) := Nat.lt_pow_self (by norm_num)
  obtain ⟨_, ⟨i, rfl⟩, lower, upper⟩ := dense (4 ^ (y₀ + 1) + 1) (by omega)
  have above : y₀ + 1 < i := (Nat.pow_lt_pow_iff_right (a := 4) (by norm_num)).1 lower
  have next : 4 ^ (y₀ + 1 + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) above
  have four : 4 ^ 1 ≤ 4 ^ (y₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only at upper
  omega

/-- The product of two bits has depth 1. -/
theorem hasDepth_product : HasDepth (fun x : F2 × F2 => x.1 * x.2) 1 :=
  .gate (· * ·) (.input (α := F2 × F2) (Sum.inl ()) 0) (.input (α := F2 × F2) (Sum.inr ()) 0)

/-- The parity of more than 2^d bits does not have depth d. -/
theorem not_hasDepth_parity {n d : ℕ} (many : 2 ^ d < n) : ¬HasDepth (fun x : Str n => ∑ i, x i) d := fun h => by
  classical
  obtain ⟨S, few, reads⟩ := h.reads_few
  obtain ⟨i, unread⟩ : ∃ i : Fin n, i ∉ S.image fun j => j.1 := by
    by_contra! all
    have := (Finset.card_le_card fun i _ => all i : (Finset.univ : Finset (Fin n)).card ≤ _).trans Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  have same := reads 0 (Pi.single i 1) fun j mem =>
    show (0 : F2) = (Pi.single i 1 : Str n) j.1 by
      rw [Pi.single_eq_of_ne fun e : j.1 = i => unread (Finset.mem_image.2 ⟨j, mem, e⟩)]
  simp at same

/-- Gates with one argument give only affine functions, so the product of two bits is not layered with such gates. -/
theorem not_layered_product (r B : ℕ) : ¬Layered (fun x : F2 × F2 => x.1 * x.2) r B 1 := by
  let Affine (g : F2 × F2 → F2) : Prop := g (0, 0) + g (0, 1) + g (1, 0) + g (1, 1) = 0
  have span {W : Set (F2 × F2 → F2)} (h : ∀ g ∈ W, Affine g) : ∀ g ∈ Submodule.span F2 W, Affine g := fun g mem => by
    induction mem using Submodule.span_induction with
    | mem g mem => exact h g mem
    | zero => simp [Affine]
    | add g g' _ _ first second =>
      simp only [Affine, Pi.add_apply] at first second ⊢
      linear_combination first + second
    | smul c g _ ih =>
      simp only [Affine, Pi.smul_apply, smul_eq_mul] at ih ⊢
      linear_combination c * ih
  have wires {r : ℕ} {W : Set (F2 × F2 → F2)} (h : LayeredWires B 1 r W) : ∀ g ∈ W, Affine g := by
    induction h with
    | start =>
      rintro _ (⟨_ | _, rfl⟩ | ⟨c, rfl⟩)
      · show (0 : F2) + 0 + 1 + 1 = 0
        decide
      · show (0 : F2) + 1 + 0 + 1 = 0
        decide
      · show c + c + c + c = 0
        revert c
        decide
    | layer gate arg _ below ih =>
      rintro _ (old | ⟨i, rfl⟩)
      · exact ih _ old
      · have unary : ∀ (φ : F2 → F2) (a b c d : F2), a + b + c + d = 0 → φ a + φ b + φ c + φ d = 0 := by decide
        have one (x : F2 × F2) : (fun j => arg i j x) = fun _ => arg i 0 x := funext fun j => by rw [Subsingleton.elim j 0]
        simp only [Affine, one]
        exact unary (fun b => gate i fun _ => b) _ _ _ _ (span ih _ (below i 0))
  rintro ⟨W, layered, mem⟩
  exact absurd (span (wires layered) _ mem) (by decide)

/-- Every function of logarithmic depth is layered as `FromShortKeys` requires. -/
theorem layered_of_hasDepth {n p d : ℕ} {f : Str n × Str p → F2} (large : 2 ^ 12 ≤ n) (h : HasDepth f (d * Nat.log 2 n)) :
    Layered f (d * 24) (n ^ (2 * d + 1)) ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊ := .of_inW (h.layered large)

/-- The one-time pad, for one bit. -/
def oneTimePad : SecretKeyScheme 1 1 where
  key := law fun b : F2 => ![b]
  enc k μ := .pure ![μ + k 0]
  dec k y := y 0 - k 0
  correct := by simp

/-- It is secure if the attacker has no samples. -/
theorem oneTimePad_secure : oneTimePad.Secure 0 := fun A _ => by
  simp only [oneTimePad, SecretKeyScheme.sample, Law.pi_of_isEmpty _ ![], Law.pr_prod, Law.ex_pure, Law.pr_bind, Law.pr_map,
    Law.pr_pure, ex_law, ex_unif_F2, Matrix.cons_val_zero, add_zero, zero_add, CharTwo.add_self_eq_zero]
  rcases F2.eq_zero_or_one (A (![], ![0])) with h₀ | h₀ <;> rcases F2.eq_zero_or_one (A (![], ![1])) with h₁ | h₁ <;>
    norm_num [h₀, h₁]

/-- With samples, two gates break it. -/
theorem oneTimePad_not_secure : ¬oneTimePad.Secure 2 := fun secure => by
  have fails := secure (fun w => w.2 0 - ((w.1 0).1 0 - (w.1 0).2))
    (HasCirc.op (s := 0) (· - ·) (IsProj.hasCirc (by fun_prop)) (IsProj.op (· - ·) (by fun_prop) (by fun_prop)))
  refine fails.not_ge (Law.const_le_ex _ fun k => le_of_le_of_eq (by norm_num) (Law.pr_eq_one_iff.2 fun w drawn => ?_).symm)
  have pad {sample} (h : sample ∈ (oneTimePad.sample k).support) : sample.1 0 = sample.2 + k 0 := by
    obtain ⟨μ, rfl⟩ := (mem_support_law (X := fun μ => (![μ + k 0], μ))).1 h
    rfl
  obtain ⟨known, challenge⟩ := Law.mem_support_prod.1 drawn
  simp [pad challenge, pad (Law.mem_support_pi.1 known 0)]

end Mod2Mod3
