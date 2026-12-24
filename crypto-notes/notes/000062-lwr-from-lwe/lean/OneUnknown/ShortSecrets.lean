import OneUnknown.Statements
import OneUnknown.Rounding.Repair
import OneUnknown.ShortSecrets.NormalForm

/-!
# Short secrets (Theorem 5.2)

The normal form makes the first `n` unknowns short. A spare sample `h = ⟨z, s⟩ + e₀` is then an exact equation on
`(s, e₀)`, which is all that is needed to choose the labels and repair the matrix. The new unknown `e₀` is short too.
-/

noncomputable section
namespace OneUnknown
open Matrix
open Fintype (card)

variable {n m g q k p : ℕ} [NeZero q] [NeZero k] [NeZero p] {ι : Type} [Fintype ι]

/-- Repair the matrix by means of the first spare sample whose label is a unit, and reject if there is none. -/
def useSpare (k : ℕ) (D : Solver (Matrix ι (Fin (n + 1)) (ZMod q) × (ι → ZMod p)) Bool)
    (x : Samples (Fin (g + 1)) (Fin n) q × Samples ι (Fin n) q) : Law Bool := do
  let spares := reorder x.1.2 (row x.1)
  let spare := spares 0
  let y ← repair k p spare.1 spare.2 x.2
  rejectUnless (isUnit spare.2) (D y)

variable (D : Solver (Matrix ι (Fin (n + 1)) (ZMod q) × (ι → ZMod p)) Bool)

omit [NeZero k] in
open Classical in
theorem accepts_useSpare (Z : Matrix (Fin (g + 1)) (Fin n) (ZMod q)) (h : Fin (g + 1) → ZMod q)
    (μ : Law (Samples ι (Fin n) q))
    {target : Law _} (repaired : IsUnit (h (pivotOrder h 0)) →
      μ.bind (repair k p (Z (pivotOrder h 0)) (h (pivotOrder h 0))) = target) :
    𝔼 x ← μ, accepts (useSpare k D) ((Z, h), x) = if HasUnit h then target.ex (accepts D) else 0 := by
  show 𝔼 y ← μ.bind (repair k p (Z (pivotOrder h 0)) (h (pivotOrder h 0))),
    (rejectUnless (isUnit (h (pivotOrder h 0))) (D y)).mass true = _
  by_cases unit : HasUnit h
  · simp only [mass_rejectUnless, isUnit_iff, isUnit_pivot, unit, ite_true, repaired ((isUnit_pivot h).2 unit)]
    rfl
  · simp only [mass_rejectUnless, isUnit_iff, isUnit_pivot, unit, ite_false, Law.ex_const]

open Classical in
theorem ex_hasUnit (a : ℝ) : 𝔼 h : Fin g → ZMod q, (if HasUnit h then a else 0) = (1 - ν q ^ g) * a := by
  rw [Law.ex_ite, ← pr_unif_not_hasUnit, Law.pr_not]
  ring

omit [NeZero k] in
theorem useSpare_random :
    (unif _).ex (accepts (useSpare (g := g) k D)) = (1 - ν q ^ (g + 1)) * (unif _).ex (accepts D) := by
  rw [ex_unif_pair, ex_unif_pair, ← ex_hasUnit]
  simp only [accepts_useSpare D _ _ _ repair_random, Law.ex_const]

/-- If the secret has a unit entry, then the spare labels are uniform and independent of their errors. So the choice of
a spare sample does not bias the new unknown. -/
theorem useSpare_real (hq : q = k * p) (o : ℤ) (ψ : Law ℤ) (φ : Law (ZMod q)) {s : Fin n → ZMod q} (unit : HasUnit s) :
    (twoBlocks (φ.iid (Fin (g + 1))) ((modulo q (convolution (roundingError k p o) ψ)).iid ι) s).ex
      (accepts (useSpare k D)) =
      (1 - ν q ^ (g + 1)) * 𝔼 t ← φ, (rounded p o ((modulo q ψ).iid ι) (Fin.snoc s t)).ex (accepts D) := by
  classical
  let f (t : ZMod q) := (rounded p o ((modulo q ψ).iid ι) (Fin.snoc s t)).ex (accepts D)
  let G (e h : Fin (g + 1) → ZMod q) := if HasUnit h then f (e (pivotOrder h 0)) else 0
  calc 𝔼 Z : _, 𝔼 e ← φ.iid _, 𝔼 x ← samples _ s, accepts (useSpare k D) ((Z, Z *ᵥ s + e), x)
    _ = 𝔼 Z : Matrix _ _ _, 𝔼 e ← φ.iid _, G e (Z *ᵥ s + e) := by
      fix Z e
      exact accepts_useSpare D Z _ _ fun unit => repair_real hq o ψ unit rfl
    _ = 𝔼 h : _, 𝔼 e ← φ.iid _, G e h := by
      fix e
      exact (unit.ex_mulVec fun y => G e (y + e)).trans (ex_add_right e _)
    _ = 𝔼 h : Fin (g + 1) → ZMod q, (if HasUnit h then φ.ex f else 0) := by
      fix h
      unfold G
      split_ifs
      exacts [Law.ex_pi_apply (fun _ => φ) _ f, Law.ex_const _ _]
    _ = _ := ex_hasUnit _

/-- From LWE with a short secret and `g + 1` spare samples. -/
theorem spare_sample (hq : q = k * p) (o : ℤ) (ψ : Law ℤ) (φ : Law (ZMod q)) :
    Reduces
      (decision (φ.iid (Fin n))
        (twoBlocks (φ.iid (Fin (g + 1))) ((modulo q (convolution (roundingError k p o) ψ)).iid ι)))
      (decision (φ.iid (Fin (n + 1))) (rounded p o ((modulo q ψ).iid ι)))
      ⟨q, (g + card ι) * (2 * n + 6) + 6, 1, 1⟩ fun ε => (ε + nonUnit φ ^ n) / (1 - ν q ^ (g + 1)) := by
  have := fact_le_of_eq_mul hq
  refine .intro (useSpare k) (by program [reorder_steps]; cost) fun D ε h => ?_
  have positive : 0 < 1 - ν q ^ (g + 1) := sub_pos.2 (pow_lt_one₀ ν_nonneg ν_lt_one g.succ_ne_zero)
  let source (s : Fin n → ZMod q) :=
    twoBlocks (φ.iid (Fin (g + 1))) ((modulo q (convolution (roundingError k p o) ψ)).iid ι) s
  let target (s : Fin n → ZMod q) := φ.bind fun t => rounded p o ((modulo q ψ).iid ι) (Fin.snoc s t : Fin (n + 1) → _)
  have real := abs_ex_sub_le_pr (φ.iid (Fin n)) (f := fun s => (source s).ex (accepts (useSpare k D)))
    (g := fun s => (1 - ν q ^ (g + 1)) * (target s).ex (accepts D)) (¬ HasUnit ·)
    (fun s => abs_sub_le_of_nonneg_of_le (ex_accepts_nonneg ..) (ex_accepts_le_one ..)
      (mul_nonneg positive.le (ex_accepts_nonneg ..))
      (mul_le_one₀ (sub_le_self _ (pow_nonneg ν_nonneg _)) (ex_accepts_nonneg ..) (ex_accepts_le_one ..)))
    fun s unit => useSpare_real D hq o ψ φ (not_not.1 unit)
  rw [pr_not_hasUnit, Fintype.card_fin, Law.ex_const_mul, abs_sub_comm] at real
  rw [decision, versusUniform, distinguish_eq] at h ⊢
  rw [useSpare_random] at h
  rw [le_div_iff₀' positive, ← abs_of_pos positive, ← abs_mul, mul_sub, add_comm ε, iid_snoc]
  exact (abs_sub_le _ _ _).trans (add_le_add real h)

/-- Theorem 5.2, from any sufficient number `m` of samples. -/
theorem short_secrets (hq : q = k * p) (power : IsPrimePow q) (o : ℤ) (ψ : Law ℤ) (spare : 1 ≤ g)
    (enough : n + 2 * g + card ι ≤ m) :
    letI φ := convolution (roundingError k p o) ψ
    Reduces (LWE n m q φ) (decision ((modulo q φ).iid (Fin (n + 1))) (rounded p o ((modulo q ψ).iid ι)))
      ⟨q, 40 * (n + g + card ι) ^ 3, 1, 1⟩ fun ε => (ε + nonUnit (modulo q φ) ^ n) / (1 - 2⁻¹ ^ g) ^ 2 := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' spare
  rw [LWE_eq]
  set φ := modulo q (convolution (roundingError k p o) ψ)
  have chain :=
    (deal (ι := Fin m) (unif (Fin n → ZMod q)) φ (Fin (g + 1 + n)) (Fin (g + 1) ⊕ ι) (by simp; omega)).decision
      |>.trans (normal_form φ _)
      |>.trans (deal _ φ (Fin (g + 1)) ι (by simp)).decision
      |>.trans (spare_sample hq o ψ φ)
  refine chain.mono_of_nonneg (by cost) fun ε nonneg => ?_
  have positive : (0 : ℝ) < 1 - 2⁻¹ ^ (g + 1) := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) g.succ_ne_zero)
  have bad : 0 ≤ nonUnit φ ^ n := pow_nonneg (Law.pr_nonneg _ _) _
  rw [add_zero, add_zero, sq, ← div_div, add_div ε]
  refine div_le_div₀ (by positivity) (add_le_add ?_ ?_) positive ?_
  · exact div_le_div₀ nonneg le_rfl positive (le_spanProbability (ν_le_half power))
  · exact le_div_self bad positive (sub_le_self _ (by positivity))
  · exact sub_le_sub_left (pow_le_pow_left₀ ν_nonneg (ν_le_half power) _) 1

/-- **Theorem 5.2.** -/
theorem short_secret_rounding : ShortSecretRounding := by
  intro n m q k p g _ _ _ o ψ hq power spare
  simp only [roundedLWE_eq]
  exact (short_secrets hq power o ψ spare (by simp)).mono (by cost) fun _ => le_rfl

end OneUnknown
