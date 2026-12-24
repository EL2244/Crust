import QuantumOracleQueries.Fakes.Conditioning

/-!
# Splitting the oracles with a given advice into pieces

This is Step 1 in the proof of Theorem 9.1, the decomposition of classical presampling. While many oracles with some advice
remain, fix a longest partial assignment that they extend unusually often, and remove those that extend it. By maximality, this
piece looks nearly uniform on the other positions.

"Unusually often" is by a factor `exp (B / P)` for each position. The paper has `2 ^ (B / P)`.
-/

noncomputable section
namespace QuantumOracleQueries
open Real (exp)

variable {X Y Z : Type} [DecidableEq X] {B P : ℕ}

/-- The oracle `H` extends the partial assignment `σ`: reprogramming changes nothing. -/
def Extends (H : X → Y) (σ : List (X × Y)) : Prop := reprogram σ H = H

theorem extends_reprogram (σ : List (X × Y)) (G : X → Y) : Extends (reprogram σ G) σ :=
  reprogram_congr fun _ hi => reprogram_of_notMem hi G

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z]

/-! ## Finding one piece -/

/-- A set of oracles that is fixed by `σ` and looks nearly uniform elsewhere. -/
structure IsPiece (B P : ℕ) (σ : List (X × Y)) (piece : (X → Y) → Prop) : Prop where
  /-- At most `P` positions are fixed. -/
  short : σ.length ≤ P
  /-- Every oracle in the piece extends `σ`. -/
  fixed : ∀ H, piece H → Extends H σ
  /-- It has density at least `2⁻ᴮ` among the extensions of `σ`. -/
  large : 1 / 2 ^ B ≤ (fake σ).pr piece
  /-- Fixing a few more positions hardly increases its density. -/
  dense : ∀ τ : List (X × Y), (fake (σ ++ τ)).pr piece ≤ exp (B / P * τ.length) * (fake σ).pr piece

/-- The oracles in `R` extend `σ` unusually often. -/
def OftenExtend (B P : ℕ) (R : (X → Y) → Prop) (σ : List (X × Y)) : Prop :=
  exp (B / P * σ.length) * (unif (X → Y)).pr R ≤ (fake σ).pr R

/-- A density cannot exceed one, so a large set extends only short assignments unusually often. -/
theorem OftenExtend.short {R : (X → Y) → Prop} {σ : List (X × Y)} (often : OftenExtend B P R σ) (hB : 0 < B) (hP : 0 < P)
    (large : 1 / 2 ^ B ≤ (unif (X → Y)).pr R) : σ.length ≤ P := by
  have hB : (0 : ℝ) < B := Nat.cast_pos.2 hB
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 hP
  have gain : exp (B / P * σ.length) * (1 / 2 ^ B) ≤ 1 :=
    (mul_le_mul_of_nonneg_left large (Real.exp_pos _).le).trans (le_trans often (Law.pr_le_one _ _))
  have exponents : exp (B / P * σ.length) ≤ exp (B / P * P) := calc
    _ ≤ (2 : ℝ) ^ B := by rwa [mul_one_div, div_le_one (by positivity)] at gain
    _ ≤ exp 1 ^ B := pow_le_pow_left₀ zero_le_two Real.exp_one_gt_two.le B
    _ = _ := by rw [← Real.exp_nat_mul, mul_one, div_mul_cancel₀ _ hP.ne']
  exact_mod_cast le_of_mul_le_mul_left (Real.exp_le_exp.1 exponents) (div_pos hB hP)

/-- **A set of density at least `2⁻ᴮ` contains a piece.** -/
theorem exists_piece (hB : 0 < B) (hP : 0 < P) {R : (X → Y) → Prop} (large : 1 / 2 ^ B ≤ (unif (X → Y)).pr R) :
    ∃ σ, IsPiece B P σ fun H => R H ∧ Extends H σ := by
  obtain ⟨σ, often : OftenExtend B P R σ, longest⟩ :=
    (measure fun σ : List (X × Y) => P - σ.length).wf.has_min {σ | OftenExtend B P R σ} ⟨[], by simp [OftenExtend]⟩
  have same (τ : List (X × Y)) : (fake (σ ++ τ)).pr (fun H => R H ∧ Extends H σ) = (fake (σ ++ τ)).pr R := by
    simp only [fake_append, Law.pr_map, extends_reprogram, and_true]
  have density : (fake σ).pr (fun H => R H ∧ Extends H σ) = (fake σ).pr R := by simpa only [List.append_nil] using same []
  refine ⟨σ, often.short hB hP large, fun _ h => h.2, ?_, fun τ => ?_⟩
  · rw [density]
    exact large.trans ((le_mul_of_one_le_left (Law.pr_nonneg _ _) (Real.one_le_exp (by positivity))).trans often)
  · rw [same, density]
    obtain rfl | longer := eq_or_ne τ []
    · simp
    have seldom : ¬OftenExtend B P R (σ ++ τ) := fun h => longest _ h <| show P - (σ ++ τ).length < P - σ.length by
      have short := h.short hB hP large
      have := List.length_pos_iff.2 longer
      rw [List.length_append] at short ⊢
      omega
    calc _ ≤ exp (B / P * (σ ++ τ).length) * (unif (X → Y)).pr R := (not_le.1 seldom).le
      _ = exp (B / P * τ.length) * (exp (B / P * σ.length) * (unif (X → Y)).pr R) := by
        rw [List.length_append, Nat.cast_add, mul_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left often (Real.exp_pos _).le

/-! ## Removing pieces until little is left -/

/-- A partition of nearly all oracles into pieces, on each of which the advice `ζ` is constant. -/
structure Decomposition (B P : ℕ) (ζ : (X → Y) → Z) : Type where
  /-- The fixed part of the piece that contains an oracle, or `none` if the oracle is left over. -/
  label : (X → Y) → Option (List (X × Y))
  /-- The oracles with the same advice and the same label form a piece. -/
  isPiece : ∀ H σ, label H = some σ → IsPiece B P σ fun G => ζ G = ζ H ∧ label G = some σ
  /-- For each value of the advice, a density of at most `2⁻ᴮ` is left over. -/
  leftover : (unif (X → Y)).pr (label · = none) ≤ Fintype.card Z / 2 ^ B

/-- **Whatever the advice, the oracles can be split into pieces.** -/
theorem exists_decomposition (hB : 0 < B) (hP : 0 < P) (ζ : (X → Y) → Z) : Nonempty (Decomposition B P ζ) := by
  classical
  -- By induction on the set `R` of the oracles that remain.
  suffices all : ∀ R : Finset (X → Y), ∃ label : (X → Y) → Option (List (X × Y)),
      (∀ H σ, label H = some σ → H ∈ R ∧ IsPiece B P σ fun G => ζ G = ζ H ∧ label G = some σ) ∧
      (unif (X → Y)).pr (fun H => H ∈ R ∧ label H = none) ≤ Fintype.card Z * (1 / 2 ^ B) by
    obtain ⟨label, pieces, leftover⟩ := all Finset.univ
    exact ⟨label, fun H σ h => (pieces H σ h).2, by simpa only [Finset.mem_univ, true_and, mul_one_div] using leftover⟩
  intro R
  induction R using Finset.strongInduction with
  | H R ih =>
    by_cases small : ∀ z, (unif (X → Y)).pr (fun H => H ∈ R ∧ ζ H = z) ≤ 1 / 2 ^ B
    · exact ⟨fun _ => none, by simp,
        (Law.pr_mono _ fun H h => ⟨ζ H, h.1, rfl⟩).trans (Law.pr_exists_le_card_mul_const _ small)⟩
    -- Many oracles with the advice `z` remain. Take a piece out of them, and split the rest.
    obtain ⟨z, large⟩ := not_forall.1 small
    obtain ⟨σ, new⟩ := exists_piece hB hP (not_le.1 large).le
    obtain ⟨H₀, member⟩ := Law.exists_of_pr_pos _ (new.large.trans_lt' (by positivity))
    obtain ⟨label, pieces, leftover⟩ := ih (R.filter fun H => ¬(ζ H = z ∧ Extends H σ))
      (Finset.filter_ssubset.2 ⟨H₀, member.1.1, not_not.2 ⟨member.1.2, member.2⟩⟩)
    simp only [Finset.mem_filter] at pieces leftover
    -- No later piece has the advice `z` and the label `σ`, since all such oracles are gone.
    have later (H τ) (h : label H = some τ) : H ∈ R ∧ ¬(ζ H = z ∧ Extends H σ) ∧ Extends H τ :=
      ⟨(pieces H τ h).1.1, (pieces H τ h).1.2, (pieces H τ h).2.fixed H ⟨rfl, h⟩⟩
    refine ⟨fun H => if (H ∈ R ∧ ζ H = z) ∧ Extends H σ then some σ else label H, fun H τ h => ?_,
      (Law.pr_mono _ fun H => by grind).trans leftover⟩
    dsimp only at h
    split_ifs at h with removed
    · obtain rfl := Option.some.inj h
      exact ⟨removed.1.1, (congrArg (IsPiece B P σ) (funext fun G => propext (by grind))).mp new⟩
    · exact ⟨(later H τ h).1, (congrArg (IsPiece B P τ) (funext fun G => propext (by grind))).mp (pieces H τ h).2⟩

end QuantumOracleQueries
