import ShallowCiphers.Background.Depth
import BlockCiphers.SchemeSecurity.Background.Translation.NaturalPropertiesAsAvoiders
import BlockCiphers.Standard.Translation.Foundations
import Bridges.ThreeXors.Circuits

/-! # Our notions in the words of `block-ciphers`

That project has fractions for exponents, trees of gates for formulas, and numbered strings for truth tables. This file
translates depth, natural properties and short witnesses. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter
open ThreeXors (Formula)

/-! ## Exponents -/

/-- There is a fraction between any two exponents. -/
theorem exists_fraction_between {x y : ℝ} (nonneg : 0 ≤ x) (lt : x < y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x < (a : ℝ) / b ∧ (a : ℝ) / b < y := by
  obtain ⟨q, above, below⟩ := exists_rat_btwn lt
  lift q to ℚ≥0 using Rat.cast_nonneg.1 (nonneg.trans above.le)
  rw [Rat.cast_nnratCast, NNRat.cast_def] at above below
  exact ⟨q.num, q.den, Nat.pos_of_ne_zero fun zero => by simp [zero, nonneg.not_gt] at above, q.den_pos, above, below⟩

theorem le_floor_rpow_iff {k n a b : ℕ} (pos : 0 < b) : k ≤ ⌊(n : ℝ) ^ ((a : ℝ) / b)⌋₊ ↔ k ^ b ≤ n ^ a := by
  rw [Nat.le_floor_iff (by positivity), ThreeXors.Bridge.le_rpow_iff k n.cast_nonneg a pos]
  norm_cast

/-! ## Depth -/

variable {ι : Type} [Finite ι] {μ d Z : ℕ}

theorem hasDepth_formula (φ : Formula ι) : HasDepth (α := ι → F2) (fun x => φ.val x) φ.depth := by
  induction φ with
  | var i => exact .of_proj (IsProj.apply (δ := fun _ => F2) i)
  | const c => exact .const c
  | gate op l r left right => exact .gate op (left.mono (Nat.le_max_left ..)) (right.mono (Nat.le_max_right ..))

theorem hasDepth_iff_formula {f : (ι → F2) → F2} : HasDepth f d ↔ ∃ φ : Formula ι, φ.depth ≤ d ∧ ∀ x, f x = φ.val x := by
  refine ⟨fun h => ?_, fun ⟨φ, depth, same⟩ => ((hasDepth_formula φ).mono depth).congr same⟩
  induction h with
  | leaf wire =>
    rcases wire with ⟨j, rfl⟩ | ⟨c, rfl⟩
    exacts [⟨.var j.1, Nat.zero_le _, fun _ => rfl⟩, ⟨.const c, Nat.zero_le _, fun _ => rfl⟩]
  | gate op _ _ left right =>
    obtain ⟨⟨φ, φ_depth, φ_val⟩, ψ, ψ_depth, ψ_val⟩ := And.intro left right
    exact ⟨.gate op φ ψ, Nat.succ_le_succ (max_le φ_depth ψ_depth), fun x => congrArg₂ op (φ_val x) (ψ_val x)⟩

/-! ## Natural properties -/

theorem natural_iff {P : Table μ → Prop} : ThreeXors.Natural (n := μ) P Z ↔
    ∃ A : Table μ → F2, HasCirc A Z ∧ 1 / 2 ≤ (unif (Table μ)).pr (A · = 1) ∧ ∀ f, P f → A f = 0 :=
  ThreeXors.Nat'.natural_iff.trans <| exists_congr fun A => by
    rw [BlockCiphers.Standard.hasCirc_iff, BlockCiphers.Standard.pr_unif_eq_pr]
    rfl

/-- There the depth is d log μ + d. -/
theorem NaturalPropertiesExist.existAgainstNC1 (natural : NaturalPropertiesExist) : NaturalProperties.ExistAgainstNC1 := by
  refine fun d => frequently_atTop.1 <| ((natural (2 * d)).and_eventually (tendsto_log2.eventually_ge_atTop 1)).mono ?_
  rintro μ ⟨property, pos⟩
  obtain ⟨A, size, dense, rejects⟩ := natural_iff.2 property
  exact ⟨A, size, dense, fun φ depth => rejects _ ((hasDepth_formula φ).mono (by nlinarith))⟩

/-! ## Short witnesses -/

theorem DecidedInSize.hasCircuit {P : (ι → F2) → Prop} {_ : DecidablePred P} (h : DecidedInSize P Z) :
    ThreeXors.HasCircuit (ι := ι) (fun (y : ι → F2) (_ : Unit) => if P y then 1 else 0) Z := by
  obtain ⟨A, size, decides⟩ := h
  exact (Bridges.hasCircuit_unit_iff fun y => if P y then 1 else 0).2 <|
    size.congr fun y => ((F2.eq_ite (A y)).trans (if_congr (decides y) rfl rfl)).symm

theorem shortWitnessesAreHard_of_fraction {g h : ℕ} (pos : 0 < h) (hard : ThreeXors.ShortWitnessesAreHard g h) :
    ShortWitnessesAreHard ((g : ℝ) / h) := by
  obtain ⟨c, hard⟩ := hard
  refine ⟨c, (eventually_atTop.2 hard).mono fun v ⟨φ, depth, hard⟩ => ?_⟩
  have shallow := ((hasDepth_formula φ).mono depth).comp_proj (f := fun z : Str (v ^ c) × Str v => Sum.elim z.1 z.2)
    (by fun_prop)
  exact ⟨v ^ c, le_rfl, _, shallow, fun decided => hard _ ((le_floor_rpow_iff pos).1 le_rfl) decided.hasCircuit⟩

end ShallowCiphers
