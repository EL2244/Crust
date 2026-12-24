import EarlyWarning.Failure.InnerProducts
import EarlyWarning.Failure.SecondMoment
import EarlyWarning.Failure.Types

/-!
# One factor of the second moment (Step 2 of Section 8.2)

The factor `γ(f, f')` is a part that only sees whether the two inner products vanish, plus a small deviation `δ`. The
deviation has mean zero when `f'` is replaced by a uniform multiple of itself.
-/

noncomputable section
namespace EarlyWarning.Failure
open Finset
open scoped symmDiff

/-- `γ(f, f')`, for an entry that should be `c`. -/
def γ (c : 𝔽) (f f' : ErrorVector) : ℝ := (χ t).ex fun e => agreement ν (typeOf c (e ⬝ᵥ f)) (typeOf c (e ⬝ᵥ f'))

theorem γ_nonneg (c : 𝔽) (f f' : ErrorVector) : 0 ≤ γ c f f' := Law.ex_nonneg _ _ fun _ => agreement_nonneg _ _

/-- For nonzero noise, the agreement of two types minus its mean. -/
def excess (τ τ' : EntryType) : ℝ := if τ = .correct ∨ τ' = .correct then 0 else agreement ν τ τ' - 1 / (1 - p)

/-- The part of `γ(f, f')` that changes when `f'` is scaled. -/
def δ (c : 𝔽) (f f' : ErrorVector) : ℝ := (χ t).ex fun e => excess (typeOf c (e ⬝ᵥ f)) (typeOf c (e ⬝ᵥ f'))

/-- The paper's bound on the rest of `γ`, for supports of sizes `m` and `m'` that share `o` positions. -/
def γBar (m m' o : ℕ) : ℝ := ζ' m m' o / p + (1 - vanishes m - vanishes m' + ζ' m m' o) / (1 - p)

/-- Its bound on `δ`. -/
def δBar (m m' o : ℕ) : ℝ := ξ m m' o / (1 - p)

/-- Apart from `δ`, the factor is `Pr[both are zero] / p + Pr[both are nonzero] / (1 - p)`. -/
theorem γ_le (c : 𝔽) (f f' : ErrorVector) : γ c f f' ≤ γBar #(supp f) #(supp f') #(supp f ∩ supp f') + δ c f f' := by
  have split (x y : 𝔽) : agreement ν (typeOf c x) (typeOf c y) = (if x = 0 ∧ y = 0 then 1 else 0) / p +
      (1 - (if x = 0 then 1 else 0) - (if y = 0 then 1 else 0) + if x = 0 ∧ y = 0 then 1 else 0) / (1 - p) +
        excess (typeOf c x) (typeOf c y) := by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
      simp [excess, agreement, hx, hy, EntryType.chance, eq_comm (a := EntryType.correct)]
  simp only [γ, split, Law.ex_add, Law.ex_sub, Law.ex_div_const, Law.ex_const, ← Law.pr_eq, pr_vanishes, γBar, δ]
  grw [pr_both_vanish_le f f'] <;> norm_num [p]

variable {c : 𝔽}

theorem excess_comm (τ τ' : EntryType) : excess τ τ' = excess τ' τ := by cases τ <;> cases τ' <;> simp [excess, agreement]

@[simp] theorem excess_correct (τ : EntryType) : excess .correct τ = 0 := ite_eq_left (.inl rfl)

/-- For uniform noise, the excess has mean zero. -/
theorem ex_excess (hc : c.val < M) (τ' : EntryType) : ((unif 𝔽).ex fun x => excess (typeOf c x) τ') = 0 := by
  rw [ex_typeOf hc fun τ => excess τ τ']
  cases τ' <;> simp [excess, agreement] <;> norm_num [EntryType.chance, p, q_eq, M_eq]

/-- A uniform nonzero multiple of `y` is zero, or else uniform among the nonzero elements. -/
theorem ex_units_mul {F : Type} [Field F] [Fintype F] {φ : F → ℝ} (zero : φ 0 = 0) (mean : (unif F).ex φ = 0) (y : F) :
    ((unif Fˣ).ex fun a => φ (a * y)) = 0 := by
  classical
  by_cases hy : y = 0
  · simp [hy, zero]
  have missed (x) (h : x ∉ Set.range fun a : Fˣ => a * y) : x = 0 :=
    by_contra fun hx => h ⟨.mk0 (x / y) (div_ne_zero hx hy), div_mul_cancel₀ x hy⟩
  have : ∑ a : Fˣ, φ (a * y) = ∑ x, φ x := Fintype.sum_of_injective _ ((mul_left_injective₀ hy).comp Units.val_injective) _ _
    (fun x h => by rw [missed x h, zero]) fun _ => rfl
  rw [ex_unif, this, sum_eq_card_mul_ex_unif, mean, mul_zero, zero_div]

/-- So `δ` has mean zero over the multiples of `f'`. -/
theorem ex_δ_smul (hc : c.val < M) (f f' : ErrorVector) : ((unif 𝔽ˣ).ex fun a => δ c f ((a : 𝔽) • f')) = 0 := by
  simp only [δ, dotProduct_smul, smul_eq_mul]
  rw [Law.ex_comm]
  refine (Law.ex_congr _ fun e => ?_).trans (Law.ex_const _ 0)
  generalize typeOf c (e ⬝ᵥ f) = τ, e ⬝ᵥ f' = y
  simp only [excess_comm τ]
  exact ex_units_mul (φ := fun x => excess (typeOf c x) τ) (by simp) (ex_excess hc τ) y

/-- Whatever the positions of the errors are, the mean excess is at most `1 / (1 - p)` in absolute value. It is largest
if the two types always agree. -/
theorem abs_ex_excess_le (hc : c.val < M) (f f' : ErrorVector) (L : List Position) :
    |(withPositions L).ex fun e => excess (typeOf c (e ⬝ᵥ f)) (typeOf c (e ⬝ᵥ f'))| ≤ 1 / (1 - p) := by
  have between (τ τ' : EntryType) : -(1 / (1 - p)) ≤ excess τ τ' ∧ excess τ τ' ≤ excess τ τ := by
    cases τ <;> cases τ' <;> simp [excess, agreement] <;> norm_num [EntryType.chance, p, q_eq, M_eq]
  refine abs_le.2 ⟨Law.const_le_ex _ fun e => (between _ _).1, (Law.ex_mono _ fun e => (between _ _).2).trans ?_⟩
  rw [ex_dotProduct L f fun x => excess (typeOf c x) (typeOf c x), ex_typeOf hc fun τ => excess τ τ]
  split_ifs <;> simp [excess, agreement] <;> norm_num [EntryType.chance, p, q_eq, M_eq]

/-- Only errors that avoid the symmetric difference of the supports, but not their union, contribute to `δ`. -/
theorem abs_δ_le (hc : c.val < M) (f f' : ErrorVector) : |δ c f f'| ≤ δBar #(supp f) #(supp f') #(supp f ∩ supp f') := by
  have given (L : List Position) : |(withPositions L).ex fun e => excess (typeOf c (e ⬝ᵥ f)) (typeOf c (e ⬝ᵥ f'))| ≤
      (avoided (supp f ∆ supp f') L - avoided (supp f ∪ supp f') L) / (1 - p) := by
    unfold avoided
    split_ifs with line none none
    · have zero : ((withPositions L).pr fun e => e ⬝ᵥ f = 0) = 1 := by rw [pr_dotProduct, ite_eq_left (avoids_union.1 none).1]
      rw [Law.ex_congr_support _ (ψ := fun _ => 0) fun e he => by
        rw [Law.pr_eq_one_iff.1 zero e he, typeOf_zero, excess_correct]]
      simp
    · rw [sub_zero]
      exact abs_ex_excess_le hc f f' L
    · exact (line none.symmDiff).elim
    · have (τ : EntryType) : ((withPositions L).ex fun e => excess (typeOf c (e ⬝ᵥ f)) τ) = 0 := by
        rw [ex_dotProduct L f fun x => excess (typeOf c x) τ, ex_excess hc, typeOf_zero, excess_correct, ite_self]
      rw [ex_independent line fun x y => excess (typeOf c x) (typeOf c y)]
      simp [this]
  rw [δ, χ_eq_bind, Law.ex_bind]
  refine (Law.abs_ex_le _ _).trans ((Law.ex_mono _ given).trans_eq ?_)
  rw [Law.ex_div_const, Law.ex_sub, ex_avoided, ex_avoided, card_union, card_symmDiff, δBar, ξ, ζ]

end EarlyWarning.Failure
