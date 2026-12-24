import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Min-entropy as 2.1 defines it, and its value for independent random variables. -/
namespace Standards.Sp800133
open scoped ENNReal
open Real Function
variable {α β γ : Type} (p : PMF α)

/-- `-log₂ (max pᵢ)`. -/
noncomputable def minEntropy (p : PMF α) : ℝ := -logb 2 (⨆ x, p x).toReal

private theorem sup_ne_top : ⨆ x, p x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le p.coe_le_one)

private theorem sup_ne_zero : ⨆ x, p x ≠ 0 := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact fun h => hx (le_zero_iff.1 (h ▸ le_iSup p x))

private theorem sup_pos : 0 < (⨆ x, p x).toReal := ENNReal.toReal_pos (sup_ne_zero p) (sup_ne_top p)

/-- It is the largest `m` such that each observation provides at least `m` bits of information. -/
theorem minEntropy_isGreatest : IsGreatest {m | ∀ x ∈ p.support, m ≤ -logb 2 (p x).toReal} (minEntropy p) := by
  have pos x (hx : x ∈ p.support) := ENNReal.toReal_pos hx (p.apply_ne_top x)
  refine ⟨fun x hx => neg_le_neg (logb_le_logb_of_le one_lt_two (pos x hx)
    (ENNReal.toReal_mono (sup_ne_top p) (le_iSup p x))), fun m hm => ?_⟩
  rw [minEntropy, le_neg, logb_le_iff_le_rpow one_lt_two (sup_pos p)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le fun x => ?_)
  by_cases hx : x ∈ p.support
  · rw [ENNReal.le_ofReal_iff_toReal_le (p.apply_ne_top x) (by positivity),
      ← logb_le_iff_le_rpow one_lt_two (pos x hx)]
    exact le_neg.1 (hm x hx)
  · simp [(p.apply_eq_zero_iff x).2 hx]

/-- It is a lower bound on the entropy. -/
theorem minEntropy_le_entropy [Fintype α] : minEntropy p ≤ ∑ x, (p x).toReal * -logb 2 (p x).toReal := by
  have : ∑ x, (p x).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun x _ => p.apply_ne_top x, ← tsum_fintype (L := .unconditional _), p.tsum_coe]; rfl
  rw [← one_mul (minEntropy p), ← this, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ p.support
  · exact mul_le_mul_of_nonneg_left ((minEntropy_isGreatest p).1 x hx) ENNReal.toReal_nonneg
  · simp [(p.apply_eq_zero_iff x).2 hx]

theorem minEntropy_le {q : PMF β} (h : ∀ y, q y ≤ ⨆ x, p x) : minEntropy p ≤ minEntropy q :=
  neg_le_neg (logb_le_logb_of_le one_lt_two (sup_pos q) (ENNReal.toReal_mono (sup_ne_top p) (iSup_le h)))

theorem map_injective {f : α → β} (inj : Injective f) (x) : p.map f (f x) = p x := by
  classical simp [PMF.map_apply, inj.eq_iff]

private theorem map_le {f : α → β} (inj : Injective f) (y) : p.map f y ≤ ⨆ x, p x := by
  by_cases h : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := h
    exact map_injective p inj x ▸ le_iSup p x
  · simp [PMF.map_apply, show ∀ x, y ≠ f x from fun x e => h ⟨x, e.symm⟩]

theorem minEntropy_map {f : α → β} (inj : Injective f) : minEntropy (p.map f) = minEntropy p :=
  le_antisymm (minEntropy_le _ fun x => map_injective p inj x ▸ le_iSup _ (f x)) (minEntropy_le _ (map_le p inj))

private theorem bind_le {q : α → PMF β} {y c} (h : ∀ x, q x y ≤ c) : p.bind q y ≤ c := by
  rw [PMF.bind_apply, ← one_mul c, ← p.tsum_coe, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun x => by gcongr; exact h x

/-- A function of independent `u` and `v` that is injective in `u` keeps the min-entropy of `u`. -/
theorem minEntropy_pair (q : PMF β) {f : α → β → γ} (inj : ∀ v, Injective (f · v)) :
    minEntropy p ≤ minEntropy (p.bind fun u => q.map (f u)) := by
  refine minEntropy_le _ fun z => ?_
  rw [show (p.bind fun u => q.map (f u)) = q.bind fun v => p.map (f · v) from PMF.bind_comm p q fun u v => .pure (f u v)]
  exact bind_le _ fun v => map_le p (inj v) z

/-- The joint distribution of independent random variables. -/
noncomputable def independent : {n : ℕ} → {α : Fin n → Type} → ((i : Fin n) → PMF (α i)) → PMF ((i : Fin n) → α i)
  | 0, _, _ => .pure finZeroElim
  | _ + 1, _, P => (P 0).bind fun x => (independent fun i => P i.succ).map (Fin.cons x)

variable {n : ℕ} {α : Fin n → Type} (P : (i : Fin n) → PMF (α i))

theorem independent_apply (K) : independent P K = ∏ i, P i (K i) := by
  induction n with
  | zero => simp [independent, Subsingleton.elim K finZeroElim]
  | succ n ih =>
    rw [independent, PMF.bind_apply, tsum_eq_single (K 0), Fin.prod_univ_succ, ← ih]
    · conv_lhs => rw [← Fin.cons_self_tail K]
      exact congrArg _ (map_injective _ (Fin.cons_right_injective _) _)
    · intro x hx
      have ne R : K ≠ Fin.cons x R := fun e => hx (by simp [e])
      simp [PMF.map_apply, ne]

theorem minEntropy_independent : minEntropy (independent P) = ∑ i, minEntropy (P i) := by
  have : ⨆ K, independent P K = ∏ i, ⨆ x, P i x := by
    simp only [independent_apply]
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Fin.prod_univ_succ, ← ih fun i => P i.succ, ENNReal.iSup_mul, ENNReal.mul_iSup]
      refine le_antisymm (iSup_le fun K => le_iSup₂_of_le (fun i => K i.succ) (K 0) le_rfl)
        (iSup₂_le fun R x => le_iSup_of_le (Fin.cons x R) (by simp))
  simp only [minEntropy, this, ENNReal.toReal_prod, Finset.sum_neg_distrib]
  rw [logb_prod _ _ fun i _ => (sup_pos (P i)).ne']

/-- A function of independent variables that is injective in one of them keeps the min-entropy of that one. -/
theorem minEntropy_le_independent {f : ((i : Fin n) → α i) → β} (i) (inj : ∀ K, Injective fun x => f (update K i x)) :
    minEntropy (P i) ≤ minEntropy ((independent P).map f) := by
  refine minEntropy_le _ fun y => ?_
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [independent, PMF.map_bind, PMF.map_comp]
    cases i using Fin.cases with
    | zero =>
      erw [PMF.bind_comm (P 0) _ fun x R => .pure (f (Fin.cons x R))]
      exact bind_le _ fun R => map_le _ (fun x x' e => inj (Fin.cons x R) (by simpa using e)) y
    | succ i => exact bind_le _ fun x => ih _ i fun R => by simpa [Fin.cons_update] using inj (Fin.cons x R)

end Standards.Sp800133
