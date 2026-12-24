import Mathlib
import Shared.Complexity.Definitions.DecisionTree
import Shared.Probability.Fourier.Cube

/-!
# Subcubes, and sums over them

A restriction `ρ` fixes some variables and leaves the others free (`none`). Every average over restrictions in the paper is a
`restrictionSum`, in which each variable contributes one factor. Such a sum is linear in the factors of each variable.
-/

noncomputable section
namespace Forrelation
open Finset Function
open Complexity (Restriction)

variable {ι : Type}

/-- The half of the cube in which the variable `i` has the value `a`. -/
def half (i : ι) (a : Bool) : Set (ι → Bool) := {x | x i = a}

/-- The points that agree with `ρ`. -/
def subcube (ρ : Restriction ι) : Set (ι → Bool) := {x | ∀ i, ρ i ≠ some (!x i)}

@[simp] theorem mem_half {i : ι} {a : Bool} {x : ι → Bool} : x ∈ half i a ↔ x i = a := Iff.rfl

theorem compl_half (i : ι) : (half i true)ᶜ = half i false := Set.ext fun _ => by simp

theorem mem_subcube {ρ : Restriction ι} {x : ι → Bool} : x ∈ subcube ρ ↔ ∀ i, ρ i ≠ some (!x i) := Iff.rfl

/-- A subcube contains all points that lie between two of its members. -/
theorem ordConnected_subcube (ρ : Restriction ι) : (subcube ρ).OrdConnected := by
  refine ⟨fun T mem T' mem' x ⟨lower, upper⟩ i => ?_⟩
  have : x i = T i ∨ x i = T' i := (by decide : ∀ a b c : Bool, a ≤ b → b ≤ c → b = a ∨ b = c) _ _ _ (lower i) (upper i)
  rcases this with e | e <;> rw [e]
  exacts [mem i, mem' i]

theorem ordConnected_half (i : ι) (a : Bool) : (half i a).OrdConnected :=
  Set.ordConnected_singleton.preimage_mono (monotone_eval i)

/-- The least point of a subcube. As a monomial, it is the product of the contracted variables. -/
def contracted (ρ : Restriction ι) : ι → Bool := fun i => ρ i = some true

theorem contracted_le {ρ : Restriction ι} {T : ι → Bool} (mem : T ∈ subcube ρ) : contracted ρ ≤ T := fun i fixed => by
  simpa [of_decide_eq_true fixed] using mem i

theorem subcube_inter_half_of_fixed {ρ : Restriction ι} {i : ι} {a : Bool} (h : ρ i = some a) (a' : Bool) :
    subcube ρ ∩ half i a' = if a' = a then subcube ρ else ∅ := by
  ext x
  have fixed (hx : x ∈ subcube ρ) : x i = a := by
    have := hx i
    cases a <;> simp_all
  split_ifs with e
  · exact ⟨fun hx => hx.1, fun hx => ⟨hx, (fixed hx).trans e.symm⟩⟩
  · exact ⟨fun hx => e (hx.2.symm.trans (fixed hx.1)), False.elim⟩

variable [DecidableEq ι]

theorem subcube_inter_half_of_free {ρ : Restriction ι} {i : ι} (h : ρ i = none) (a : Bool) :
    subcube ρ ∩ half i a = subcube (update ρ i (some a)) := by
  ext x
  refine ⟨fun ⟨hx, (e : x i = a)⟩ j => ?_, fun hx => ⟨fun j => ?_, ?_⟩⟩
  · rcases eq_or_ne j i with rfl | ne
    · simp [e]
    · simpa [ne] using hx j
  · rcases eq_or_ne j i with rfl | ne
    · simp [h]
    · simpa [ne] using hx j
  · have := hx i
    cases a <;> simp_all

/-- The effect of a free variable on `Ψ`: half the difference between fixing it to 0 and to 1. The second difference `Δᵢⱼ` of
(4.1) is `difference i (difference j Ψ)`. It vanishes unless `i` and `j` are distinct and free. -/
def difference (i : ι) (Ψ : Restriction ι → ℝ) (ρ : Restriction ι) : ℝ :=
  if ρ i = none then (Ψ (update ρ i (some false)) - Ψ (update ρ i (some true))) / 2 else 0

@[simp] theorem difference_difference_self (i : ι) (Ψ : Restriction ι → ℝ) (ρ : Restriction ι) :
    difference i (difference i Ψ) ρ = 0 := by
  simp [difference]

variable [Fintype ι]

/-- The mean of `F` on the subcube of `ρ`. -/
def meanOn (F : (ι → Bool) → ℝ) (ρ : Restriction ι) : ℝ := (unif (ι → Bool)).ex fun x => F (ρ.fill x)

/-- Up to an error `ε`, the function `F` and all its restrictions have level-two sum at most `L`: some function `Ψ` of subcubes
exceeds the mean by at most `ε`, and its second differences are small in total. The double sum counts each pair twice. -/
def LevelTwoWithin (ε L : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ Ψ : Restriction ι → ℝ, ∀ ρ, Ψ ρ - meanOn F ρ ∈ Set.Icc 0 ε ∧ ∑ i, ∑ j, |difference i (difference j Ψ) ρ| ≤ 2 * L

open Classical in
/-- `F_P`, the indicator of the inputs that `P` accepts by not vanishing. -/
def accepts {α K : Type} [Zero K] (P : α → K) (x : α) : ℝ := if P x ≠ 0 then 1 else 0

/-! ## Sums over restrictions -/

/-- The sum of `H` over all restrictions, where the variable `i` in the state `s` contributes the factor `c i s`. -/
def restrictionSum (c : ι → Option Bool → ℝ) (H : Restriction ι → ℝ) : ℝ := ∑ ρ : Restriction ι, (∏ i, c i (ρ i)) * H ρ

variable {c : ι → Option Bool → ℝ} {H H' : Restriction ι → ℝ}

theorem sum_states (f : Option Bool → ℝ) : ∑ s, f s = f none + f (some false) + f (some true) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  ring

theorem restrictionSum_add : restrictionSum c (fun ρ => H ρ + H' ρ) = restrictionSum c H + restrictionSum c H' := by
  simp only [restrictionSum, mul_add, sum_add_distrib]

theorem restrictionSum_sub : restrictionSum c (fun ρ => H ρ - H' ρ) = restrictionSum c H - restrictionSum c H' := by
  simp only [restrictionSum, mul_sub, sum_sub_distrib]

theorem restrictionSum_const_mul (a : ℝ) : restrictionSum c (fun ρ => a * H ρ) = a * restrictionSum c H := by
  simp only [restrictionSum, mul_sum, mul_left_comm a]

theorem restrictionSum_sum {α : Type} (s : Finset α) (H : α → Restriction ι → ℝ) :
    restrictionSum c (fun ρ => ∑ a ∈ s, H a ρ) = ∑ a ∈ s, restrictionSum c (H a) := by
  simp only [restrictionSum, mul_sum]
  exact sum_comm

theorem restrictionSum_mono (hc : ∀ i s, 0 ≤ c i s) (h : ∀ ρ, H ρ ≤ H' ρ) : restrictionSum c H ≤ restrictionSum c H' :=
  sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (h ρ) (prod_nonneg fun i _ => hc i _)

theorem restrictionSum_nonneg (hc : ∀ i s, 0 ≤ c i s) (h : ∀ ρ, 0 ≤ H ρ) : 0 ≤ restrictionSum c H :=
  sum_nonneg fun ρ _ => mul_nonneg (prod_nonneg fun i _ => hc i _) (h ρ)

theorem abs_restrictionSum_le (hc : ∀ i s, 0 ≤ c i s) (h : ∀ ρ, |H ρ| ≤ H' ρ) : |restrictionSum c H| ≤ restrictionSum c H' :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun ρ _ => by
    have weight : 0 ≤ ∏ i, c i (ρ i) := prod_nonneg fun i _ => hc i _
    rw [abs_mul, abs_of_nonneg weight]
    exact mul_le_mul_of_nonneg_left (h ρ) weight

/-- The sum of a product over the variables is a product of sums. -/
theorem restrictionSum_prod (e : ι → Option Bool → ℝ) :
    restrictionSum c (fun ρ => ∏ i, e i (ρ i)) = ∏ i, ∑ s, c i s * e i s := by
  simp only [restrictionSum, ← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem prod_update_factor (c : ι → Option Bool → ℝ) (i : ι) (e : Option Bool → ℝ) (ρ : Restriction ι) :
    ∏ j, update c i e j (ρ j) = e (ρ i) * ∏ j ∈ univ.erase i, c j (ρ j) := by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  exact congrArg _ (prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])

/-- An operator that acts on the variable `i` where it is free has the effect of replacing the factors of `i`. -/
theorem restrictionSum_of_free (c : ι → Option Bool → ℝ) (i : ι) (e : Option Bool → ℝ) (H : Restriction ι → ℝ) :
    restrictionSum c (fun ρ => if ρ i = none then ∑ s, e s * H (update ρ i s) else 0) =
      c i none * restrictionSum (update c i e) H := by
  have others (ρ : Restriction ι) (s) : ∏ j ∈ univ.erase i, c j (update ρ i s j) = ∏ j ∈ univ.erase i, c j (ρ j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  simp only [restrictionSum, mul_ite, mul_zero, mul_sum, prod_update_factor]
  rw [← sum_filter, ← sum_product']
  refine sum_nbij' (fun p => update p.1 i p.2) (fun ρ => (update ρ i none, ρ i)) (by simp) (by simp) ?_ (by simp) ?_
  · rintro ⟨ρ, s⟩ h
    have free : ρ i = none := by simpa using h
    simp [← free]
  · rintro ⟨ρ, s⟩ h
    have free : ρ i = none := by simpa using h
    simp only [others, update_self, ← mul_prod_erase _ (fun j => c j (ρ j)) (mem_univ i), free]
    ring

/-- The factors that take the difference between the two values of a variable. -/
def signFactor : Option Bool → ℝ
  | none => 0
  | some a => bitSign a / 2

theorem restrictionSum_difference (c : ι → Option Bool → ℝ) (i : ι) (H : Restriction ι → ℝ) :
    restrictionSum c (difference i H) = c i none * restrictionSum (update c i signFactor) H := by
  rw [← restrictionSum_of_free]
  refine congrArg _ (funext fun ρ => if_congr Iff.rfl ?_ rfl)
  simp only [sum_states, signFactor, bitSign_false, bitSign_true]
  ring

/-- The product rule. -/
theorem hasDerivAt_restrictionSum {c : ℝ → ι → Option Bool → ℝ} {c' : ι → Option Bool → ℝ} {t : ℝ}
    (h : ∀ i s, HasDerivAt (c · i s) (c' i s) t) (H : Restriction ι → ℝ) :
    HasDerivAt (fun t => restrictionSum (c t) H) (∑ i, restrictionSum (update (c t) i (c' i)) H) t := by
  refine (HasDerivAt.fun_sum fun (ρ : Restriction ι) _ =>
    (HasDerivAt.fun_finsetProd fun i _ => h i (ρ i)).mul_const (H ρ)).congr_deriv ?_
  simp only [restrictionSum, prod_update_factor, sum_mul, smul_eq_mul, mul_comm (c' _ _)]
  exact sum_comm

@[fun_prop] theorem continuous_restrictionSum {X : Type} [TopologicalSpace X] {c : X → ι → Option Bool → ℝ}
    {H : X → Restriction ι → ℝ} (hc : ∀ i s, Continuous (c · i s)) (hH : ∀ ρ, Continuous (H · ρ)) :
    Continuous fun t => restrictionSum (c t) (H t) :=
  continuous_finsetSum _ fun ρ _ => (continuous_finsetProd _ fun i _ => hc i _).mul (hH ρ)

end Forrelation
