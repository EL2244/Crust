import Shared.Probability.Fourier.Cube
import Shared.ProofSystems.Bazzi.Encoding
/-!
# Fourier concentration of narrow CNFs

The theorem of Linial, Mansour and Nisan in depth two: a CNF of width `w` has Fourier weight at most `2 / 2ᵗ` above level
`12 w t` (`fourier_tail_le`). The proof applies the encoding behind the switching lemma directly, with no random restriction.
The part of the Fourier expansion that contains all variables of `T` is nonzero only on subcubes from which `T` can be named,
and few sets can be named.
-/
noncomputable section
namespace ProofSystems.Bazzi
open Finset Cube
variable {V : Type}

open Classical in
/-- The 0/1 function of a property. -/
def indicator (P : (V → Bool) → Prop) (x : V → Bool) : ℝ := if P x then 1 else 0

theorem indicator_nonneg (P : (V → Bool) → Prop) (x : V → Bool) : 0 ≤ indicator P x := by
  unfold indicator; split_ifs <;> norm_num

theorem indicator_le_one (P : (V → Bool) → Prop) (x : V → Bool) : indicator P x ≤ 1 := by
  unfold indicator; split_ifs <;> norm_num

variable [DecidableEq V]

theorem chi_flip (i : V) (S : Finset V) (x : V → Bool) : chi S (flipSet {i} x) = if i ∈ S then -chi S x else chi S x := by
  have sign (v : V) : bitSign (flipSet {i} x v) = (if v = i then -1 else 1) * bitSign (x v) := by
    by_cases h : v = i <;> simp [flipSet, h]
  simp only [chi, sign, prod_mul_distrib, prod_ite_eq']
  split_ifs <;> simp

theorem InSubcube.flip {T : Finset V} {x y : V → Bool} (h : InSubcube T x y) {i : V} (hi : i ∈ T) :
    InSubcube T x (flipSet {i} y) := fun v hv => by
  have : v ≠ i := fun e => hv (e ▸ hi)
  simp [flipSet, this, h v hv]

variable [Fintype V]

/-- The part of the Fourier expansion of `f` whose monomials contain all of `T`. -/
def laplacian (T : Finset V) (f : (V → Bool) → ℝ) (x : V → Bool) : ℝ := ∑ S, (if T ⊆ S then coeff f S else 0) * chi S x

theorem laplacian_empty (f : (V → Bool) → ℝ) (x : V → Bool) : laplacian ∅ f x = f x := by
  simp only [laplacian, empty_subset, ite_true, sum_coeff_mul_chi]

theorem laplacian_insert (i : V) (T : Finset V) (f : (V → Bool) → ℝ) (x : V → Bool) :
    laplacian (insert i T) f x = (laplacian T f x - laplacian T f (flipSet {i} x)) / 2 := by
  simp only [laplacian, ← sum_sub_distrib, sum_div, insert_subset_iff, chi_flip]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S <;> by_cases hT : T ⊆ S <;> simp [hi, hT]

theorem abs_laplacian_le {f : (V → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) (T : Finset V) (x : V → Bool) :
    |laplacian T f x| ≤ 1 := by
  induction T using Finset.induction_on generalizing x with
  | empty => rw [laplacian_empty]; exact hf x
  | insert i T _ ih =>
    have h₁ := abs_le.1 (ih x)
    have h₂ := abs_le.1 (ih (flipSet {i} x))
    rw [laplacian_insert, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

theorem exists_laplacian_ne_zero {f : (V → Bool) → ℝ} {U T : Finset V} {x : V → Bool} (h : laplacian (U ∪ T) f x ≠ 0) :
    ∃ x', InSubcube U x x' ∧ laplacian T f x' ≠ 0 := by
  induction U using Finset.induction_on generalizing T with
  | empty => exact ⟨x, fun _ _ => rfl, by simpa using h⟩
  | insert i U _ ih =>
    obtain ⟨y, hy, ne⟩ := ih (T := insert i T) (by simpa using h)
    have hy' : InSubcube (insert i U) x y := fun v hv => hy v fun h => hv (mem_insert_of_mem h)
    by_cases zero : laplacian T f y = 0
    · exact ⟨_, hy'.flip (mem_insert_self i U), fun e => ne (by simp [laplacian_insert, zero, e])⟩
    · exact ⟨y, hy', zero⟩

theorem exists_named_of_laplacian {Φ : CNF V} {T : Finset V} {x : V → Bool} (h : laplacian T (indicator Φ.Holds) x ≠ 0) :
    ∃ y, InSubcube T x y ∧ Named Φ y T := by
  refine exists_named (Deep := fun T x => laplacian T (indicator Φ.Holds) x ≠ 0) ?_ ?_ h
  · exact fun T x h U hU => exists_laplacian_ne_zero (by rwa [union_sdiff_of_subset hU])
  · intro T x h hT
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hT
    obtain ⟨y, hy, ne⟩ := exists_laplacian_ne_zero (U := T) (T := insert i ∅) (f := indicator Φ.Holds) (x := x)
      (by simpa [hi] using h)
    rw [laplacian_insert, laplacian_empty, laplacian_empty] at ne
    by_cases h₁ : Φ.Holds y <;> by_cases h₂ : Φ.Holds (flipSet {i} y)
    · simp [indicator, h₁, h₂] at ne
    · exact ⟨⟨y, hy, h₁⟩, _, hy.flip hi, h₂⟩
    · exact ⟨⟨_, hy.flip hi, h₂⟩, y, hy, h₁⟩
    · simp [indicator, h₁, h₂] at ne

/-- The Fourier weight on the supersets of `T` is at most `2 ^ |T|` times the probability that `T` can be named. -/
theorem weight_supersets_le (Φ : CNF V) (T : Finset V) :
    ∑ S, (if T ⊆ S then coeff (indicator Φ.Holds) S ^ 2 else 0) ≤ 2 ^ T.card * (unif (V → Bool)).pr (Named Φ · T) := by
  have pointwise (x) : laplacian T (indicator Φ.Holds) x ^ 2 ≤ ∑ F ∈ T.powerset, indicator (Named Φ · T) (flipSet F x) := by
    by_cases zero : laplacian T (indicator Φ.Holds) x = 0
    · simpa [zero] using sum_nonneg fun F (_ : F ∈ T.powerset) => indicator_nonneg (Named Φ · T) (flipSet F x)
    obtain ⟨y, hy, named⟩ := exists_named_of_laplacian zero
    have e : flipSet (T.filter fun v => x v ≠ y v) x = y := funext fun v => by
      by_cases hv : v ∈ T
      · simp only [flipSet, mem_filter, hv]; cases x v <;> cases y v <;> simp
      · simp [flipSet, hv, hy v hv]
    refine le_trans ?_ (single_le_sum (fun F _ => indicator_nonneg _ (flipSet F x))
      (mem_powerset.2 (filter_subset (fun v => x v ≠ y v) T)))
    rw [e, indicator, ite_eq_left named, sq_le_one_iff_abs_le_one]
    exact abs_laplacian_le (fun x => by rw [abs_of_nonneg (indicator_nonneg _ x)]; exact indicator_le_one _ x) T x
  have shift (F : Finset V) : ((unif (V → Bool)).ex fun x => indicator (Named Φ · T) (flipSet F x)) =
      (unif (V → Bool)).pr (Named Φ · T) :=
    ex_unif_comp (law_bijective (Function.Involutive.bijective (f := flipSet F) fun x => funext fun v => by
      by_cases h : v ∈ F <;> simp [flipSet, h])) (indicator (Named Φ · T))
  calc _ = (unif (V → Bool)).ex fun x => laplacian T (indicator Φ.Holds) x ^ 2 := by
        rw [← parseval]
        unfold laplacian
        simp only [coeff_sum_mul_chi]
        exact sum_congr rfl fun S _ => by split_ifs <;> simp
    _ ≤ _ := Law.ex_mono _ pointwise
    _ = _ := by simp [Law.ex_sum, shift]

/-- An exponential moment of the Fourier spectrum. -/
theorem sum_pow_mul_coeff_sq_le {Φ : CNF V} {w : ℕ} (hw : ∀ C ∈ Φ, C.vars.card ≤ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (small : (1 + 4 * δ) ^ w ≤ 3 / 2) : ∑ S : Finset V, (1 + δ) ^ S.card * coeff (indicator Φ.Holds) S ^ 2 ≤ 2 := by
  calc _ = ∑ T : Finset V, δ ^ T.card * ∑ S, (if T ⊆ S then coeff (indicator Φ.Holds) S ^ 2 else 0) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_pow_card, sum_mul, show S.powerset = univ.filter (· ⊆ S) by ext; simp, sum_filter]
        simp
    _ ≤ ∑ T : Finset V, δ ^ T.card * (2 ^ T.card * (unif (V → Bool)).pr (Named Φ · T)) :=
        sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (weight_supersets_le Φ T) (pow_nonneg hδ _)
    _ ≤ 2 := by
        simp only [Law.pr, ← Law.ex_const_mul, ← Law.ex_sum]
        refine Law.ex_le_const _ fun y => le_trans (le_of_eq (sum_congr rfl fun T _ => ?_))
          (sum_named_le hw (δ := 2 * δ) (by positivity) (by rwa [show 2 * (2 * δ) = 4 * δ by ring]) y)
        split_ifs <;> simp [mul_pow, mul_comm]

/-- **Linial–Mansour–Nisan for CNFs.** If no clause has more than `w` variables, the Fourier weight above level `12 w t` is at
most `2 / 2ᵗ`. -/
theorem fourier_tail_le {Φ : CNF V} {w : ℕ} (pos : 0 < w) (hw : ∀ C ∈ Φ, C.vars.card ≤ w) (t : ℕ) :
    ∑ S ∈ univ.filter fun S : Finset V => 12 * w * t < S.card, coeff (indicator Φ.Holds) S ^ 2 ≤ 2 / 2 ^ t := by
  have hw₀ : (0 : ℝ) < w := by exact_mod_cast pos
  obtain ⟨δ, hδ, e⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ w * δ = 1 / 12 := ⟨1 / (12 * w), by positivity, by field_simp⟩
  have small : (1 + 4 * δ) ^ w ≤ 3 / 2 := by
    have h₁ : (1 + 4 * δ) ^ w ≤ Real.exp (4 * δ) ^ w :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * δ)]) w
    rw [← Real.exp_nat_mul, show w * (4 * δ) = 1 / 3 by linarith] at h₁
    have h₂ : Real.exp (1 / 3) * Real.exp (-(1 / 3)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.add_one_le_exp (-(1 / 3)), Real.exp_pos (1 / 3)]
  have large : 2 ≤ (1 + δ) ^ (12 * w) := le_trans (by push_cast; linarith) (one_add_mul_le_pow (by linarith) _)
  rw [le_div_iff₀ (by positivity), sum_mul, sum_filter]
  refine le_trans (sum_le_sum fun S _ => ?_) (sum_pow_mul_coeff_sq_le hw hδ small)
  split_ifs with h
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc (2 : ℝ) ^ t ≤ ((1 + δ) ^ (12 * w)) ^ t := pow_le_pow_left₀ (by norm_num) large t
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) h.le
  · positivity

/-- So a narrow CNF is close in the mean square to a polynomial of low degree, the head of its Fourier expansion. -/
theorem exists_approximation {Φ : CNF V} {w : ℕ} (pos : 0 < w) (hw : ∀ C ∈ Φ, C.vars.card ≤ w) (t : ℕ) :
    ∃ p : (V → Bool) → ℝ, DegreeLE p (12 * w * t) ∧
      ((unif (V → Bool)).ex fun x => (p x - indicator Φ.Holds x) ^ 2) ≤ 2 / 2 ^ t := by
  refine ⟨fun x => ∑ S, (if 12 * w * t < S.card then 0 else coeff (indicator Φ.Holds) S) * chi S x,
    fun S hS => by rw [coeff_sum_mul_chi, ite_eq_left hS], le_trans (le_of_eq ?_) (fourier_tail_le pos hw t)⟩
  rw [← parseval, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  rw [coeff_sub, coeff_sum_mul_chi]
  split_ifs <;> simp

end ProofSystems.Bazzi
