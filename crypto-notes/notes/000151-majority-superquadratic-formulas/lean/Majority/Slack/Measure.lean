import Majority.Background.Restrictions

/-!
# The measure Φ

The definition, and Lemma 10.2: Φ is at least the mean square of the sensitivity, and shrinks by about p².

The face at x in the directions i, j has the corners x, x⊕i, x⊕j and x⊕ij. We allow i = j, and then the face is an edge
that is traversed twice. In this way every statement about faces covers the edges too.
-/

namespace Majority
open Complexity Finset

variable {ι : Type} [DecidableEq ι]

/-- |∂ᵢ∂ⱼf(x)|. For i = j it is twice |∂ᵢf(x)|. -/
def secondDifference (f : BoolFn ι) (i j : ι) (x : ι → Bool) : ℕ :=
  Int.natAbs ((f x).toNat - (f (flipAt i x)).toNat - (f (flipAt j x)).toNat + (f (flipAt j (flipAt i x))).toNat)

theorem Slack.secondDifference_self (f : BoolFn ι) (i : ι) (x : ι → Bool) :
    (secondDifference f i i x : ℝ) = 2 * if f (flipAt i x) ≠ f x then 1 else 0 := by
  cases h : f x <;> cases h' : f (flipAt i x) <;> simp [secondDifference, h, h']

theorem Slack.secondDifference_restrict [Fintype ι] (f : BoolFn ι) (ρ : Restriction ι) (i j : ι) (x : ι → Bool) :
    (secondDifference (f ↾ ρ) i j x : ℝ) = if {i, j} ⊆ free ρ then (secondDifference f i j (ρ.fill x) : ℝ) else 0 := by
  by_cases hi : i ∈ free ρ <;> by_cases hj : j ∈ free ρ <;>
    simp [secondDifference, Majority.restrict, fill_flipAt, insert_subset_iff, hi, hj]

/-- The sum of rᵢ rⱼ over the four corners of a face. -/
def Slack.cornerProducts (r : ι → (ι → Bool) → ℤ) (i j : ι) (x : ι → Bool) : ℤ :=
  ([x, flipAt i x, flipAt j x, flipAt j (flipAt i x)].map fun y => r i y * r j y).sum

variable [Fintype ι] {p : ℝ}
open Slack

/-- The mean of a square can be counted face by face. -/
theorem Slack.ex_sum_cornerProducts (r : ι → (ι → Bool) → ℤ) :
    ((unif (ι → Bool)).ex fun x => ∑ i, ∑ j, (cornerProducts r i j x : ℝ)) =
      4 * (unif (ι → Bool)).ex fun x => (∑ i, (r i x : ℝ)) ^ 2 := by
  simp only [sq, sum_mul_sum]
  simp only [Law.ex_sum, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [cornerProducts, List.map, List.sum_cons, List.sum_nil, add_zero, Int.cast_add, Int.cast_mul, Law.ex_add]
  linarith [ex_flipAt i fun y => r i y * r j y, ex_flipAt j fun y => r i y * r j y,
    ex_flipAt i fun y => r i (flipAt j y) * r j (flipAt j y)]

/-- **Definition 10.1.** We sum over ordered pairs, so that the diagonal gives the first derivatives. -/
noncomputable def Φ (f : BoolFn ι) : ℝ := ((unif (ι → Bool)).ex fun x => ∑ i, ∑ j, (secondDifference f i j x : ℝ)) / 2

theorem Φ_const (b : Bool) : Φ (fun _ => b : BoolFn ι) = 0 := by simp [Φ, secondDifference]

theorem Φ_not (f : BoolFn ι) : Φ (fun x => !f x) = Φ f := by
  have h (i j x) : secondDifference (fun x => !f x) i j x = secondDifference f i j x := by
    simp only [secondDifference]
    cases f x <;> cases f (flipAt i x) <;> cases f (flipAt j x) <;> cases f (flipAt j (flipAt i x)) <;> rfl
  simp only [Φ, h]

theorem Φ_variable (k : ι) : Φ (fun x => x k) = 1 := by
  have h (i j : ι) (x : ι → Bool) :
      (secondDifference (fun x => x k) i j x : ℝ) = if k = j then if k = i then 2 else 0 else 0 := by
    simp only [secondDifference, flipAt_apply]
    split_ifs <;> cases x k <;> simp
  simp [Φ, h]

/-- **Lemma 10.2.** Parity has the largest possible second difference on every face. -/
theorem Φ_parity : Φ (parity (univ : Finset ι)) = Fintype.card ι ^ 2 := by
  have h (i j : ι) (x : ι → Bool) : secondDifference (parity univ) i j x = 2 := by
    simp only [secondDifference, parity_flipAt, mem_univ, decide_true]
    cases parity univ x <;> rfl
  simp only [Φ, h, sum_const, card_univ, nsmul_eq_mul, Law.ex_const, Nat.cast_ofNat]
  ring

/-- **Lemma 10.2.** On a face with |∂f| = 0, 1, 2, both directions are sensitive at 0, 1, 4 of the corners. -/
theorem ex_sensitivity_sq_le_Φ (f : BoolFn ι) : ((unif (ι → Bool)).ex fun x => (sensitivity f x : ℝ) ^ 2) ≤ Φ f := by
  let r (i x) : ℤ := (f (flipAt i x) != f x).toNat
  have sum (x) : ∑ i, (r i x : ℝ) = sensitivity f x := by
    rw [sensitivity_eq_sum]
    exact sum_congr rfl fun i _ => by cases h : f x <;> cases h' : f (flipAt i x) <;> simp [r, h, h']
  have face (i j x) : cornerProducts r i j x ≤ 2 * secondDifference f i j x := by
    simp only [cornerProducts, List.map, r, secondDifference, flipAt_comm i j, flipAt_flipAt]
    cases f x <;> cases f (flipAt i x) <;> cases f (flipAt j x) <;> cases f (flipAt j (flipAt i x)) <;> decide
  have h : ((unif (ι → Bool)).ex fun x => ∑ i, ∑ j, (cornerProducts r i j x : ℝ)) ≤
      (unif (ι → Bool)).ex fun x => ∑ i, ∑ j, 2 * (secondDifference f i j x : ℝ) :=
    Law.ex_mono _ fun x => sum_le_sum fun i _ => sum_le_sum fun j _ => by exact_mod_cast face i j x
  simp only [ex_sum_cornerProducts, sum, ← mul_sum, Law.ex_const_mul] at h
  rw [Φ]
  linarith

/-- **Lemma 10.2.** -/
theorem totalInfluence_sq_le_Φ (f : BoolFn ι) : totalInfluence f ^ 2 ≤ Φ f :=
  (Law.ex_sq_le _ _).trans (ex_sensitivity_sq_le_Φ f)

/-- **Lemma 10.2.** An edge survives a restriction with probability p, and a face with probability p². -/
theorem ex_Φ_restrict (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : BoolFn ι) :
    ((ℛ ι p).ex fun ρ => Φ (f ↾ ρ)) = p ^ 2 * Φ f + (p - p ^ 2) * totalInfluence f := by
  let d (i j : ι) : ℝ := (unif (ι → Bool)).ex fun x => secondDifference f i j x
  have face (i j) : ((ℛ ι p).ex fun ρ => (unif (ι → Bool)).ex fun x => secondDifference (f ↾ ρ) i j x) =
      p ^ 2 * d i j + if i = j then (p - p ^ 2) * d i j else 0 := by
    simp only [Slack.secondDifference_restrict]
    rw [ex_subset_free h0 h1 {i, j} fun x => secondDifference f i j x]
    split_ifs with h
    · simp [h, d]; ring
    · rw [card_pair h, add_zero]
  have edges : ∑ i, d i i = 2 * totalInfluence f := by
    simp only [d, Slack.secondDifference_self, totalInfluence, sensitivity_eq_sum, Law.ex_sum, Law.ex_const_mul, mul_sum]
  simp only [Φ, Law.ex_div_const, Law.ex_sum, face, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← mul_sum, edges]
  simp only [d]
  ring

end Majority
