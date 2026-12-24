import CollisionMemory.Reaction.Matchings
import CollisionMemory.Analysis.Gram

/-!
# Parts of a Gram kernel

A kernel belongs to a component of some vectors if their Gram kernel remains a Gram kernel when it is subtracted. This file
finds such parts in powers and in exponentials.
-/

noncomputable section
namespace CollisionMemory.Reaction
open Finset Filter ComplexConjugate
variable {α X : Type} {K : α → α → ℂ}

/-- The tail of a series of Gram kernels. -/
theorem isGram_tail {term : ℕ → α → α → ℂ} (gram : ∀ m, IsGram (term m))
    (lim : ∀ p q, Tendsto (fun n => ∑ m ∈ range n, term m p q) atTop (nhds (K p q))) (n : ℕ) :
    IsGram fun p q => K p q - ∑ m ∈ range n, term m p q := by
  refine IsGram.of_tendsto (fun N => IsGram.sum (Ico n N) fun m _ => gram m) fun p q => ((lim p q).sub_const _).congr' ?_
  filter_upwards [eventually_ge_atTop n] with N le
  exact (sum_Ico_eq_sub _ le).symm

theorem tendsto_expSlope_terms (t x : ℂ) :
    Tendsto (fun n => ∑ m ∈ range n, t ^ m * x ^ (m + 1) / (m + 1).factorial) atTop (nhds (expSlope t x)) := by
  unfold expSlope
  split_ifs with zero
  · exact (tendsto_add_atTop_iff_nat 1).1 (tendsto_const_nhds.congr fun n => by simp [sum_range_succ', zero])
  · refine ((((tendsto_add_atTop_iff_nat 1).2 (tendsto_exp_series (t * x))).sub_const 1).div_const t).congr fun n => ?_
    simp only [sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_right]
    rw [div_eq_iff zero, sum_mul]
    exact sum_congr rfl fun m _ => by rw [mul_pow]; ring

/-- The exponential of a sum of Gram kernels contains the product of any of them. -/
theorem isGram_exp_sub_prod {P : Type} {part : P → α → α → ℂ} (gram : ∀ i, IsGram (part i)) (l : List P)
    (rest : IsGram fun p q => K p q - (l.map (part · p q)).sum) :
    IsGram K ∧ IsGram fun p q => Complex.exp (K p q) - (l.map (part · p q)).prod := by
  have tail {K : α → α → ℂ} (h : IsGram K) := isGram_tail (term := fun m p q => K p q ^ m / m.factorial)
    (fun m => ((h.pow m).smul (r := (m.factorial : ℝ)⁻¹) (by positivity)).congr fun _ _ => by push_cast; ring)
    fun p q => tendsto_exp_series (K p q)
  induction l generalizing K with
  | nil =>
    have h : IsGram K := rest.congr fun _ _ => by simp
    exact ⟨h, (tail h 1).congr fun _ _ => by simp⟩
  | cons i l ih =>
    obtain ⟨others, contains⟩ := ih (K := fun p q => K p q - part i p q) (rest.congr fun _ _ => by simp [sub_sub])
    refine ⟨(others.add (gram i)).congr fun _ _ => sub_add_cancel _ _,
      ((((tail (gram i) 2).mul others.exp).add others.exp).add ((gram i).mul contains)).congr fun p q => ?_⟩
    rw [show Complex.exp (K p q) = Complex.exp (part i p q) * Complex.exp (K p q - part i p q) by
      rw [← Complex.exp_add, add_sub_cancel]]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, List.map_cons,
      List.prod_cons]
    ring

/-- The square of a sum contains each pair of a matching twice. -/
theorem isGram_sq_sub_pairs [DecidableEq X] {x : X → α → α → ℂ} (gram : ∀ j, IsGram (x j)) {π : List (X × X)}
    (matching : IsMatching π) (s : Finset X) (within : ∀ i ∈ π, i.1 ∈ s ∧ i.2 ∈ s) :
    IsGram fun p q => (∑ j ∈ s, x j p q) ^ 2 - 2 * (π.map fun i => x i.1 p q * x i.2 p q).sum := by
  induction π generalizing s with
  | nil => exact ((IsGram.sum s fun j _ => gram j).pow 2).congr fun _ _ => by simp
  | cons i π ih =>
    obtain ⟨ne, first, second, matching⟩ := matching
    rw [List.forall_mem_cons] at within
    have others := ih matching ((s.erase i.1).erase i.2) fun j mem => by
      simp [first j mem, second j mem, within.2 j mem]
    have cross := ((gram i.1).add (gram i.2)).mul (IsGram.sum ((s.erase i.1).erase i.2) fun j _ => gram j)
    refine (((((gram i.1).pow 2).add ((gram i.2).pow 2)).add (cross.add cross)).add others).congr fun p q => ?_
    rw [← add_sum_erase s _ within.1.1, ← add_sum_erase (s.erase i.1) _ (mem_erase.2 ⟨ne.symm, within.1.2⟩),
      List.map_cons, List.sum_cons]
    ring

/-- Let `Q` be the sum of the kernels `x j`. The series `(exp (tQ) - 1) / t` contains `Q`, and `t` times the products over the
pairs of a matching. -/
theorem isGram_expSlope_sub [Fintype X] [DecidableEq X] {t : α → α → ℂ} {x : X → α → α → ℂ} (ht : IsGram t)
    (gram : ∀ j, IsGram (x j)) {π : List (X × X)} (matching : IsMatching π) :
    IsGram fun p q => expSlope (t p q) (∑ j, x j p q) - ∑ j, x j p q -
      t p q * (π.map fun i => x i.1 p q * x i.2 p q).sum := by
  have total := IsGram.sum univ fun j _ => gram j
  have tail := isGram_tail (term := fun m p q => t p q ^ m * (∑ j, x j p q) ^ (m + 1) / (m + 1).factorial)
    (fun m => (((ht.pow m).mul (total.pow (m + 1))).smul (r := ((m + 1).factorial : ℝ)⁻¹)
      (by positivity)).congr fun _ _ => by rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul])
    (fun p q => tendsto_expSlope_terms _ _) 2
  refine (tail.add ((ht.mul (isGram_sq_sub_pairs gram matching univ (by simp))).smul (r := 2⁻¹) (by norm_num))).congr
    fun p q => ?_
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial]
  push_cast
  ring

end CollisionMemory.Reaction
