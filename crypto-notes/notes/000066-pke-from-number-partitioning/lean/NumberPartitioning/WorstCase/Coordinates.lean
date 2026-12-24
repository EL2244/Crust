import NumberPartitioning.Background.Coefficients
import Shared.Probability.Basic

/-!
# Step 4: coordinates

There are `r` fixed combined elements `g` and `n` further ones. Each further element `y` in turn takes the place `j` among
the `g`. If lattice reduction then finds a relation with the coefficient `h ≠ 0` at that place, the relation expresses `h y`
by the other `g`, and we call `y` usable. Where the paper shuffles the elements and looks for a popular `h`, our algorithm
tries every `j` and `h`.
-/

noncomputable section
namespace NumberPartitioning.WorstCase
open Finset

variable {q r n K : ℕ}

/-- The fixed elements, with the one at the place `j` replaced by the further element `o`. -/
def replace (j : Fin r) (o : Fin n) : Fin r → Fin r ⊕ Fin n := Function.update Sum.inl j (.inr o)

theorem replace_injective (j : Fin r) (o : Fin n) : Function.Injective (replace j o) :=
  Function.LeftInverse.injective (g := Sum.elim id fun _ => j) fun i => by by_cases h : i = j <;> simp [replace, h]

variable (find : (Fin r → ZMod q) → Fin r → Coeff K) (j : Fin r) (h : Coeff K)

/-- Lattice reduction finds a vanishing combination of the `y` that has the coefficient `h` at the place `j`. -/
abbrev Expresses (y : Fin r → ZMod q) : Prop := combination (find y) y = 0 ∧ find y j = h

/-- The coordinates of the further element `o`. -/
def coordinates (y : Fin r ⊕ Fin n → ZMod q) (o : Fin n) : Fin r → Coeff K := find fun i => y (replace j o i)

/-- The usable further elements. -/
def usable (y : Fin r ⊕ Fin n → ZMod q) : Finset (Fin n) := {o | Expresses find j h fun i => y (replace j o i)}

/-- Each further element is usable with the same probability, so many of them often are. -/
theorem pr_many_usable (μ : Law (ZMod q)) (hn : 0 < n) (M : ℕ) :
    (μ.iid (Fin r)).pr (Expresses find j h) - M / n ≤ (μ.iid (Fin r ⊕ Fin n)).pr fun y => M ≤ #(usable find j h y) := by
  have pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have each (o : Fin n) : ((μ.iid (Fin r ⊕ Fin n)).pr fun y => Expresses find j h fun i => y (replace j o i)) =
      (μ.iid (Fin r)).pr (Expresses find j h) :=
    congrArg (Law.pr · (Expresses find j h)) (Law.pi_map_comp (fun _ => μ) (replace_injective j o))
  have mean : ((μ.iid (Fin r ⊕ Fin n)).ex fun y => #(usable find j h y) / n) = (μ.iid (Fin r)).pr (Expresses find j h) := by
    unfold usable
    rw [Law.ex_div_const,
      Law.ex_card_filter _ _ fun o (y : Fin r ⊕ Fin n → ZMod q) => Expresses find j h fun i => y (replace j o i),
      sum_congr rfl fun o _ => each o]
    simp [hn.ne']
  rw [← mean, sub_le_iff_le_add']
  exact Law.ex_le_add_pr _ (by positivity)
    (fun y => (div_le_one pos).2 (Nat.cast_le.2 (by simpa using card_le_univ (usable find j h y))))
    fun y few => div_le_div_of_nonneg_right (Nat.cast_le.2 (le_of_not_ge few)) pos.le

/-- A relation has a nonzero coefficient somewhere, so some place and coefficient are popular. -/
theorem exists_popular (ν : Law (Fin r → ZMod q)) {p : ℝ} (pos : 0 < p) (found : p ≤ ν.pr fun y => IsRelation y (find y)) :
    ∃ j h, h.val ≠ 0 ∧ p / (r * (2 * K + 1)) ≤ ν.pr (Expresses find j h) := by
  obtain ⟨-, ⟨j₀, -⟩, -⟩ := ν.exists_of_pr_pos (pos.trans_le found)
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 j₀.pos
  have union : ∑ _c : Fin r × Coeff K, p / (r * (2 * K + 1)) ≤
      ∑ c : Fin r × Coeff K, ν.pr fun y => c.2.val ≠ 0 ∧ Expresses find c.1 c.2 y :=
    calc _ = p := by simp; field_simp
      _ ≤ ν.pr fun y => ∃ c : Fin r × Coeff K, c.2.val ≠ 0 ∧ Expresses find c.1 c.2 y :=
          found.trans (ν.pr_mono fun y ⟨⟨j, nonzero⟩, vanishes⟩ => ⟨(j, find y j), nonzero, vanishes, rfl⟩)
      _ ≤ _ := ν.pr_exists_le _
  obtain ⟨⟨j, h⟩, -, popular⟩ := exists_le_of_sum_le ⟨(j₀, 0), mem_univ _⟩ union
  obtain ⟨_, nonzero, _⟩ := ν.exists_of_pr_pos (lt_of_lt_of_le (by positivity) popular)
  exact ⟨j, h, nonzero, popular.trans (ν.pr_mono fun _ => And.right)⟩

/-- **Step 4.** Suppose that the elements are independent draws from `μ ρ`, for a random `ρ`, and that a relation among `r`
of them is found with probability `p`. Then for some `j` and `h ≠ 0` it often happens that `M` further elements are
usable. -/
theorem many_have_coordinates {Ξ : Type} {ξ : Law Ξ} {μ : Ξ → Law (ZMod q)} {p : ℝ} (pos : 0 < p) (hn : 0 < n) (M : ℕ)
    (found : p ≤ ξ.ex fun ρ => ((μ ρ).iid (Fin r)).pr fun y => IsRelation y (find y)) : ∃ j h, h.val ≠ 0 ∧
      p / (r * (2 * K + 1)) - M / n ≤ ξ.ex fun ρ => ((μ ρ).iid (Fin r ⊕ Fin n)).pr fun y => M ≤ #(usable find j h y) := by
  obtain ⟨j, h, nonzero, popular⟩ := exists_popular find (ξ.bind fun ρ => (μ ρ).iid (Fin r)) pos found
  refine ⟨j, h, nonzero, le_trans ?_ (ξ.ex_mono fun ρ => pr_many_usable find j h (μ ρ) hn M)⟩
  rw [Law.ex_sub, Law.ex_const]
  exact sub_le_sub_right popular _

/-- As `h` is a unit, a vanishing signed sum of the coordinates gives a vanishing signed sum of the elements. -/
theorem combination_eq_zero_of_coordinates [Fact q.Prime] {find : (Fin r → ZMod q) → Fin r → Coeff K}
    {j : Fin r} {h : Coeff K} {y : Fin r ⊕ Fin n → ZMod q} {σ : Fin n → Coeff 1} (nonzero : h.val ≠ 0) (hK : K < q)
    (support : ∀ o ∉ usable find j h y, σ o = 0) (vanishes : ∀ i, ∑ o, (σ o).val * (coordinates find j y o i).val = 0) :
    combination σ (fun o => y (.inr o)) = 0 := by
  have unit : (h.val : ZMod q) ≠ 0 := fun zero => by
    have := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero) nonzero
    have := h.bounded
    omega
  have term (o : Fin n) : h.val * ((σ o).val * y (.inr o)) =
      -∑ i ∈ univ.erase j, ((σ o).val * (coordinates find j y o i).val : ℤ) * y (.inl i) := by
    by_cases used : o ∈ usable find j h y
    · obtain ⟨relation : ∑ i, (coordinates find j y o i).val * y (replace j o i) = 0,
          place : coordinates find j y o j = h⟩ :=
        (mem_filter.1 used).2
      rw [← add_sum_erase _ _ (mem_univ j), place, replace, Function.update_self,
        sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]] at relation
      simp only [Int.cast_mul, mul_assoc, ← mul_sum]
      linear_combination ((σ o).val : ZMod q) * relation
    · simp [support o used]
  refine (mul_eq_zero.1 ?_).resolve_left unit
  rw [combination, mul_sum, sum_congr rfl fun o _ => term o, sum_neg_distrib, sum_comm, neg_eq_zero]
  exact sum_eq_zero fun i _ => by rw [← sum_mul, ← Int.cast_sum, vanishes, Int.cast_zero, zero_mul]

end NumberPartitioning.WorstCase
