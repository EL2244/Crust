import AaronsonAmbainis.InfluentialVariable
import Shared.Quantum.Queries.Indicators

/-!
# A bounded polynomial with many symmetries is nearly constant

This is Lemma 9.2. The influences of the bits on a bounded polynomial of degree `d` add up to at most `2 d²`. Bits that a
symmetry exchanges have the same influence, so if every bit can be exchanged with many others, then no bit has much influence.
By the Aaronson–Ambainis conjecture (Theorem 9.1), the variance is then small. That theorem, and the use of the Markov
brothers' inequality, are imported from the formalization of the companion note 000140.
-/

noncomputable section
namespace TwoWeak.Concentration
open Finset Function Shared.Quantum
open AaronsonAmbainis.Certificates (allOff onlyOn sum_gains_le)
variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] {d : ℕ} {h : (X → Bool) → ℝ}

/-- The `L₁` influence of the bit `i`: by how much flipping it changes `h`, on average. -/
def influence (h : (X → Bool) → ℝ) (i : X) : ℝ := (unif (X → Bool)).ex fun x => |h x - h (update x i (!x i))|

theorem influence_rename (e : X ≃ X') (i : X) : influence (fun y => h (y ∘ e)) (e i) = influence h i := by
  rw [influence, influence, ← ex_unif_equiv (e.arrowCongr (.refl Bool)).symm]
  simp only [update_comp_eq_of_injective _ e.injective]
  rfl

variable (degree : DegreeIn (fun x : X → Bool => x) d h) (range : ∀ x, h x ∈ Set.Icc 0 1)
include degree range

/-- At any point, the gains from flipping single bits add up to at most `d²`. -/
theorem sum_gain_le (x : X → Bool) : ∑ i, max (h (update x i (!x i)) - h x) 0 ≤ d ^ 2 := by
  -- The switch `y i` flips the bit `i`, if that is a gain.
  let switched (y : X → Bool) (i : X) : Bool := if y i ∧ h x < h (update x i (!x i)) then !x i else x i
  have low : DegreeIn (fun y : X → Bool => y) d fun y => h (switched y) :=
    (degree.comp (g := switched) (m := 1) fun i => ⟨{i}, le_rfl, fun y y' same => by
      simp only [switched, show y i = y' i from same i (mem_singleton_self i)]⟩).mono (Nat.mul_one d).le
  refine le_trans (sum_le_sum fun i _ => le_of_eq ?_) (sum_gains_le low.hasCubeDegreeLE fun _ => range _)
  have none : switched allOff = x := by simp [switched, allOff]
  have one : switched (onlyOn i) = if h x < h (update x i (!x i)) then update x i (!x i) else x := by
    funext j
    obtain rfl | ne := eq_or_ne j i <;> split_ifs <;> simp [switched, onlyOn, *]
  rw [none, one]
  split_ifs with gain
  · exact max_eq_left (sub_nonneg.2 gain.le)
  · rw [sub_self, max_eq_right (sub_nonpos.2 (not_lt.1 gain))]

/-- The influences add up to at most `2 d²`. -/
theorem sum_influence_le : ∑ i, influence h i ≤ 2 * d ^ 2 := by
  simp only [influence, ← Law.ex_sum]
  refine Law.ex_le_const _ fun x => ?_
  have gains := sum_gain_le degree range x
  have losses := sum_gain_le (h := fun x => 1 + -h x) ((DegreeIn.const 1).add (degree.map (-·) neg_add))
    (fun x => ⟨by linarith [(range x).2], by linarith [(range x).1]⟩) x
  rw [two_mul]
  refine le_trans ?_ (sum_add_distrib.trans_le (add_le_add gains losses))
  exact sum_le_sum fun i _ => abs_le'.2
    ⟨le_add_of_nonneg_of_le (le_max_right _ _) (le_max_of_le_left (by linarith)),
      le_add_of_le_of_nonneg (le_max_of_le_left (by linarith)) (le_max_right _ _)⟩

/-- **Theorem 9.1,** the Aaronson–Ambainis conjecture. If all influences are small, so is the variance. -/
theorem aaronson_ambainis (pos : 1 ≤ d) {I : ℝ} (nonneg : 0 ≤ I) (small : ∀ i, influence h i ≤ I) :
    √((unif _).variance h) ^ 3 ≤ 1350 * d ^ 4 * I := by
  obtain zero | varies := ((unif _).variance_nonneg h).eq_or_lt
  · rw [← zero, Real.sqrt_zero, zero_pow three_ne_zero]
    positivity
  let e := Fintype.equivFin X
  have low : DegreeIn (fun y : Fin _ → Bool => y) d fun y => h (y ∘ e) :=
    (degree.comp (g := (· ∘ e)) (m := 1) fun i => ⟨{e i}, le_rfl, fun _ _ same => same _ (mem_singleton_self _)⟩).mono
      (Nat.mul_one d).le
  have same : ((unif (Fin _ → Bool)).variance fun y => h (y ∘ e)) = (unif _).variance h :=
    congrArg (Law.variance · id) (law_equiv (e.arrowCongr (.refl Bool)).symm h)
  obtain ⟨i, -, large⟩ := AaronsonAmbainis.influential_variable _ d _ _ pos low.hasCubeDegreeLE (fun _ => range _) same varies
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul varies.le, ← div_le_iff₀' (by positivity)]
  exact le_trans (by norm_num) (large.trans ((influence_rename e i).trans_le (small i)))

/-- **Lemma 9.2.** If the symmetries of `h` take each bit to at least `L` bits, then `√(Var h) ≤ 14 d² / L^(1/3)`. -/
theorem sqrt_variance_le_of_symmetric {L : ℕ} (pos : 0 < L)
    (orbits : ∀ i, ∃ S : Finset X, L ≤ S.card ∧ ∀ j ∈ S, ∃ e : Equiv.Perm X, (∀ x, h (x ∘ e) = h x) ∧ e i = j) :
    √((unif _).variance h) ≤ 14 * d ^ 2 / (L : ℝ) ^ (1 / 3 : ℝ) := by
  have nonneg (i) : 0 ≤ influence h i := Law.ex_nonneg _ _ fun _ => abs_nonneg _
  have small (i) : influence h i ≤ 2 * d ^ 2 / L := by
    obtain ⟨S, large, orbit⟩ := orbits i
    have equal (j) (hj : j ∈ S) : influence h j = influence h i := by
      obtain ⟨e, symmetry, rfl⟩ := orbit j hj
      simpa only [symmetry] using influence_rename (h := h) e i
    rw [le_div_iff₀' (by positivity)]
    calc L * influence h i ≤ S.card * influence h i := mul_le_mul_of_nonneg_right (Nat.cast_le.2 large) (nonneg i)
      _ = ∑ j ∈ S, influence h j := by rw [sum_congr rfl equal, sum_const, nsmul_eq_mul]
      _ ≤ ∑ j, influence h j := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun j _ _ => nonneg j
      _ ≤ 2 * d ^ 2 := sum_influence_le degree range
  have root : ((L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = L := by rw [← Real.rpow_natCast, ← Real.rpow_mul L.cast_nonneg]; norm_num
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  calc √((unif _).variance h) ^ 3
    _ ≤ 1350 * (max d 1 : ℕ) ^ 4 * (2 * d ^ 2 / L) :=
      aaronson_ambainis (degree.mono (le_max_left d 1)) range (le_max_right d 1) (by positivity) small
    _ = 2700 * (d ^ 6 / L) := by
      obtain rfl | one := d.eq_zero_or_pos
      · simp
      · rw [max_eq_left one]; ring
    _ ≤ 2744 * (d ^ 6 / L) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = (14 * d ^ 2 / (L : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by rw [div_pow, root]; ring

end TwoWeak.Concentration
