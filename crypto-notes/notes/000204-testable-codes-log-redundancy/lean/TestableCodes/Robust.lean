import TestableCodes.Robust.Quadruple

/-!
# Robust testability of the two-sided code (Proposition 6.3 and Appendix A)

A function that nearly satisfies each of the six families of constraints is close to one that satisfies them all. The
method is that of Dinur, Evra, Livne, Lubotzky and Mozes, and of Panteleev and Kalachev.

Take one family on each side. On a double coset they are the constraints on the columns and on the rows of a tensor
product of two codes of low degree, and there the claim is **Lemma A.1** (`Robust/Agreement.lean`).

Next take two families on each side. Lemma A.1 gives four functions near `f`, which we choose to disagree as little as
possible (`Robust/Quadruple.lean`). Their four differences add up to zero, so every column or row with a disagreement is
nearly covered by other such columns and rows. But by minimality and expansion these hardly overlap. So there is no
disagreement at all. Finally, by the distance of the codes, the common function does not depend on the families chosen.

The paper's `m` is `Q.disagreement`. The constants are `α = 1 / 100` and `σ = 2 ^ -21`.
-/

namespace TestableCodes

variable {F : Type} [Field F] [Fintype F] [Alphabet F] {r ν : ℕ} [NeZero ν] {δ ρ : ℝ}

namespace Robust
variable {Λ : LocalCodes F r δ} {I J : Bool ↪ ZMod 3} {f f' : G F ν → F}

theorem pair_ne (I : Bool ↪ ZMod 3) (a : Bool) : I a ≠ I (!a) := I.injective.ne (by cases a <;> decide)

/-- The arithmetic of Step 1, which is the reason for taking `e ≥ 86`. -/
theorem le_of_mixing_bound {s m : ℝ} (nonneg : 0 ≤ m) (small : m ≤ α / 1024)
    (bound : α / 512 * s ≤ s * m + 2 * σ * √(s * m)) : s ≤ α * m := by
  by_contra! large
  have pos : 0 < s := by linarith
  have root : √(s * m) ≤ 10 * s := Real.sqrt_le_iff.2 ⟨by linarith, by linarith [mul_lt_mul_of_pos_left large pos]⟩
  linarith [mul_le_mul_of_nonneg_left small pos.le]

/-- **Step 1.** The columns and the rows with a disagreement hardly overlap. -/
theorem Quadruple.small_overlap (Q : Quadruple ν Λ I J) {a b : Bool}
    (minimal : IsMinimal Λ (I a) (J b) (Q.x a) (Q.y b)) (small : Q.disagreement ≤ α / 1024) :
    density (Q.X a ∩ Q.Y b) ≤ 2 * α * Q.disagreement := by
  -- Let S be the union of the double cosets in which Xₐ is dense. The overlap outside S is small, by independence.
  let S := {g | α ≤ (doubleCosets (I a) (J b)).densityAt (Q.X a) g}
  have union : (doubleCosets (I a) (J b)).IsUnion S := fun g p => by simp [S]
  have elsewhere : density (Q.X a ∩ Q.Y b) ≤ density S + α * density (Q.Y b) :=
    density_inter_le (Q.isUnion_X a) (Q.isUnion_Y b) (by norm_num)
  suffices density S ≤ α * Q.disagreement by linarith [Q.density_Y_le b]
  apply le_of_mixing_bound Q.disagreement_nonneg small
  calc α / 512 * density S
    -- In S the functions xₐ and y_b differ often, by minimality.
    _ ≤ density (S ∩ {g | Q.x a g ≠ Q.y b g}) :=
      union.mul_density_le fun g dense => minimal.differ_often (Q.x_mem a) (Q.y_mem b) dense
    -- Where they do, one of the other two differences is not zero.
    _ ≤ density (S ∩ Q.X !a) + density (S ∩ Q.Y !b) :=
      density_le_add fun g => by have := Q.x_add_x a b g; grind [x_eq_zero, y_eq_zero]
    -- But S is a union of columns and a union of rows, and these mix with the columns and rows of the other kinds.
    _ ≤ density S * Q.disagreement + 2 * σ * √(density S * Q.disagreement) := by
      have withX := (columns_mix (pair_ne I a)).overlap_le union.toColumns (Q.isUnion_X !a) (Q.density_X_le !a)
      have withY := (rows_mix (pair_ne J b)).overlap_le union.toRows (Q.isUnion_Y !b) (Q.density_Y_le !b)
      linarith [mul_le_mul_of_nonneg_left (Q.density_add_le (!a) (!b)) (density_nonneg S)]

/-- **Step 2.** There is no disagreement. Wherever one of the four differences is not zero, neither is another. So each
set `Xₐ` or `Y_b` consists mostly of its overlaps with the other three, which are small. -/
theorem Quadruple.disagreement_eq_zero (Q : Quadruple ν Λ I J)
    (minimal : ∀ a b, IsMinimal Λ (I a) (J b) (Q.x a) (Q.y b)) (small : Q.disagreement ≤ α / 1024) :
    Q.disagreement = 0 := by
  have slack : (Q.disagreement + σ) * Q.disagreement ≤ α * Q.disagreement :=
    mul_le_mul_of_nonneg_right (by linarith) Q.disagreement_nonneg
  have XY (a b) : density (Q.X a ∩ Q.Y b) ≤ 2 * α * Q.disagreement := Q.small_overlap (minimal a b) small
  have XX (a) : density (Q.X a ∩ Q.X !a) ≤ α * Q.disagreement := slack.trans' <|
    (columns_mix (pair_ne I a)).small_overlap (Q.isUnion_X _) (Q.isUnion_X _) (Q.density_X_le _) (Q.density_X_le _)
  have YY (b) : density (Q.Y b ∩ Q.Y !b) ≤ α * Q.disagreement := slack.trans' <|
    (rows_mix (pair_ne J b)).small_overlap (Q.isUnion_Y _) (Q.isUnion_Y _) (Q.density_Y_le _) (Q.density_Y_le _)
  have fewColumns (a) : 99 / 100 * density (Q.X a) ≤ 5 * α * Q.disagreement := calc
    _ ≤ density {g | Q.x a g ≠ 0} := Q.x_fills a
    _ ≤ density (Q.X a ∩ Q.X !a) + density (Q.X a ∩ Q.Y true) + density (Q.X a ∩ Q.Y false) :=
      density_le_add_three fun g => by have := Q.x_add_x a true g; grind [x_eq_zero, y_eq_zero]
    _ ≤ _ := by linarith [XX a, XY a true, XY a false]
  have fewRows (b) : 99 / 100 * density (Q.Y b) ≤ 5 * α * Q.disagreement := calc
    _ ≤ density {g | Q.y b g ≠ 0} := Q.y_fills b
    _ ≤ density (Q.Y b ∩ Q.Y !b) + density (Q.X true ∩ Q.Y b) + density (Q.X false ∩ Q.Y b) :=
      density_le_add_three fun g => by have := Q.x_add_x true b g; grind [x_eq_zero, y_eq_zero]
    _ ≤ _ := by linarith [YY b, XY true b, XY false b]
  -- The sum of these four inequalities is 99 m / 100 ≤ m / 5.
  linarith [Q.disagreement_eq true true, Q.disagreement_nonneg,
    fewColumns true, fewColumns !true, fewRows true, fewRows !true]

variable (I J) in
/-- So `f` is close to the intersection of any four of the six spaces, two on each side. -/
theorem exists_close_in_four (small : ρ ≤ 1 / 10 ^ 9) (left : ∀ k, IsClose ρ f (Λ.left ν k))
    (right : ∀ k, IsClose ρ f (Λ.right ν k)) :
    ∃ f', (∀ a, f' ∈ Λ.right ν (I a)) ∧ (∀ b, f' ∈ Λ.left ν (J b)) ∧ relDist f f' ≤ 2 * 10 ^ 6 * ρ := by
  obtain ⟨Q, potential, minimal⟩ := Quadruple.exists_minimal I J left right
  have low : Q.disagreement + α / 4 * relDist f (Q.f true true) ≤ 4200 * ρ := (Q.le_potential ..).trans potential
  have nonneg : 0 ≤ relDist f (Q.f true true) := Law.pr_nonneg _ _
  have agree := Q.disagreement_eq_zero minimal (by linarith)
  exact ⟨Q.f true true, fun a => Q.f_eq a true agree ▸ (Q.mem a true).1,
    fun b => Q.f_eq true b agree ▸ (Q.mem true b).2, by linarith⟩

/-- **Step 3.** Two functions that satisfy two families of constraints on one side are equal or far apart, because the
set on which they differ is saturated. -/
theorem eq_of_mem_left (hf : ∀ b, f ∈ Λ.left ν (J b)) (hf' : ∀ b, f' ∈ Λ.left ν (J b)) (near : relDist f f' ≤ 1 / 2) :
    f = f' := by
  by_contra ne
  have saturated := Λ.saturated_support (pair_ne J true) (sub_mem (hf _) (hf' _)) (sub_mem (hf _) (hf' _))
  have far : ((unif _).pr fun g => f g = f' g) ≤ 4 * δ := by
    simpa [sub_eq_zero] using saturated.large (Function.ne_iff.1 (sub_ne_zero.2 ne))
  rw [relDist, Law.pr_not] at near
  linarith [Λ.δ_le]

/-- The same holds on the other side, by inversion. -/
theorem eq_of_mem_right (hf : ∀ a, f ∈ Λ.right ν (I a)) (hf' : ∀ a, f' ∈ Λ.right ν (I a))
    (near : relDist f f' ≤ 1 / 2) : f = f' := by
  have same : relDist (fun g => f g⁻¹) (fun g => f' g⁻¹) = relDist f f' := pr_unif_comp law_inv fun g => f g ≠ f' g
  have mirrored := eq_of_mem_left (fun a => Λ.mem_right.1 (hf a)) (fun a => Λ.mem_right.1 (hf' a)) (same.trans_le near)
  exact inv_surjective.injective_comp_right mirrored

end Robust

open Robust in
/-- **Proposition 6.3.** A function that is close to each of the six spaces `𝒜ₖ, 𝒜ₖ'` is close to `ℬ`. -/
theorem LocalCodes.isClose_twoSided (Λ : LocalCodes F r δ) (small : ρ ≤ 1 / 10 ^ 9) {f : G F ν → F}
    (left : ∀ k, IsClose ρ f (Λ.left ν k)) (right : ∀ k, IsClose ρ f (Λ.right ν k)) :
    IsClose (2 * 10 ^ 6 * ρ) f (Λ.twoSided ν) := by
  -- Steps 1 and 2 give a function for each pair I of kinds of columns and each pair J of kinds of rows.
  choose f' inRight inLeft near using fun I J => exists_close_in_four I J small left right
  -- By Step 3 it depends neither on I nor on J.
  have close (I J I' J') : relDist (f' I J) (f' I' J') ≤ 1 / 2 := by
    linarith [Robust.relDist_le_add f (f' I J) (f' I' J'), near I J, near I' J']
  have same (I J I' J') : f' I J = f' I' J' := calc
    f' I J = f' I' J := eq_of_mem_left (inLeft I J) (inLeft I' J) (close ..)
    _ = f' I' J' := eq_of_mem_right (inRight I' J) (inRight I' J') (close ..)
  -- Every k lies in some pair.
  let pair (k : ZMod 3) : Bool ↪ ZMod 3 := ⟨fun a => bif a then k else k + 1, by revert k; decide⟩
  refine ⟨f' (pair 0) (pair 0), Λ.mem_twoSided.2 fun k => ?_, near _ _⟩
  rw [same _ _ (pair k) (pair k)]
  exact ⟨inLeft _ (pair k) true, inRight (pair k) _ true⟩

end TestableCodes
