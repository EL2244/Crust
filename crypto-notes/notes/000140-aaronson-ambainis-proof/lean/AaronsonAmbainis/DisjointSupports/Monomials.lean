import AaronsonAmbainis.Basics.Subcubes

/-!
# Maximal monomials

Step 1 of the proof of Theorem 9.1. The paper detects monomials by the Laplacians `Δ_S`, which take differences from an
average. Here they are detected by differences between points, so the distribution plays no part.
-/

noncomputable section
namespace AaronsonAmbainis
open Finset Function

variable {Ω : ProductSpace} {V : Type} [AddCommGroup V] {b : Ω → V} {C : Subcube Ω} {S : Finset Ω.Coord}

/-- The point `x` lies in the subcube `C`. -/
def Subcube.Contains (C : Subcube Ω) (x : Ω) : Prop := ∀ i ∉ C.free, x i = C.base i

theorem Subcube.Contains.piecewise {x y : Ω} (hy : C.Contains y) (hx : C.Contains x) (T : Finset Ω.Coord) :
    C.Contains (T.piecewise y x) := fun i hi => by
  by_cases h : i ∈ T <;> simp [h, hx i hi, hy i hi]

/-! ## Mixed differences -/

/-- The alternating sum of `b` over all the ways to change some coordinates in `S` from `x` to `y`. -/
def mixedDifference (b : Ω → V) (S : Finset Ω.Coord) (x y : Ω) : V :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card • b (T.piecewise y x)

theorem mixedDifference_insert {i : Ω.Coord} (hi : i ∉ S) (x y : Ω) :
    mixedDifference b (insert i S) x y = mixedDifference b S x y - mixedDifference b S (update x i (y i)) y := by
  simp only [mixedDifference]
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hiT : i ∉ T := fun h => hi (mem_powerset.1 hT h)
  have point : (insert i T).piecewise y x = T.piecewise y (update x i (y i)) := by
    funext j
    obtain rfl | h := eq_or_ne j i <;> simp [piecewise, *]
  rw [card_insert_of_notMem hiT, point, pow_succ, mul_neg_one, neg_smul]

/-- A mixed difference vanishes if one of its changes has no effect. -/
theorem mixedDifference_eq_zero {R : Finset Ω.Coord} (depends : DependsOn b R) (hS : ¬S ⊆ R) (x y : Ω) :
    mixedDifference b S x y = 0 := by
  obtain ⟨i, hiS, hiR⟩ := not_subset.1 hS
  rw [← insert_erase hiS, mixedDifference_insert (notMem_erase i S), sub_eq_zero]
  refine sum_congr rfl fun T _ => congrArg _ (depends fun j (hj : j ∈ R) => ?_)
  simp [piecewise, ne_of_mem_of_not_mem hj hiR]

/-! ## Monomials -/

/-- The product of the coordinates in `S` divides a monomial of the restriction of `b` to `C`. -/
def InMonomial (b : Ω → V) (C : Subcube Ω) (S : Finset Ω.Coord) : Prop :=
  ∃ x y, C.Contains x ∧ C.Contains y ∧ mixedDifference b S x y ≠ 0

/-- A function that does not vanish identically has a monomial. -/
theorem inMonomial_empty {x : Ω} (hx : C.Contains x) (nonzero : b x ≠ 0) : InMonomial b C ∅ :=
  ⟨x, x, hx, hx, by simpa [mixedDifference] using nonzero⟩

namespace InMonomial

theorem card_le {B : ℕ} (h : InMonomial b C S) (degree : DegreeAtMost B b) : S.card ≤ B := by
  obtain ⟨x, y, -, -, nonzero⟩ := h
  by_contra large
  refine nonzero ?_
  clear nonzero
  induction degree with
  | reads R hR depends => exact mixedDifference_eq_zero depends (fun h => large ((card_le_card h).trans hR)) x y
  | add _ _ ih ih' =>
    simp only [mixedDifference, smul_add, sum_add_distrib] at ih ih' ⊢
    rw [ih, ih', add_zero]

/-- Property (ii): restriction creates no monomials. -/
theorem mono {C' : Subcube Ω} (h : InMonomial b C' S) (subset : ∀ x, C'.Contains x → C.Contains x) :
    InMonomial b C S :=
  let ⟨x, y, hx, hy, nonzero⟩ := h
  ⟨x, y, subset x hx, subset y hy, nonzero⟩

theorem exists_maximal (h : InMonomial b C S) :
    ∃ F, S ⊆ F ∧ InMonomial b C F ∧ ∀ i ∉ F, ¬InMonomial b C (insert i F) := by
  obtain ⟨F, subset, maximal⟩ := Finite.exists_le_maximal h
  exact ⟨F, subset, maximal.prop, fun i hi => maximal.not_prop_of_gt (ssubset_insert hi)⟩

/-- Property (i): from any point, some setting of the coordinates of a maximal monomial makes `b` nonzero. -/
theorem exists_nonzero {F : Finset Ω.Coord} (h : InMonomial b C F) (maximal : ∀ i ∉ F, ¬InMonomial b C (insert i F))
    {x : Ω} (hx : C.Contains x) : ∃ z, C.Contains z ∧ b z ≠ 0 ∧ ∀ i ∉ F, z i = x i := by
  -- The second point of the mixed difference matters only on `F`, so let it agree with `x` elsewhere.
  obtain ⟨u, y, hu, hy, outside, nonzero⟩ :
      ∃ u y, C.Contains u ∧ C.Contains y ∧ (∀ i ∉ F, y i = x i) ∧ mixedDifference b F u y ≠ 0 := by
    obtain ⟨u, y, hu, hy, nonzero⟩ := h
    refine ⟨u, F.piecewise y x, hu, hy.piecewise hx F, fun i hi => by simp [hi], ne_of_eq_of_ne ?_ nonzero⟩
    refine sum_congr rfl fun T hT => congrArg _ (congrArg b (funext fun i => ?_))
    by_cases hi : i ∈ T
    · simp [hi, mem_powerset.1 hT hi]
    · simp [hi]
  -- By maximality, the first point can be moved outside `F` as well, one coordinate at a time.
  have moved (T : Finset Ω.Coord) (hT : ∀ i ∈ T, i ∉ F) : mixedDifference b F (T.piecewise y u) y ≠ 0 := by
    induction T using Finset.induction_on with
    | empty => simpa using nonzero
    | insert i T _ ih =>
      have hi := hT i (mem_insert_self i T)
      refine fun zero => maximal i hi ⟨_, y, hy.piecewise hu T, hy, ?_⟩
      rw [mixedDifference_insert hi, ← piecewise_insert, zero, sub_zero]
      exact ih fun j hj => hT j (mem_insert_of_mem hj)
  obtain ⟨T, hT, term⟩ := exists_ne_zero_of_sum_ne_zero (moved Fᶜ fun _ => mem_compl.1)
  refine ⟨_, hy.piecewise (hy.piecewise hu Fᶜ) T, fun zero => term (by rw [zero, smul_zero]), fun i hi => ?_⟩
  simp [piecewise, hi, outside i hi]

end InMonomial
end AaronsonAmbainis
