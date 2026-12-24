import Shared.Algebra.MvPolynomial.Functions

/-!
# Multilinear polynomials

Every function on the cube `{0, 1} ^ σ` with values in a commutative ring is given by exactly one multilinear polynomial,
its multilinear extension, and no polynomial that gives the function has a lower degree.
-/

noncomputable section

open Finset

variable {σ ι R : Type*} [CommRing R] {d : ℕ}

@[simp] theorem cubePoint_mul_self (x : σ → Bool) (i : σ) : cubePoint x i * cubePoint x i = (cubePoint x i : R) := by
  cases h : x i <;> simp [cubePoint, h]

theorem prod_cubePoint (S : Finset σ) (x : σ → Bool) :
    ∏ i ∈ S, (cubePoint x i : R) = if ∀ i ∈ S, x i then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one fun i hi => ite_eq_left (h i hi)
  · obtain ⟨i, hi, h⟩ := not_forall₂.1 h
    exact prod_eq_zero hi (ite_eq_right h)

theorem cubePoint_injective [Nontrivial R] : Function.Injective (cubePoint : (σ → Bool) → σ → R) :=
  fun x y h => funext fun i => by
    have := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp [cubePoint, hx, hy] at this ⊢

namespace MvPolynomial

variable {p q : MvPolynomial σ R}

/-- The exponents of the product of the variables in `S`. -/
def setExponents (S : Finset σ) : σ →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem setExponents_apply [DecidableEq σ] (S : Finset σ) (i : σ) : setExponents S i = if i ∈ S then 1 else 0 := by
  simp [setExponents, Finsupp.single_apply]

@[simp] theorem support_setExponents (S : Finset σ) : (setExponents S).support = S := by
  classical ext i; simp [setExponents_apply]

theorem setExponents_injective : Function.Injective (setExponents : Finset σ → _) :=
  Function.LeftInverse.injective support_setExponents

@[simp] theorem sum_setExponents (S : Finset σ) : ((setExponents S).sum fun _ e => e) = #S := by
  classical simp [Finsupp.sum, setExponents_apply]

theorem setExponents_support {s : σ →₀ ℕ} (h : ∀ i, s i ≤ 1) : setExponents s.support = s := by
  classical
  ext i
  have := h i
  simp only [setExponents_apply, Finsupp.mem_support_iff]
  split_ifs <;> omega

theorem prod_X_eq_monomial (S : Finset σ) : ∏ i ∈ S, X i = monomial (setExponents S) (1 : R) :=
  (monomial_sum_one ..).symm

theorem totalDegree_prod_X_le (S : Finset σ) : totalDegree (∏ i ∈ S, X i : MvPolynomial σ R) ≤ #S := by
  rw [prod_X_eq_monomial]; exact (totalDegree_monomial_le ..).trans_eq (sum_setExponents S)

theorem coeff_sum_C_mul_prod_X [DecidableEq σ] (I : Finset (Finset σ)) (c : Finset σ → R) (T : Finset σ) :
    (∑ S ∈ I, C (c S) * ∏ i ∈ S, X i).coeff (setExponents T) = if T ∈ I then c T else 0 := by
  simp [coeff_sum, prod_X_eq_monomial, setExponents_injective.eq_iff]

theorem isMultilinear_iff : p.IsMultilinear ↔ ∀ s ∈ p.support, ∀ i, s i ≤ 1 :=
  ⟨fun h s hs i => degreeOf_le_iff.1 (h i) s hs, fun h i => degreeOf_le_iff.2 fun s hs => h s hs i⟩

theorem isMultilinear_C (a : R) : IsMultilinear (C a : MvPolynomial σ R) := fun i => by simp

/-- A product of affine functions of different variables is multilinear. -/
theorem isMultilinear_prod_affine (S : Finset σ) (a b : σ → R) : IsMultilinear (∏ i ∈ S, (C (a i) * X i + C (b i))) := by
  classical
  refine fun j => (degreeOf_prod_le ..).trans <| (sum_le_sum (g := fun i => if j = i then 1 else 0) fun i _ => ?_).trans ?_
  · exact (degreeOf_add_le ..).trans (max_le ((degreeOf_C_mul_le ..).trans (degreeOf_X_le j i)) (by simp))
  · rw [sum_ite_eq]; split_ifs <;> omega

theorem isMultilinear_prod_X (S : Finset σ) : IsMultilinear (∏ i ∈ S, X i : MvPolynomial σ R) := by
  simpa using isMultilinear_prod_affine (R := R) S 1 0

namespace IsMultilinear

theorem add (hp : p.IsMultilinear) (hq : q.IsMultilinear) : IsMultilinear (p + q) :=
  fun i => (degreeOf_add_le ..).trans (max_le (hp i) (hq i))

theorem sub (hp : p.IsMultilinear) (hq : q.IsMultilinear) : IsMultilinear (p - q) :=
  fun i => (degreeOf_sub_le ..).trans (max_le (hp i) (hq i))

theorem C_mul (hp : p.IsMultilinear) (a : R) : IsMultilinear (C a * p) := fun i => (degreeOf_C_mul_le ..).trans (hp i)

theorem sum {I : Finset ι} {p : ι → MvPolynomial σ R} (h : ∀ j ∈ I, (p j).IsMultilinear) :
    IsMultilinear (∑ j ∈ I, p j) := fun i => degreeOf_finsetSum_le fun j hj => h j hj i

theorem totalDegree_le [Fintype σ] (hp : p.IsMultilinear) : p.totalDegree ≤ Fintype.card σ :=
  (totalDegree_le_sum_degreeOf p).trans ((sum_le_sum fun i _ => hp i).trans (by simp))

/-- A multilinear polynomial has one term for each set of variables. -/
theorem eq_sum [Fintype σ] (hp : p.IsMultilinear) : p = ∑ S : Finset σ, C (p.coeff (setExponents S)) * ∏ i ∈ S, X i := by
  classical
  refine (eq_sum_of_support_subset (I := univ.map ⟨_, setExponents_injective⟩) fun s hs => ?_).trans ?_
  · exact mem_map.2 ⟨_, mem_univ _, setExponents_support (isMultilinear_iff.1 hp s hs)⟩
  · simp [prod_X_eq_monomial, C_mul_monomial]

/-- A nonzero multilinear polynomial is nonzero at the point of the cube that a shortest monomial marks. -/
theorem eq_zero (hp : p.IsMultilinear) (h : ∀ x, eval (cubePoint x) p = 0) : p = 0 := by
  classical
  by_contra h0
  obtain ⟨s, hs, hmin⟩ := exists_min_image p.support (#·.support) (support_nonempty.2 h0)
  refine mem_support_iff.1 hs (Eq.trans ?_ (h (· ∈ s.support)))
  rw [eval_eq, sum_eq_single_of_mem s hs, prod_eq_one fun i hi => by simp only [cubePoint, hi]; simp, mul_one]
  intro t ht hts
  obtain ⟨i, hi, his⟩ := not_subset.1 fun hsub : t.support ⊆ s.support => hts <| by
    rw [← setExponents_support (isMultilinear_iff.1 hp t ht), eq_of_subset_of_card_le hsub (hmin t ht),
      setExponents_support (isMultilinear_iff.1 hp s hs)]
  rw [prod_eq_zero hi (by simp only [cubePoint, his]; simp [Finsupp.mem_support_iff.1 hi]), mul_zero]

/-- A multilinear polynomial is determined by its values on the cube. -/
theorem ext (hp : p.IsMultilinear) (hq : q.IsMultilinear) (h : ∀ x, eval (cubePoint x) p = eval (cubePoint x) q) :
    p = q := sub_eq_zero.1 ((hp.sub hq).eq_zero (by simp [h]))

end IsMultilinear

/-- The polynomial `p` with every positive exponent replaced by `1`. -/
def multilinearize (p : MvPolynomial σ R) : MvPolynomial σ R := ∑ s ∈ p.support, C (p.coeff s) * ∏ i ∈ s.support, X i

theorem isMultilinear_multilinearize (p : MvPolynomial σ R) : p.multilinearize.IsMultilinear :=
  .sum fun _ _ => (isMultilinear_prod_X _).C_mul _

theorem card_support_le_totalDegree {s : σ →₀ ℕ} (hs : s ∈ p.support) : #s.support ≤ p.totalDegree :=
  (card_eq_sum_ones _).trans_le <|
    (sum_le_sum fun _ hi => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi)).trans (le_totalDegree hs)

theorem totalDegree_multilinearize_le (p : MvPolynomial σ R) : p.multilinearize.totalDegree ≤ p.totalDegree :=
  totalDegree_finsetSum_le fun _ hs =>
    (totalDegree_C_mul_le ..).trans ((totalDegree_prod_X_le _).trans (card_support_le_totalDegree hs))

theorem eval_multilinearize {x : σ → R} (h : ∀ i, x i * x i = x i) (p : MvPolynomial σ R) :
    eval x p.multilinearize = eval x p := by
  have pow (i n) : x i ^ (n + 1) = x i := by induction n <;> simp [pow_succ _ (_ + 1), *]
  simp only [multilinearize, map_sum, map_mul, map_prod, eval_C, eval_X, eval_eq x p]
  refine sum_congr rfl fun s _ => congrArg _ (prod_congr rfl fun i hi => ?_)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hi)
  rw [hn, pow]

section Extension
variable [Fintype σ] [DecidableEq σ]

/-- The multilinear polynomial that agrees with `f` on the cube. -/
def multilinearExtension (f : (σ → Bool) → R) : MvPolynomial σ R :=
  ∑ b, C (f b) * ∏ i, if b i then X i else 1 - X i

theorem eval_multilinearExtension (f : (σ → Bool) → R) (x : σ → R) :
    eval x (multilinearExtension f) = ∑ b, f b * ∏ i, if b i then x i else 1 - x i := by
  simp [multilinearExtension, apply_ite (eval x)]

@[simp] theorem eval_cubePoint_multilinearExtension (f : (σ → Bool) → R) (x : σ → Bool) :
    eval (cubePoint x) (multilinearExtension f) = f x := by
  rw [eval_multilinearExtension, sum_eq_single_of_mem x (mem_univ x),
    prod_eq_one fun i _ => by cases h : x i <;> simp [cubePoint, h], mul_one]
  intro b _ hb
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
  rw [prod_eq_zero (mem_univ i) (by cases h : x i <;> simp_all [cubePoint]), mul_zero]

theorem isMultilinear_multilinearExtension (f : (σ → Bool) → R) : (multilinearExtension f).IsMultilinear :=
  .sum fun b _ => .C_mul (by
    convert isMultilinear_prod_affine (R := R) univ (fun i => if b i then 1 else -1) fun i => if b i then 0 else 1
      using 1
    exact prod_congr rfl fun i _ => by cases b i <;> simp [sub_eq_neg_add]) _

theorem IsMultilinear.eq_multilinearExtension {f : (σ → Bool) → R} (hp : p.IsMultilinear)
    (h : ∀ x, eval (cubePoint x) p = f x) : p = multilinearExtension f :=
  hp.ext (isMultilinear_multilinearExtension f) (by simpa using h)

/-- The degree of a function on the cube is the degree of its multilinear extension. -/
theorem _root_.hasCubeDegreeLE_iff_totalDegree_le {f : (σ → Bool) → R} :
    HasCubeDegreeLE f d ↔ (multilinearExtension f).totalDegree ≤ d := by
  refine ⟨fun ⟨p, hp, ep⟩ => ?_, fun h => ⟨_, h, by simp⟩⟩
  rw [← (isMultilinear_multilinearize p).eq_multilinearExtension fun x =>
    (eval_multilinearize (cubePoint_mul_self x) p).trans (ep x).symm]
  exact (totalDegree_multilinearize_le p).trans hp

end Extension

theorem _root_.hasCubeDegreeLE_card [Fintype σ] (f : (σ → Bool) → R) : HasCubeDegreeLE f (Fintype.card σ) := by
  classical exact hasCubeDegreeLE_iff_totalDegree_le.2 (isMultilinear_multilinearExtension f).totalDegree_le

/-- A function of `k` of the bits has degree at most `k`. -/
theorem _root_.hasCubeDegreeLE_of_dependsOn {f : (σ → Bool) → R} (S : Finset σ)
    (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : HasCubeDegreeLE f #S := by
  classical
  have := (hasCubeDegreeLE_card fun y : S → Bool => f fun i => if hi : i ∈ S then y ⟨i, hi⟩ else false).comp_affine
    (w := cubePoint) (g := fun (x : σ → Bool) (i : S) => x i) fun i => hasCubeDegreeLE_bit i.1
  exact (this.mono (by simp)).congr fun x => h _ _ fun i hi => dite_eq_left hi

end MvPolynomial
