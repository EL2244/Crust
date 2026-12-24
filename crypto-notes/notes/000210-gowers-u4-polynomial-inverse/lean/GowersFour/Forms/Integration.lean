import GowersFour.Definitions
import GowersFour.Background.PrimeField
/-!
# Integrating a symmetric form (Sections 9.3 and 9.4)

If `T` is the sum of a form `S` over all orders of its arguments, then `T` is the top derivative of `S(x, …, x)`. In
coordinates, `S` keeps one copy of each coefficient of `T`, divided by the number of its symmetries. Where that number
is zero in the field, the coefficient has to vanish. In characteristic two we get round this with non-classical
polynomials.
-/

noncomputable section

open Module

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]

section
variable [Module (ZMod p) G] {T T' : TrilinearForm p G}

/-- The form is unchanged when its first two or its last two arguments are exchanged. -/
structure IsSymmetric (T : TrilinearForm p G) : Prop where
  first : ∀ a b c, T a b c = T b a c
  last : ∀ a b c, T a b c = T a c b

theorem IsSymmetric.comp (symm : IsSymmetric T) {π : G → G} (eq : ∀ a b c, T' a b c = T (π a) (π b) (π c)) :
    IsSymmetric T' :=
  ⟨fun a b c => by rw [eq, eq, symm.first], fun a b c => by rw [eq, eq, symm.last]⟩

/-- In characteristic two, `T a a b` is bilinear. -/
def IsSymmetric.diagonal (symm : IsSymmetric T) (two : (2 : ZMod p) = 0) : BilinearForm p G :=
  linearOfAdd (fun a => T a a) fun a b => LinearMap.ext fun c => by
    simp only [map_add, LinearMap.add_apply]
    linear_combination symm.first b a c + T a b c * two

variable [Finite G]

theorem eq_zero_of_basis (f : G → ZMod p) (add : ∀ x y, f (x + y) = f x + f y)
    (zero : ∀ i, f (finBasis (ZMod p) G i) = 0) (x : G) : f x = 0 :=
  LinearMap.congr_fun ((finBasis (ZMod p) G).ext (f₁ := linearOfAdd f add) (f₂ := 0) zero) x

theorem mul_div_cancel_or_zero {k t : ZMod p} (h : k = 0 → t = 0) : k * (t / k) = t := by
  by_cases zero : k = 0
  exacts [by simp [h zero], mul_div_cancel₀ t zero]

/-- A symmetric bilinear form is `S + Sᵀ`, provided that its diagonal vanishes when `p = 2`. -/
theorem exists_half (B : BilinearForm p G) (symm : ∀ a b, B a b = B b a) (two : (2 : ZMod p) = 0 → ∀ a, B a a = 0) :
    ∃ S : BilinearForm p G, ∀ a b, S a b + S b a = B a b := by
  let e := finBasis (ZMod p) G
  let S : BilinearForm p G := e.constr (ZMod p) fun i => e.constr (ZMod p) fun j =>
    if i = j then B (e i) (e j) / 2 else if i < j then B (e i) (e j) else 0
  have : S + S.flip = B := e.ext fun i => e.ext fun j => by
    simp only [S, LinearMap.add_apply, LinearMap.flip_apply, Basis.constr_basis]
    obtain lt | rfl | lt := lt_trichotomy i j
    · simp [lt, lt.ne, lt.ne', lt.not_gt]
    · rw [ite_eq_left rfl, ← two_mul, mul_div_cancel_or_zero (two · _)]
    · simp [lt, lt.ne, lt.ne', lt.not_gt, symm (e j)]
  exact ⟨S, fun a b => congrArg (fun B : BilinearForm p G => B a b) this⟩

/-- Such a form is the second derivative of a quadratic. -/
theorem integrate_bilinear (B : BilinearForm p G) (symm : ∀ a b, B a b = B b a) (two : (2 : ZMod p) = 0 → ∀ a, B a a = 0) :
    ∃ Q : G → ZMod p, ∀ a b x, ∂ b (∂ a Q) x = B a b := by
  obtain ⟨S, h⟩ := exists_half B symm two
  refine ⟨fun x => S x x, fun a b x => ?_⟩
  simp only [fwdDiff, map_add, LinearMap.add_apply]
  linear_combination h a b

/-- A symmetric trilinear form is the third derivative of a classical cubic, given one more identity when `p ≤ 3`. -/
theorem integrate_trilinear (symm : IsSymmetric T) (two : (2 : ZMod p) = 0 → ∀ a b, T a a b = 0)
    (three : (3 : ZMod p) = 0 → ∀ a, T a a a = 0) : ∃ P : G → ZMod p, ∀ a b c x, ∂ c (∂ b (∂ a P)) x = T a b c := by
  let e := finBasis (ZMod p) G
  let t (i j k) := T (e i) (e j) (e k)
  let s (i j k) :=
    if i = j then (if j = k then t i j k / (2 * 3) else t i j k / 2) else if i < j ∧ j < k then t i j k else 0
  have coefficients (i j k) : s i j k + s i k j + s j i k + s j k i + s k i j + s k j i = t i j k := by
    wlog sorted : i ≤ j ∧ j ≤ k generalizing i j k
    · have first (i j k) : t i j k = t j i k := symm.first _ _ _
      have last (i j k) : t i j k = t i k j := symm.last _ _ _
      obtain h | h | h | h | h : i ≤ k ∧ k ≤ j ∨ j ≤ i ∧ i ≤ k ∨ j ≤ k ∧ k ≤ i ∨ k ≤ i ∧ i ≤ j ∨ k ≤ j ∧ j ≤ i := by omega
      · linear_combination this _ _ _ h + last i k j
      · linear_combination this _ _ _ h + first j i k
      · linear_combination this _ _ _ h + last j k i + first j i k
      · linear_combination this _ _ _ h + first k i j + last i k j
      · linear_combination this _ _ _ h + last k j i + first k i j + last i k j
    obtain rfl | ij := sorted.1.eq_or_lt <;> obtain rfl | jk := sorted.2.eq_or_lt
    · simp only [s, ite_true]
      linear_combination mul_div_cancel_or_zero (k := 2 * 3) (t := t i i i) fun h =>
        (mul_eq_zero.1 h).elim (two · _ _) (three · _)
    · simp only [s, jk.ne, jk.ne', jk.not_gt, ite_true, ite_false, and_false, false_and]
      linear_combination mul_div_cancel_or_zero (t := t i i k) (two · _ _)
    · simp only [s, ij.ne, ij.ne', ij.not_gt, lt_irrefl, ite_true, ite_false, and_false, false_and]
      rw [show t i j j = t j j i from (symm.first _ _ _).trans (symm.last _ _ _)]
      linear_combination mul_div_cancel_or_zero (t := t j j i) (two · _ _)
    · have ik := ij.trans jk
      simp [s, ij, jk, ij.ne, ij.ne', ij.not_gt, jk.ne, jk.ne', jk.not_gt, ik.ne, ik.ne', ik.not_gt]
  obtain ⟨S, hS⟩ : ∃ S : TrilinearForm p G, ∀ i j k, S (e i) (e j) (e k) = s i j k :=
    ⟨e.constr (ZMod p) fun i => e.constr (ZMod p) fun j => e.constr (ZMod p) (s i j),
      by simp only [Basis.constr_basis, implies_true]⟩
  let error (a b c : G) := S a b c + S a c b + S b a c + S b c a + S c a b + S c b a - T a b c
  have sums (a b c : G) : error a b c = 0 := by
    refine eq_zero_of_basis (error · b c) ?_ (fun i => eq_zero_of_basis (error (e i) · c) ?_ (fun j =>
      eq_zero_of_basis (error (e i) (e j)) ?_ (fun k => show error (e i) (e j) (e k) = 0 by
        simp only [error, hS, coefficients, t, sub_self]) c) b) a
    all_goals intro x y; simp only [error, map_add, LinearMap.add_apply]; ring
  refine ⟨fun x => S x x x, fun a b c x => ?_⟩
  rw [← sub_eq_zero.1 (sums a b c)]
  simp only [fwdDiff, LinearMap.map_add, LinearMap.add_apply]
  ring

end

/-! ## Characteristic two

Non-classical cubics take their values in `(1/8)ℤ/ℤ`, which is `ZMod 8` here. -/

variable [Module (ZMod 2) G]

/-- The embedding `t ↦ |t| / 2`. -/
def embed : ZMod 2 →+ ZMod 8 := .mk' (fun t => 4 * t.val) (by decide)

/-- The forms that are third derivatives of non-classical cubics. -/
def integrable : AddSubmonoid (TrilinearForm 2 G) where
  carrier := {T | ∃ P : G → ZMod 8, ∀ a b c x, ∂ c (∂ b (∂ a P)) x = embed (T a b c)}
  zero_mem' := ⟨fun _ => 0, by simp [fwdDiff]⟩
  add_mem' := fun ⟨P, hP⟩ ⟨Q, hQ⟩ => ⟨fun x => P x + Q x, fun a b c x => by
    simp only [LinearMap.add_apply, map_add, ← hP a b c x, ← hQ a b c x, fwdDiff]
    ring⟩

/-- The form `ℓ(a) ℓ(b) ℓ(c)`. -/
def cube (ℓ : LinearForm 2 G) : TrilinearForm 2 G := ℓ.smulRight (ℓ.smulRight ℓ)

theorem cube_apply (ℓ : LinearForm 2 G) (a b c : G) : cube ℓ a b c = ℓ a * (ℓ b * ℓ c) := rfl

theorem third_derivative_val : ∀ a b c x : ZMod 2, ∂ c (∂ b (∂ a fun t => (t.val : ZMod 8))) x = embed (a * (b * c)) := by
  decide

/-- Formula (9.3): the cube of a linear form is the third derivative of `|ℓ| / 8`. -/
theorem cube_integrable (ℓ : LinearForm 2 G) : cube ℓ ∈ integrable :=
  ⟨fun x => (ℓ x).val, fun a b c x => by simp only [cube_apply, ← third_derivative_val _ _ _ (ℓ x), fwdDiff, map_add]⟩

set_option maxSynthPendingDepth 3 in
/-- **Lemma 9.5.** A symmetric form with `T a a b = T a b b` is the third derivative of a non-classical cubic. We
subtract cubes until `T a a b` vanishes, and then a classical cubic will do. -/
theorem integrate_nonclassical [Finite G] {T : TrilinearForm 2 G} (symm : IsSymmetric T)
    (balanced : ∀ a b, T a a b = T a b b) : ∃ P : G → ZMod 8, ∀ a b c x, ∂ c (∂ b (∂ a P)) x = embed (T a b c) := by
  have two : (2 : ZMod 2) = 0 := rfl
  have idempotent : ∀ t : ZMod 2, t * t = t := by decide
  have swap (a b) : T a a b = T b b a := by rw [balanced, symm.first, symm.last]
  -- The symmetric form `T a a b` is `ℓ(a) ℓ(b) + S a b + S b a`.
  let B := symm.diagonal two
  let ℓ : LinearForm 2 G := linearOfAdd (fun a => B a a) fun a b => by
    simp only [map_add, LinearMap.add_apply, show B b a = B a b from swap b a]
    linear_combination B a b * two
  obtain ⟨S, half⟩ := exists_half (B - ℓ.smulRight ℓ) (fun a b => congrArg₂ (· - ·) (swap a b) (mul_comm _ _))
    fun _ a => sub_eq_zero.2 (idempotent _).symm
  let e := finBasis (ZMod 2) G
  have expand (a b) : S a b = ∑ i, e.coord i a * S (e i) b := by
    conv_lhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply]
  let C := cube ℓ + ∑ i, (cube (e.coord i + S (e i)) + cube (e.coord i) + cube (S (e i)))
  have cubes : C ∈ integrable := add_mem (cube_integrable _) <| sum_mem fun i _ =>
    add_mem (add_mem (cube_integrable _) (cube_integrable _)) (cube_integrable _)
  have value (a b c) : (T - C) a b c = T a b c - (cube ℓ a b c +
      ∑ i, (cube (e.coord i + S (e i)) a b c + cube (e.coord i) a b c + cube (S (e i)) a b c)) := by
    simp only [C, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply]
  have first (ℓ a b c) : cube (G := G) ℓ a b c = cube ℓ b a c := mul_left_comm _ _ _
  have last (ℓ a b c) : cube (G := G) ℓ a b c = cube ℓ a c b := congrArg (ℓ a * ·) (mul_comm _ _)
  obtain ⟨P, hP⟩ := integrate_trilinear (T := T - C)
    ⟨fun a b c => by simp only [value, symm.first a b, first _ a b],
      fun a b c => by simp only [value, symm.last a b c, last _ a b c]⟩
    (fun _ a b => by
      have cross : ∀ u v u' v' : ZMod 2,
          (u + v) * ((u + v) * (u' + v')) + u * (u * u') + v * (v * v') = u * v' + u' * v := by decide
      simp only [value, cube_apply, LinearMap.add_apply, cross]
      rw [Finset.sum_add_distrib, ← expand, ← expand, half, ← mul_assoc, idempotent]
      exact sub_eq_zero.2 (add_sub_cancel (ℓ a * ℓ b) (T a a b)).symm)
    fun h => absurd h (by decide)
  have rest : T - C ∈ integrable :=
    ⟨fun x => embed (P x), fun a b c x => by simp only [← hP a b c x, fwdDiff, map_sub]⟩
  exact show T ∈ integrable from sub_add_cancel T C ▸ add_mem rest cubes

end GowersFour
