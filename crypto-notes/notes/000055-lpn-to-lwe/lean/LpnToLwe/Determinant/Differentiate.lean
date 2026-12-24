import LpnToLwe.Determinant.Basis
import LpnToLwe.Determinant.Interpolation

/-!
# Taking a derivative with gates

The heart of Lemma 12.6. A circuit knows a function `F` at every Frobenius basis `g`, and wants to know its derivative
`D` in column `i`. It gains one direction `g (l + 1)` after another. For that it interpolates `D (g l)` along the curve
that moves `g l` towards `g (l + 1)`. The curve also moves the point at which the derivative is taken, but only by an
even power of the parameter, and that leaves the linear coefficient as it was.

One more function `f` is carried along throughout, since a reader has to know each bit together with each input wire.
-/

noncomputable section
namespace LpnToLwe.Determinant
open Finset Polynomial Pricing

variable {K : Type} [Field K] {r h j i i' l : ℕ}

/-- A field of size `q` is large enough for gates with `h` checks and order `j`. -/
structure LargeField (q r h j : ℕ) : Prop where
  degree : 2 ^ (3 * r) < q
  count : 3 * q ^ (2 * (r + 1)) * (h * 2 ^ (3 * r)) ^ (j + 1) < q ^ (j + 1)

theorem exponent_le {a b : ℕ} (ha : a ≤ 2 * r) (hb : b ≤ 2 * r) : 2 ^ b + r * 2 ^ a ≤ 2 ^ (3 * r) :=
  calc 2 ^ b + r * 2 ^ a ≤ 2 ^ (2 * r) + r * 2 ^ (2 * r) := by gcongr <;> norm_num
    _ = (r + 1) * 2 ^ (2 * r) := by ring
    _ ≤ 2 ^ r * 2 ^ (2 * r) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by ring

/-- `φ` has the form `P(xₐ) + xₗ Q(xₐ)`, where `P` and `Q` have degree at most `r`. -/
def IsCurvePoly (r a l : ℕ) (φ : K → K) : Prop := ∃ P Q : K[X], P.natDegree ≤ r ∧ Q.natDegree ≤ r ∧
  ∀ x, φ x = P.eval (param r x a) + param r x l * Q.eval (param r x a)

/-- The exponents of `x` in such a polynomial. -/
def curveExponents (r a l : ℕ) (k : Fin 2 × Fin (r + 1)) : ℕ :=
  k.1 * 2 ^ (2 * r - (l + 1) / 2) + k.2 * 2 ^ (2 * r - (a + 1) / 2)

theorem curveExponents_le (a l : ℕ) (k : Fin 2 × Fin (r + 1)) : curveExponents r a l k ≤ 2 ^ (3 * r) :=
  (Nat.add_le_add ((Nat.mul_le_mul_right _ k.1.is_le).trans_eq (one_mul _)) (Nat.mul_le_mul_right _ k.2.is_le)).trans
    (exponent_le (Nat.sub_le _ _) (Nat.sub_le _ _))

theorem IsCurvePoly.sparse {a : ℕ} {φ : K → K} (H : IsCurvePoly r a l φ) :
    ∃ c, ∀ x, sparsePoly (curveExponents r a l) c x = φ x := by
  obtain ⟨P, Q, degP, degQ, eq⟩ := H
  refine ⟨fun k => (![P, Q] k.1).coeff k.2, fun x => ?_⟩
  rw [eq, eval_eq_sum_range' (Nat.lt_add_one_of_le degP), eval_eq_sum_range' (Nat.lt_add_one_of_le degQ), sum_range,
    sum_range, mul_sum, sparsePoly, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [curveExponents, param, pow_add, pow_mul', mul_left_comm]

section Probe
variable {M : Type} [AddCommGroup M] [Module K M] {e : K} {F : (ℕ → M) → K} {D : (ℕ → M) → M →ₗ[K] K}

theorem DegreeAlong.isCurvePoly (H : DegreeAlong i r F) (l : ℕ) (z : ℕ → M) :
    IsCurvePoly r (moved i l) l fun x : K => F (shear l (param r x) z) :=
  let ⟨P, degree, eq⟩ := H l z
  ⟨P, 0, degree, by simp, by simp [eq]⟩

/-- What is interpolated to gain the direction `l + 1`: at first `F` itself, and then its derivative in the latest
direction. -/
def probe (i : ℕ) (F : (ℕ → M) → K) (D : (ℕ → M) → M →ₗ[K] K) (l : ℕ) (z : ℕ → M) : K :=
  if l = i then F z else D z (z l)

theorem HasDerivative.isCurvePoly_probe (H : HasDerivative i r e F D) (l : ℕ) (z : ℕ → M) :
    IsCurvePoly r (moved i l) l fun x : K => probe i F D l (shear l (param r x) z) := by
  unfold probe
  split_ifs
  · exact H.degree.isCurvePoly l z
  obtain ⟨P, degP, hP⟩ := H.degree_derivative (z l) l z
  obtain ⟨Q, degQ, hQ⟩ := H.degree_derivative (z (l + 1)) l z
  exact ⟨P, Q, degP, degQ, fun x => by simp [← hP, ← hQ, shear_self]⟩

/-- As a polynomial in `xₗ`, the probe has the derivative in the next direction as its linear coefficient. This is
where the square roots are used. -/
theorem HasDerivative.slope_probe (H : HasDerivative i r e F D) (hi : i ≤ l) (hl : l ≤ 4 * r) (z : ℕ → M) :
    ∃ W : K[X], W.natDegree ≤ 2 ^ (3 * r) ∧ W.coeff 1 = D z (z (l + 1)) ∧
      ∀ x : K, probe i F D l (shear l (param r x) z) = W.eval (param r x l) := by
  obtain rfl | later := hi.eq_or_lt
  · obtain ⟨P, degree, slope, eq⟩ := H.slope z
    exact ⟨P, by have := exponent_le (2 * r).zero_le (2 * r).zero_le; omega, slope, by simp [probe, eq]⟩
  obtain ⟨P, degP, hP⟩ := H.degree_derivative (z l) l z
  obtain ⟨Q, degQ, hQ⟩ := H.degree_derivative (z (l + 1)) l z
  obtain ⟨k, pos, le, power⟩ : ∃ k, 0 < k ∧ k ≤ 2 * r ∧ ∀ x : K, param r x (moved i l) = param r x l ^ 2 ^ k := by
    refine ⟨_, ?_, ?_, fun x => param_eq_pow x ?_ hl⟩ <;> unfold moved <;> split_ifs <;> omega
  have degree {P : K[X]} (h : P.natDegree ≤ r) : (expand K (2 ^ k) P).natDegree ≤ r * 2 ^ k := by
    rw [natDegree_expand]; gcongr
  have room := exponent_le le (2 * r).zero_le
  refine ⟨expand K (2 ^ k) P + X * expand K (2 ^ k) Q, natDegree_add_le_of_degree_le ((degree degP).trans (by omega))
    ((natDegree_mul_le_of_le natDegree_X_le (degree degQ)).trans (by omega)), ?_,
    fun x => by simp [probe, later.ne', ← power, ← hP, ← hQ, shear_self]⟩
  have Q₀ : D z (z (l + 1)) = Q.coeff 0 := by simpa [coeff_zero_eq_eval_zero] using hQ fun _ => 0
  simp [coeff_expand, pos.ne', Q₀]

end Probe

variable [Fintype K] [CharP K 2] {R Y : Type} [CommRing R] [Finite Y] {V : Submodule R (Y → R)} {e : K}
  {f F F' : Y → (ℕ → Fin (4 * r) → K) → K} {D : Y → (ℕ → Fin (4 * r) → K) → (Fin (4 * r) → K) →ₗ[K] K}

variable (i f F D) in
/-- The triple `(f g, D v, D (g l))` is known for all bases `g` and all `v` in the span of the columns before `l`. -/
def KnowsDirections (l : ℕ) (V : Submodule R (Y → R)) : Prop := ∀ g : FrobeniusBasis K r, ∀ v ∈ flag K g.vec l,
  Known V fun y => ![f y g.vec, D y g.vec v, probe i (F y) (D y) l g.vec]

variable (large : LargeField (Fintype.card K) r h j) (hf : ∀ y, DegreeAlong i' r (f y))
include large hf

/-- One more direction, for one interpolation for each pair `(g, v)`. -/
theorem KnowsDirections.succ (known : KnowsDirections i f F D l V) (hD : ∀ y, HasDerivative i r e (F y) (D y))
    (hi : i ≤ l) (hl : l ≤ 4 * r) :
    (balancedGates h j).Builds V (Fintype.card K ^ (18 * r + 6)) (KnowsDirections i f F D (l + 1)) := by
  refine Builds.le (Builds.all fun g : FrobeniusBasis K r =>
    Builds.all (n := Fintype.card K ^ (2 * (r + 1) * 3)) fun v : Fin (4 * r) → K => ?_)
    ((Nat.mul_le_mul_right _ FrobeniusBasis.card_le).trans_eq (by simp; ring))
  by_cases hv : v ∈ flag K g.vec (l + 1)
  case neg => exact .done fun _ _ => hv.elim
  obtain ⟨k, u, hu, rfl⟩ := mem_flag_succ.1 hv
  -- The triple along the curve is known at each point, so one interpolation makes it known as a whole.
  let G (y : Y) (x : K) := ![f y (g.curve l x).vec, D y (g.curve l x).vec u, probe i (F y) (D y) l (g.curve l x).vec]
  let moves := ![moved i' l, moved i l, moved i l]
  have shape (y m) : IsCurvePoly r (moves m) l (G y · m) := by
    fin_cases m
    exacts [(hf y).isCurvePoly l _, ((hD y).degree_derivative u).isCurvePoly l _, (hD y).isCurvePoly_probe l _]
  have whole := interpolate (h := h) (j := j) _ (fun m => curveExponents_le (r := r) (moves m) l)
    (by simpa using large.count) G (fun y m => (shape y m).sparse)
    fun x => known (g.curve l x) u (flag_le_flag_shear _ _ _ hu)
  refine (whole.le (by simp)).imp fun V' _ whole _ => whole.of_determined fun y y' same => ?_
  -- Its constant terms and the linear coefficient of the probe determine the next triple.
  obtain ⟨f_eq, u_eq, probe_eq⟩ : f y g.vec = f y' g.vec ∧ D y g.vec u = D y' g.vec u ∧
      probe i (F y) (D y) l g.vec = probe i (F y') (D y') l g.vec := by
    simpa [G, FrobeniusBasis.curve] using congrFun same 0
  have l_eq : D y g.vec (g.vec l) = D y' g.vec (g.vec l) := by
    unfold probe at probe_eq
    split_ifs at probe_eq with first
    exacts [by rw [first, (hD y).euler, (hD y').euler, probe_eq], probe_eq]
  have next_eq : D y g.vec (g.vec (l + 1)) = D y' g.vec (g.vec (l + 1)) := by
    obtain ⟨W, degree, slope, eq⟩ := (hD y).slope_probe hi hl g.vec
    obtain ⟨W', degree', slope', eq'⟩ := (hD y').slope_probe hi hl g.vec
    rw [← slope, ← slope', eq_of_natDegree_lt_card_of_eval_eq W W' (param_injective (r := r) l)
      (fun x => (eq x).symm.trans ((congrFun₂ same x 2).trans (eq' x))) ((max_le degree degree').trans_lt large.degree)]
  simp [probe, show l + 1 ≠ i by omega, f_eq, u_eq, l_eq, next_eq]

/-- If `F` is known at every Frobenius basis, together with `f`, then gates make its derivative known there too. -/
theorem builds_derivative {v : Fin (4 * r) → K} (hF : ∀ y, Differentiates i r e v (F y) (F' y)) (hi : i ≤ 4 * r)
    (known : ∀ g : FrobeniusBasis K r, Known V fun y => (f y g.vec, F y g.vec)) :
    (balancedGates h j).Builds V (4 * r * Fintype.card K ^ (18 * r + 6))
      fun V' => ∀ g : FrobeniusBasis K r, Known V' fun y => (f y g.vec, F' y g.vec) := by
  choose D hD along using hF
  have start : ∀ V' ≥ V, KnowsDirections i f F D i V' := fun V' le g u hu => by
    have zero (y) : D y g.vec u = 0 := flag_le (V := LinearMap.ker (D y g.vec)) ((hD y).earlier g.vec) hu
    simpa only [probe, ite_true, zero] using ((known g).mono le).comp fun a => ![a.1, 0, a.2]
  refine ((Builds.descend (n := 4 * r - i) (fun k => KnowsDirections i f F D (4 * r - k)) ?_ fun k hk V known => ?_).le
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).imp fun V' _ known g => ?_
  · rwa [Nat.sub_sub_self hi]
  · rw [show 4 * r - k = 4 * r - (k + 1) + 1 by omega]
    exact known.succ large hf hD (by omega) (by omega)
  · simpa [along] using (known g v (g.mem_flag_top v)).comp fun a => (a 0, a 1)

end LpnToLwe.Determinant
