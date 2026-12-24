import DeterminantPCP.Curve.Points

/-!
# The number of points grows exponentially

Lemma A.3(c), by the argument for Eisenstein's criterion at the place where `z = 1 / x` vanishes. Let `m` be the order of the
stabilizer of `x`. The reciprocal `r` of a preimage of `x` is a root of the product of the `X - σ r`, whose lower coefficients
are rational functions of `z` that vanish at `z = 0`. So `r ^ m` vanishes there to the order of `z`, and a product of more than
`m` reciprocals vanishes to a higher order. But the sum of the products of `ℓ ^ n` of them is `z` times a function with the value 1.
-/

noncomputable section

namespace DeterminantPCP.Curve

open Finset MulAction
open Polynomial (aeval)
open scoped PowerSeries

/-! ## Rational functions of one element -/

section Fractions

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {z g a : A}

theorem isCoprime_aeval {P : Polynomial k} (h : P.coeff 0 ≠ 0) : IsCoprime (aeval z P) z := by
  refine ⟨algebraMap k A (P.coeff 0)⁻¹, -algebraMap k A (P.coeff 0)⁻¹ * aeval z P.divX, ?_⟩
  have split := congrArg (aeval z) P.X_mul_divX_add
  have cancel := congrArg (algebraMap k A) (inv_mul_cancel₀ h)
  simp only [map_add, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at split cancel
  linear_combination cancel - algebraMap k A (P.coeff 0)⁻¹ * split

variable [IsDomain A]

variable (k) in
/-- The elements that are rational functions of `z`. -/
def fractions (z : A) : Subalgebra k A where
  carrier := {g | ∃ P Q : Polynomial k, aeval z Q ≠ 0 ∧ aeval z Q * g = aeval z P}
  mul_mem' := fun ⟨P, Q, h, e⟩ ⟨P', Q', h', e'⟩ =>
    ⟨P * P', Q * Q', by simp [h, h'], by simp only [map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨P, Q, h, e⟩ ⟨P', Q', h', e'⟩ =>
    ⟨P * Q' + P' * Q, Q * Q', by simp [h, h'], by simp only [map_mul, map_add, ← e, ← e']; ring⟩
  algebraMap_mem' c := ⟨Polynomial.C c, 1, by simp, by simp⟩

theorem self_mem_fractions : z ∈ fractions k z := ⟨Polynomial.X, 1, by simp, by simp⟩

theorem mem_fractions_of_mul (ha : a ∈ fractions k z) (ne : a ≠ 0) (h : a * g ∈ fractions k z) : g ∈ fractions k z := by
  obtain ⟨⟨P, Q, hQ, e⟩, P', Q', hQ', e'⟩ := ha, h
  refine ⟨Q * P', Q' * P, ?_, ?_⟩ <;> simp only [map_mul, ← e, ← e']
  exacts [mul_ne_zero hQ' (mul_ne_zero hQ ne), by ring]

/-- A rational function of `z` that vanishes where `z` does is a multiple of `z`. -/
theorem dvd_of_mem_fractions (nonunit : ¬ IsUnit z) (nonzero : z ≠ 0) (rational : g ∈ fractions k z) {e : ℕ}
    (vanishes : z ∣ g ^ e) : z ∣ g := by
  obtain ⟨P, Q, hQ, same⟩ := rational
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing P Q with | _ d ih => ?_
  obtain ⟨P, rfl⟩ : Polynomial.X ∣ P := Polynomial.X_dvd_iff.2 <| by_contra fun h =>
    nonunit (((isCoprime_aeval h).pow_left (m := e)).isUnit_of_dvd' (by rw [← same, mul_pow]; exact vanishes.mul_left _) dvd_rfl)
  by_cases h : Q.coeff 0 = 0
  · obtain ⟨Q, rfl⟩ := Polynomial.X_dvd_iff.2 h
    simp only [map_mul, Polynomial.aeval_X, mul_assoc] at hQ same
    refine ih _ ?_ P Q (right_ne_zero_of_mul hQ) (mul_left_cancel₀ nonzero same) rfl
    rw [← hd, Polynomial.natDegree_X_mul fun zero => by simp [zero] at hQ]
    exact Nat.lt_succ_self _
  · exact (isCoprime_aeval h).symm.dvd_of_dvd_mul_left (by simp [same])

end Fractions

/-- **A form that is invariant under the stabilizer of a branch is a rational function of that branch**, if `t` is one. This
is Lagrange interpolation over the conjugates of the branch. -/
theorem AreBranches.mem_fractions {k ι : Type} [Field k] [Fintype ι] {w : ℕ} {u : ι → k⟦X⟧} (hu : AreBranches w u) {i₀ : ι}
    (ht : t ∈ fractions k (u i₀)) {g : (ι → k⟦X⟧) → k⟦X⟧} (hg : g ∈ forms k ι w)
    (invariant : ∀ σ : galois w u, σ.val i₀ = i₀ → g (u ∘ σ.val) = g u) : g u ∈ fractions k (u i₀) := by
  classical
  have polynomial {m c} (h : HasWeight w m c) : c ∈ fractions k (u i₀) := by
    obtain ⟨p, -, rfl⟩ := h
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.coe_add]; exact add_mem hp hq
    | monomial i a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
      exact mul_mem (Subalgebra.algebraMap_mem _ a) (pow_mem ht i)
  obtain ⟨D, hD, c, rational⟩ := hu.exists_denominator
  have fixed (f : forms k ι w) (h : ∀ σ : galois w u, f.val (u ∘ σ.val) = f.val u) : f.val u ∈ fractions k (u i₀) :=
    let ⟨_, hf⟩ := f.2
    mem_fractions_of_mul (by simpa using polynomial (rational 0 _ (.const .one) fun _ => rfl)) hD
      (polynomial (rational _ _ hf h))
  let orbit : Finset ι := {i | ∃ σ : galois w u, σ.val i₀ = i}
  choose! τ hτ using fun i (hi : i ∈ orbit) => (mem_filter.1 hi).2
  have interpolated {g} (hg : g ∈ forms k ι w) (invariant : ∀ σ : galois w u, σ.val i₀ = i₀ → g (u ∘ σ.val) = g u) :
      (∏ i ∈ univ.erase i₀, (u i₀ - u i)) * g u ∈ fractions k (u i₀) := by
    have same (ρ ρ' : galois w u) (h : ρ.val i₀ = ρ'.val i₀) : g (u ∘ ρ.val) = g (u ∘ ρ'.val) := by
      simpa [Function.comp_def] using
        conjugate_eq ρ' (rename_mem_forms hg (ρ'⁻¹ * ρ).val) hg (invariant (ρ'⁻¹ * ρ) (by simp [h]))
    let H : Polynomial (forms k ι w) := ∑ i ∈ orbit,
      (∏ i' ∈ univ.erase i, (Polynomial.X - Polynomial.C ⟨_, var_mem_forms i'⟩)) *
        Polynomial.C ⟨_, rename_mem_forms hg (τ i).val⟩
    let value (y : ι → k⟦X⟧) : forms k ι w →+* k⟦X⟧ := (Pi.evalRingHom _ y).comp (forms k ι w).val.toRingHom
    have expand (y) : H.map (value y) = ∑ i ∈ orbit,
        (∏ i' ∈ univ.erase i, (Polynomial.X - Polynomial.C (y i'))) * Polynomial.C (g (y ∘ (τ i).val)) := by
      simp [H, value, Polynomial.map_sum, Polynomial.map_prod]
    have stable (σ : galois w u) : H.map (value (u ∘ σ.val)) = H.map (value u) := by
      rw [expand, expand]
      have moved (i) : i ∈ orbit ↔ σ.val i ∈ orbit := by
        simp only [orbit, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨ρ, h⟩ => ⟨σ * ρ, by simp [h]⟩, fun ⟨ρ, h⟩ => ⟨σ⁻¹ * ρ, by simp [h]⟩⟩
      refine sum_equiv σ.val moved fun i hi => congrArg₂ _ (prod_equiv σ.val (by simp) fun _ _ => rfl) (congrArg _ ?_)
      exact same (σ * τ i) _ (by simp [hτ i hi, hτ _ ((moved i).1 hi)])
    have start : i₀ ∈ orbit := mem_filter.2 ⟨mem_univ _, 1, rfl⟩
    have at_branch : (H.map (value u)).eval (u i₀) = (∏ i ∈ univ.erase i₀, (u i₀ - u i)) * g u := by
      rw [expand, Polynomial.eval_finsetSum, sum_eq_single_of_mem i₀ start fun i _ ne => ?_]
      · simp [Polynomial.eval_prod, invariant _ (hτ i₀ start)]
      · rw [Polynomial.eval_mul, Polynomial.eval_prod, prod_eq_zero (mem_erase.2 ⟨ne.symm, mem_univ i₀⟩) (by simp), zero_mul]
    rw [← at_branch, Polynomial.eval_eq_sum_range]
    refine sum_mem fun j _ => mul_mem ?_ (pow_mem self_mem_fractions j)
    rw [Polynomial.coeff_map]
    exact fixed (H.coeff j) fun σ =>
      (Polynomial.coeff_map ..).symm.trans ((congrArg (·.coeff j) (stable σ)).trans (Polynomial.coeff_map ..))
  exact mem_fractions_of_mul (by simpa using interpolated (one_mem _) fun _ _ => rfl)
    (prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (hu.distinct.ne (ne_of_mem_erase hi).symm)) (interpolated hg invariant)

/-! ## Orders of vanishing -/

section Orders

open Polynomial

variable {A ι : Type} [CommRing A] [Fintype ι] {z : A} {r : ι → A}

/-- If all the roots lie in an ideal, then so do the lower coefficients. -/
theorem coeff_prod_mem {I : Ideal A} (h : ∀ i, r i ∈ I) {j : ℕ} (lt : j < Fintype.card ι) :
    (∏ i, (X - C (r i))).coeff j ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, Polynomial.map_prod]
  simp [Ideal.Quotient.eq_zero_iff_mem.2 (h _), coeff_X_pow, lt.ne]

theorem dvd_pow_card [Nontrivial A] (lower : ∀ j < Fintype.card ι, z ∣ (∏ i, (X - C (r i))).coeff j) (i : ι) :
    z ∣ r i ^ Fintype.card ι := by
  have degree : (∏ i, (X - C (r i))).natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have root : (∏ i, (X - C (r i))).eval (r i) = 0 := by
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [eval_eq_sum_range, sum_range_succ, (monic_prod_X_sub_C _ _).coeff_natDegree, one_mul, degree,
    add_eq_zero_iff_eq_neg'] at root
  rw [root]
  exact (dvd_sum fun j hj => (lower j (mem_range.1 hj)).mul_right _).neg_right

/-- Let `z` divide the `m`-th power of each `r i`. Then a sum of products of more than `m` of them vanishes to a higher order
than `z`. Raising to a large power of 2 is additive, and turns the orders into whole numbers. -/
theorem dvd_pow_of_coeff_eq [IsDomain A] [CharP A 2] (nonzero : z ≠ 0) {m d : ℕ} (pos : 0 < m) (lt : m < d)
    (order : ∀ i, z ∣ r i ^ m) {c : A} (h : (∏ i, (1 - C (r i) * X)).coeff d = z * c) : ∃ N, z ∣ c ^ N := by
  let I := Ideal.span (Set.range r)
  have products : z * c ∈ I ^ d := h ▸ (mem_reesAlgebra_iff I _).1 (prod_mem fun i _ => sub_mem (one_mem _) <| by
    rw [C_mul_X_eq_monomial, reesAlgebra.monomial_mem, pow_one]
    exact Ideal.subset_span ⟨i, rfl⟩) d
  let b := m * (m + 2)
  let e := 2 ^ b / m
  have many : 2 ^ b + 1 ≤ e * d := by
    have above : 2 ^ b < m * (e + 1) := Nat.lt_mul_div_succ _ pos
    have large : m + 2 ≤ e := (Nat.le_div_iff_mul_le pos).2 (mul_comm m _ ▸ Nat.lt_two_pow_self.le)
    nlinarith [Nat.mul_le_mul_left e (Nat.succ_le_of_lt lt)]
  have raised : I.map (iterateFrobenius A 2 b) ≤ .span {z ^ e} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Ideal.mem_span_singleton.2 <| (pow_dvd_pow_of_dvd (order i) e).trans <| by
      rw [← pow_mul, iterateFrobenius_def]
      exact pow_dvd_pow _ (Nat.mul_div_le _ _)
  have high : z ^ (e * d) ∣ (z * c) ^ 2 ^ b := by
    rw [pow_mul, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    refine Ideal.pow_right_mono raised _ ?_
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem (iterateFrobenius A 2 b) products
  rw [mul_pow] at high
  exact ⟨_, (mul_dvd_mul_iff_left (pow_ne_zero _ nonzero)).1 (pow_succ z _ ▸ (pow_dvd_pow z many).trans high)⟩

end Orders

/-! ## Functions without poles -/

section Regular

open PowerSeries

variable (k : Type) [Field k] (ℓ : ℕ)

/-- The polynomials in `t` and the reciprocals of the torsion points of level `n`. -/
def regular (n : ℕ) : Subalgebra k k⟦X⟧ :=
  (forms k (torsion k ℓ n) (ℓ - 1)).map (Pi.evalAlgHom k (fun _ => k⟦X⟧) (reciprocal k ℓ n))

variable {k ℓ} {n i : ℕ} {x v y : k⟦X⟧}

theorem inverse_mem_regular (hv : v ∈ torsion k ℓ n) : Ring.inverse v ∈ regular k ℓ n := ⟨_, var_mem_forms ⟨v, hv⟩, rfl⟩

variable [CharP k 2] [Admissible ℓ]

theorem isUnit_of_mem_fiber (hv : v ∈ fiber ℓ i y) (hy : IsUnit y) : IsUnit v :=
  isUnit_of_dvd_unit ⟨_, (mem_fiber.1 hv).symm.trans (iterate_φ ℓ i v)⟩ hy

/-- A power of `1 / v` clears the denominator of `φⁱ(v)`, which is a polynomial in `t` and `v`. -/
theorem exists_pow_mul_iterate_mem (hv : v ∈ torsion k ℓ n) (unit : IsUnit v) (i : ℕ) :
    ∃ e, Ring.inverse v ^ e * (φ ℓ)^[i] v ∈ regular k ℓ n := by
  have power (e : ℕ) := pow_mem (inverse_mem_regular hv) e
  let S : Subsemiring k⟦X⟧ :=
    { carrier := {z | ∃ e, Ring.inverse v ^ e * z ∈ regular k ℓ n}
      zero_mem' := ⟨0, by simp⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨e, h⟩ ⟨e', h'⟩ =>
        ⟨e + e', by convert add_mem (mul_mem (power e') h) (mul_mem (power e) h') using 1; ring⟩
      mul_mem' := fun ⟨e, h⟩ ⟨e', h'⟩ => ⟨e + e', by convert mul_mem h h' using 1; ring⟩ }
  have var : t ∈ S := ⟨0, fun _ => t, ⟨_, .const .var⟩, by simp⟩
  show (φ ℓ)^[i] v ∈ S
  induction i with
  | zero => exact ⟨1, by simp [Ring.inverse_mul_cancel _ unit]⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply', φ_apply]
    exact S.add_mem (S.add_mem ih (S.mul_mem var (S.pow_mem ih _))) (S.mul_mem (S.add_mem S.one_mem var) (S.pow_mem ih _))

variable [IsAlgClosed k]

/-- The coordinate has a pole, because `(1 + t) (x + x^ℓ)^(ℓ - 1) = 1`. -/
theorem IsCoordinate.notMem_regular (hx : IsCoordinate ℓ x) : x ∉ regular k ℓ n := by
  have := ell_bounds ℓ
  have nonzero : x + x ^ ℓ ≠ 0 := fun h => by
    have := transcendental_iff.1 hx.transcendental (Polynomial.X + Polynomial.X ^ ℓ) (by simpa using h)
    simpa [Polynomial.coeff_X_pow, show 1 ≠ ℓ by omega] using congrArg (Polynomial.coeff · 1) this
  have equation : (1 + t) * (x + x ^ ℓ) ^ (ℓ - 1) = 1 := mul_left_cancel₀ nonzero <| by
    have zero : φ ℓ x = 0 := mem_fiber.1 hx.mem
    rw [φ_apply, pow_two, pow_mul] at zero
    rw [mul_left_comm, mul_pow_sub_one (by omega), add_pow_ell]
    linear_combination zero - CharTwo.add_self_eq_zero x
  intro mem
  obtain ⟨f, hf, value : f _ = _⟩ := pow_mem (add_mem mem (pow_mem mem ℓ)) (ℓ - 1)
  exact (areBranches k ℓ n).one_add_t_mul_ne_one hf (by rw [value, equation])

end Regular

/-! ## The place where `1 / x` vanishes -/

variable {k : Type} [Field k] {ℓ : ℕ} [Admissible ℓ] {x : k⟦X⟧}

open Polynomial in
/-- At `t = 1` the map `φ` drops to `v ↦ v + v^ℓ`, so its `n`-th iterate has the leading term `X ^ ℓ ^ n`. -/
theorem exists_iterate_at_one {R : Subalgebra k k⟦X⟧} {B : Type} [CommRing B] [Nontrivial B] (π : R →+* B) {T : R}
    (hT : T.val = t) (one : π T = 1) (zero : π (1 + T) = 0) (n : ℕ) :
    ∃ E : R[X], E.map R.val.toRingHom = X * division k ℓ n ∧ (E.map π).IsMonicOfDegree (ℓ ^ n) := by
  have := ell_bounds ℓ
  induction n with
  | zero => exact ⟨X, by simp [division], by simpa using isMonicOfDegree_X B⟩
  | succ n ih =>
    obtain ⟨E, lifts, monic⟩ := ih
    refine ⟨E + C T * E ^ ℓ + C (1 + T) * E ^ ℓ ^ 2, ?_, ?_⟩ <;>
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C]
    · rw [lifts, show R.val.toRingHom T = t from hT, show R.val.toRingHom (1 + T) = 1 + t from congrArg (1 + ·) hT, division,
        mul_pow, mul_pow, ← mul_pow_sub_one (n := ℓ) (by omega) X, ← mul_pow_sub_one (n := ℓ ^ 2) (by omega) X]
      ring
    · rw [one, zero, map_one, map_zero, one_mul, zero_mul, add_zero, add_comm, pow_succ]
      exact (monic.pow ℓ).add_right (by rw [monic.natDegree_eq]; nlinarith [Nat.pow_pos (n := n) (show 0 < ℓ by omega)])

variable [CharP k 2] [IsAlgClosed k]

open Polynomial in
/-- The polynomial `φⁿ(X) - x`, in terms of the reciprocals of its roots. -/
theorem equation_eq_prod (hx : IsUnit x) (n : ℕ) :
    X * division k ℓ n - C x = C (-x) * ∏ v ∈ fiber ℓ n x, (1 - C (Ring.inverse v) * X) := by
  obtain ⟨c, factored⟩ : ∃ c, X * division k ℓ n - C x = C c * ∏ v ∈ fiber ℓ n x, (X - C v) :=
    ⟨_, eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C (fun v => v) _)
      (prod_X_sub_C_dvd_of_eval_eq_zero fun v hv => isRoot_of_mem_roots ((mem_roots_equation ℓ).2 (mem_fiber.1 hv)))
      (by rw [natDegree_prod_of_monic _ _ fun v _ => monic_X_sub_C v]; simpa [card_fiber] using natDegree_equation_le ℓ n x)⟩
  have at_zero : -x = c * ∏ v ∈ fiber ℓ n x, -v := by simpa [eval_prod] using congrArg (eval 0) factored
  rw [factored, at_zero, map_mul, map_prod, mul_assoc, ← prod_mul_distrib]
  refine congrArg _ (prod_congr rfl fun v hv => ?_)
  have cancel := congrArg C (Ring.inverse_mul_cancel v (isUnit_of_mem_fiber hv hx))
  simp only [map_mul, map_one, map_neg] at cancel ⊢
  linear_combination -X * cancel

namespace IsCoordinate

variable (hx : IsCoordinate ℓ x) (n : ℕ)

/-- The function `z = 1 / x`. -/
def z : regular k ℓ (n + 1) := ⟨Ring.inverse x, inverse_mem_regular (torsion_mono n.succ_pos hx.mem)⟩

omit [IsAlgClosed k] in
theorem z_ne_zero : hx.z n ≠ 0 := fun h =>
  left_ne_zero_of_mul_eq_one (Ring.inverse_mul_cancel x hx.isUnit) (congrArg Subtype.val h)

theorem not_isUnit_z : ¬ IsUnit (hx.z n) := fun unit =>
  let ⟨y, hy⟩ := unit.exists_left_inv
  hx.notMem_regular (n := n + 1) (left_inv_eq_right_inv (congrArg Subtype.val hy) (Ring.inverse_mul_cancel x hx.isUnit) ▸ y.2)

omit [IsAlgClosed k] in
include hx in
/-- The equation `φ x = 0`, divided by `x ^ q`. -/
theorem equation_inverse : Ring.inverse x ^ (ℓ ^ 2 - 1) + t * Ring.inverse x ^ (ℓ ^ 2 - ℓ) + (1 + t) = 0 := by
  have := ell_bounds ℓ
  have power {e} (le : e ≤ ℓ ^ 2) : Ring.inverse x ^ ℓ ^ 2 * x ^ e = Ring.inverse x ^ (ℓ ^ 2 - e) := by
    conv_lhs => rw [← Nat.sub_add_cancel le, pow_add, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel x hx.isUnit, one_pow,
      mul_one]
  have zero : x + t * x ^ ℓ + (1 + t) * x ^ ℓ ^ 2 = 0 := mem_fiber.1 hx.mem
  have last := power le_rfl
  rw [Nat.sub_self, pow_zero] at last
  rw [← power (by omega), ← power (by omega)]
  linear_combination Ring.inverse x ^ ℓ ^ 2 * zero - (1 + t) * last

include hx in
theorem t_mem_fractions : t ∈ fractions k (Ring.inverse x) := by
  have := ell_bounds ℓ
  have self := self_mem_fractions (k := k) (z := Ring.inverse x)
  refine mem_fractions_of_mul (add_mem (one_mem _) (pow_mem self (ℓ ^ 2 - ℓ))) (fun h => hx.not_isUnit_z 0 ?_) ?_
  · have sum : 1 + hx.z 0 ^ (ℓ ^ 2 - ℓ) = 0 := Subtype.ext h
    have divides : hx.z 0 ∣ hx.z 0 ^ (ℓ ^ 2 - ℓ) := dvd_pow_self _ (by omega)
    exact isUnit_of_dvd_one ((dvd_add_left divides).1 (sum ▸ dvd_zero _))
  · convert neg_mem (add_mem (one_mem _) (pow_mem self (ℓ ^ 2 - 1))) using 1
    linear_combination hx.equation_inverse

/-- The reciprocal of a preimage of `x`. -/
def root (v : fiber ℓ n x) : regular k ℓ (n + 1) := ⟨Ring.inverse v.val, inverse_mem_regular (mem_fiber_trans v.2 hx.mem)⟩

omit [IsAlgClosed k] in
/-- These reciprocals vanish where `z` does. -/
theorem root_mem_radical (v : fiber ℓ n x) : hx.root n v ∈ (Ideal.span {hx.z n}).radical := by
  obtain ⟨e, h⟩ := exists_pow_mul_iterate_mem (mem_fiber_trans v.2 hx.mem) (isUnit_of_mem_fiber v.2 hx.isUnit) n
  refine ⟨e, Ideal.mem_span_singleton.2 ⟨⟨_, h⟩, Subtype.ext ?_⟩⟩
  show Ring.inverse v.val ^ e = Ring.inverse x * (Ring.inverse v.val ^ e * _)
  rw [mem_fiber.1 v.2, mul_left_comm, Ring.inverse_mul_cancel x hx.isUnit, mul_one]

/-- Their order of vanishing is at least that of `z`, divided by the order of the stabilizer. -/
theorem z_dvd_root_pow [Fintype (stabilizer (Point k ℓ (n + 1)) x)] (v : fiber ℓ n x) :
    hx.z n ∣ hx.root n v ^ Fintype.card (stabilizer (Point k ℓ (n + 1)) x) := by
  have mem : x ∈ torsion k ℓ (n + 1) := torsion_mono n.succ_pos hx.mem
  have level : v.val ∈ torsion k ℓ (n + 1) := mem_fiber_trans v.2 hx.mem
  let G := stabilizer (Point k ℓ (n + 1)) x
  let move (σ : G) : fiber ℓ n x := ⟨σ.val • v.val, σ.val.smul_mem_fiber level v.2 σ.2⟩
  suffices hx.z n ∣ hx.root n (move 1) ^ Fintype.card G by simpa [move] using this
  refine dvd_pow_card (r := fun σ => hx.root n (move σ)) (fun j lt => ?_) 1
  obtain ⟨e, vanishes⟩ := coeff_prod_mem (fun σ => hx.root_mem_radical n (move σ)) lt
  refine dvd_of_mem_fractions (k := k) (hx.not_isUnit_z n) (hx.z_ne_zero n) ?_ (Ideal.mem_span_singleton.1 vanishes)
  -- The coefficient is a form that the stabilizer fixes.
  let F := forms k (torsion k ℓ (n + 1)) (ℓ - 1)
  let H : Polynomial F := ∏ σ : G, (Polynomial.X - Polynomial.C ⟨_, var_mem_forms (σ.val.val ⟨v, level⟩)⟩)
  let value (y : torsion k ℓ (n + 1) → k⟦X⟧) : F →+* k⟦X⟧ := (Pi.evalRingHom _ y).comp F.val.toRingHom
  have expand (y) : (H.coeff j).val y = (∏ σ : G, (Polynomial.X - Polynomial.C (y (σ.val.val ⟨v, level⟩)))).coeff j :=
    (Polynomial.coeff_map (value y) j).symm.trans (by simp [H, value, Polynomial.map_prod])
  obtain ⟨p, q, hq, quotient⟩ := (areBranches k ℓ (n + 1)).mem_fractions (i₀ := ⟨x, mem⟩) hx.t_mem_fractions (H.coeff j).2
    fun ρ fixes => by
      let ρ' : G := ⟨ρ, (Point.smul_eq ρ mem).trans (congrArg Subtype.val fixes)⟩
      rw [expand, expand]
      exact congrArg (Polynomial.coeff · j) (Fintype.prod_equiv (Equiv.mulLeft ρ') _ _ fun _ => rfl)
  have same : (H.coeff j).val (reciprocal k ℓ (n + 1)) =
      ((∏ σ : G, (Polynomial.X - Polynomial.C (hx.root n (move σ)))).coeff j).val := by
    refine (expand _).trans (Eq.trans ?_ (Polynomial.coeff_map (regular k ℓ (n + 1)).val.toRingHom j))
    simp [Polynomial.map_prod, root, move, reciprocal, Point.smul_eq _ level]
  have down (p : Polynomial k) : aeval (reciprocal k ℓ (n + 1) ⟨x, mem⟩) p = (aeval (hx.z n) p).val :=
    Polynomial.aeval_algHom_apply (regular k ℓ (n + 1)).val (hx.z n) p
  simp only [same, down] at hq quotient
  exact ⟨p, q, fun h => hq (congrArg Subtype.val h), Subtype.ext quotient⟩

include hx in
/-- **Lemma A.3(c).** The stabilizer of the coordinate grows exponentially with the level. -/
theorem pow_le_card_stabilizer : ℓ ^ n ≤ Nat.card (stabilizer (Point k ℓ (n + 1)) x) := by
  have := ell_bounds ℓ
  let : Fintype (stabilizer (Point k ℓ (n + 1)) x) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  by_contra! small
  let R := regular k ℓ (n + 1)
  have : CharP R 2 := charP_of_injective_algebraMap' k 2
  -- We have `t = 1` where `z` vanishes.
  let T : R := ⟨t, _, ⟨_, .const .var⟩, rfl⟩
  have divides : hx.z n ∣ 1 + T := by
    have equation : hx.z n ^ (ℓ ^ 2 - 1) + T * hx.z n ^ (ℓ ^ 2 - ℓ) + (1 + T) = 0 := Subtype.ext hx.equation_inverse
    have first : hx.z n ∣ hx.z n ^ (ℓ ^ 2 - 1) := dvd_pow_self _ (by omega)
    have second : hx.z n ∣ hx.z n ^ (ℓ ^ 2 - ℓ) := dvd_pow_self _ (by omega)
    exact (dvd_add_right (first.add (second.mul_left T))).1 (equation ▸ dvd_zero _)
  obtain ⟨B, _, _, π, kills⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Nontrivial B) (π : R →+* B), ∀ g, hx.z n ∣ g → π g = 0 :=
    ⟨R ⧸ Ideal.span {hx.z n}, inferInstance,
      Ideal.Quotient.nontrivial_iff.2 (mt Ideal.span_singleton_eq_top.1 (hx.not_isUnit_z n)), Ideal.Quotient.mk _,
      fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 h)⟩
  have one : π T = 1 := by rw [← sub_eq_zero, ← map_one π, ← map_sub, CharTwo.sub_eq_add, add_comm, kills _ divides]
  obtain ⟨E, lifts, monic⟩ := exists_iterate_at_one (ℓ := ℓ) π (T := T) rfl one (kills _ divides) n
  have leading : π (E.coeff (ℓ ^ n)) = 1 := by
    rw [← Polynomial.coeff_map, ← monic.natDegree_eq]
    exact monic.monic.coeff_natDegree
  -- That coefficient is `x` times a sum of products of `ℓ ^ n` reciprocals.
  let S : Polynomial R := ∏ v, (1 - Polynomial.C (hx.root n v) * Polynomial.X)
  have coefficient : S.coeff (ℓ ^ n) = hx.z n * -E.coeff (ℓ ^ n) := Subtype.ext <| by
    have mapped : S.map R.val.toRingHom = ∏ v ∈ fiber ℓ n x, (1 - Polynomial.C (Ring.inverse v) * Polynomial.X) := by
      rw [← prod_coe_sort (fiber ℓ n x)]
      simp [S, root, Polynomial.map_prod]
    have compared := congrArg (·.coeff (ℓ ^ n)) (equation_eq_prod (ℓ := ℓ) hx.isUnit n)
    simp only [← lifts, ← mapped, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
      Polynomial.coeff_C_of_ne_zero (pow_ne_zero n (show ℓ ≠ 0 by omega)), sub_zero] at compared
    show (S.coeff _).val = Ring.inverse x * -(E.coeff _).val
    rw [show (E.coeff _).val = -x * (S.coeff _).val from compared]
    linear_combination -(S.coeff (ℓ ^ n)).val * Ring.inverse_mul_cancel x hx.isUnit
  obtain ⟨N, high⟩ := dvd_pow_of_coeff_eq (hx.z_ne_zero n) Fintype.card_pos small (hx.z_dvd_root_pow n) coefficient
  have zero := kills _ high
  rw [map_pow, map_neg, leading] at zero
  exact (isUnit_one.neg.pow N).ne_zero zero

end IsCoordinate

end DeterminantPCP.Curve
