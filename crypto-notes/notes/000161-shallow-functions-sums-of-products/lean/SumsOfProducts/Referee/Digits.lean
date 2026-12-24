import SumsOfProducts.Referee.MoreDerivatives

/-!
# Step 3 of Lemma 7.3: one binary digit at a time

The coefficients of a product of two polynomials are sums of many products of bits. If `u` times every derivative of `v`
is good, then so is every section of `u` times every section of `v`. This separates the sums by the last binary digits
of the exponents. When all the digits have been treated, single products of bits are left.
-/

noncomputable section

namespace SumsOfProducts.Referee

open MvPolynomial Finset

variable {Ω J : Type} {q N d : ℕ}

/-- The map that differentiates in the variables `T k` at the binary digit `k` of the exponents. The paper writes it as
`E_{0,T₀} ⋯ E_{b-1,T_{b-1}}`. -/
def digitDerivs : (n : ℕ) → (Fin n → Finset (Fin q)) → Poly q →ₗ[𝔽₂] Poly q
  | 0, _ => LinearMap.id
  | n + 1, T => derivs (T 0) ∘ₗ onSections (digitDerivs n (Fin.tail T))

theorem digitDerivs_mem_box {n : ℕ} (T : Fin n → Finset (Fin q)) :
    ∀ v ∈ box q (2 ^ n), digitDerivs n T v ∈ box q (2 ^ n) := by
  induction n with
  | zero => exact fun v hv => hv
  | succ n ih =>
    rw [pow_succ']
    exact fun v hv => derivs_mem_box _ (onSections_mem_box (by positivity) (ih _) hv)

namespace Scene

variable {s : Scene Ω J} {u v : Ω → Poly q}

variable (s) in
/-- The product of `u` and any derivative of `v` is `d`-good. -/
def Paired (d : ℕ) (u v : Ω → Poly q) : Prop := ∀ T, (fun ω => u ω * derivs T (v ω)) ∈ s.good q d

theorem Paired.pderiv_left (h : s.Paired d u v) (i : Fin q) : s.Paired d (fun ω => pderiv i (u ω)) v := fun T => by
  have moved : (fun ω => u ω * pderiv i (derivs T (v ω))) ∈ s.good q d := by
    by_cases hi : i ∈ T <;> simp only [pderiv_derivs, hi, ite_true, ite_false, mul_zero]
    exacts [Submodule.zero_mem _, h _]
  simpa only [Pi.sub_def, Derivation.coeFn_coe, pderiv_mul, add_sub_cancel_right] using
    Submodule.sub_mem _ (map_mem_good (pderiv i).toLinearMap (h T)) moved

theorem Paired.symm (h : s.Paired d u v) : s.Paired d v u := fun T => by
  have moved : s.Paired d (fun ω => derivs T (u ω)) v := by
    induction T using Finset.induction_on with
    | empty => exact h
    | insert i T hi ih => simpa only [derivs_insert hi] using ih.pderiv_left i
  simpa only [derivs_empty, mul_comm (v _)] using moved ∅

theorem Paired.project (h : s.Paired d u v) (a : Fin q → Fin 2) :
    s.Paired d (fun ω => cartier a (u ω) ^ 2 * monomial (exponents a) 1) v := by
  refine exists_projection a (P := fun L => s.Paired d (fun ω => L (u ω)) v) h fun L i c hL T => ?_
  simpa only [Pi.add_def, Pi.smul_apply, LinearMap.mulLeft_apply, add_mul, mul_assoc, smul_mul_assoc] using
    Submodule.add_mem _ (map_mem_good (LinearMap.mulLeft 𝔽₂ (X i)) (hL.pderiv_left i T)) (Submodule.smul_mem _ c (hL T))

/-- **Step 3.** All derivatives give all products of sections. -/
theorem Paired.sections (h : s.Paired d u v) (a a' : Fin q → Fin 2) :
    (fun ω => cartier a (u ω) * cartier a' (v ω)) ∈ s.good q d := by
  obtain ⟨φ, root⟩ := exists_square_root (exponents a' + exponents a)
  have product (p p' : Poly q) :
      φ (p' ^ 2 * monomial (exponents a') 1 * (p ^ 2 * monomial (exponents a) 1)) = p * p' := by
    rw [mul_mul_mul_comm, monomial_mul_monomial, mul_one, ← mul_pow, mul_comm p', root]
  simpa only [derivs_empty, product] using map_mem_good φ ((h.project a).symm.project a' ∅)

/-- The last binary digits of the place of the bit `j`. -/
def Carriers.lastDigits (Y : s.Carriers q N) (j : J) (i : Fin q) : Fin 2 := ⟨Y.place j i % 2, by omega⟩

/-- Each bit of `y` moves on to a section of its carrier. -/
def Carriers.next (Y : s.Carriers q N) : s.Carriers q N where
  poly j ω := cartier (Y.lastDigits j) (Y.poly j ω)
  place j i := ⟨Y.place j i / 2, by omega⟩
  linear j := map_mem_coeffsIn _ (Y.linear j)
  small j ω := cartier_mem_box _ (box_mono (by omega) (Y.small j ω))
  coeff_place j ω := by
    rw [coeff_cartier, ← Y.coeff_place j ω]
    refine congrArg ((_ : MvPolynomial _ _).coeff ·) (Finsupp.ext fun i => ?_)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, exponents_apply, Carriers.lastDigits]
    omega

/-- The induction over the `n` binary digits of the exponents of `v`. If the carriers times the derivatives of `v` that
have bounded order at every digit are good, then so is each bit of `y` times each coefficient of `v`. -/
theorem all_digits {b κ : ℕ} (κ_pos : 0 < κ) (n : ℕ) (pos : 0 < d) (Y : s.Carriers q (2 ^ b))
    (small : ∀ ω, v ω ∈ box q (2 ^ n))
    (listed : ∀ j (T : Fin n → Finset (Fin q)), (∀ k, #(T k) ≤ 2 * 2 ^ b * (2 ^ κ * κ)) →
      (fun ω => Y.poly j ω * digitDerivs n T (v ω)) ∈ s.good q d) (j : J) (t : Fin q →₀ ℕ) :
    (fun ω => (s.y j ω * (v ω).coeff t) • (1 : Poly q)) ∈ s.good q (((2 ^ (b + 2)) ^ (q / κ)) ^ n * d) := by
  induction n generalizing d Y v t with
  | zero =>
    obtain rfl | ne := eq_or_ne t 0
    · have constant (ω) : v ω = C ((v ω).coeff 0) := MvPolynomial.ext _ _ fun t => by
        obtain rfl | ne := eq_or_ne t 0
        · simp
        · obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ne
          rw [coeff_C, ite_eq_right ne.symm, mem_box.1 (small ω) t i (Nat.pos_of_ne_zero hi)]
      have bit (ω) : (Y.poly j ω * v ω).coeff (exponents (Y.place j)) = s.y j ω * (v ω).coeff 0 := by
        conv_lhs => rw [constant ω, mul_comm, coeff_C_mul, Y.coeff_place, mul_comm]
      simp only [← bit, pow_zero, one_mul]
      exact map_mem_good (LinearMap.toSpanSingleton 𝔽₂ (Poly q) 1 ∘ₗ lcoeff 𝔽₂ (exponents (Y.place j)))
        (listed j Fin.elim0 fun k => k.elim0)
    · obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 ne
      simp only [mem_box.1 (small _) t i (Nat.pos_of_ne_zero hi), mul_zero, zero_smul]
      exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨t, a, rfl⟩ := exists_last_digits t
    rw [pow_succ _ n, mul_assoc]
    refine ih (v := fun ω => cartier a (v ω)) (by positivity) Y.next
      (fun ω => cartier_mem_box a (pow_succ' 2 n ▸ small ω)) (fun j T bounded => ?_) t
    have paired : s.Paired _ (Y.poly j) fun ω => onSections (digitDerivs n T) (v ω) :=
      all_derivatives Y κ_pos pos (fun j T₀ bounded₀ => by
        simpa only [digitDerivs, Fin.cons_zero, Fin.tail_cons, LinearMap.comp_apply] using
          listed j (Fin.cons T₀ T) (Fin.cases (by simpa using bounded₀) (by simpa using bounded))) j
    simpa only [cartier_onSections, Carriers.next] using paired.sections (Y.lastDigits j) a

end Scene

end SumsOfProducts.Referee
