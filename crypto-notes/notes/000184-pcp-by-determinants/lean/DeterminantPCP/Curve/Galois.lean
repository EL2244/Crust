import DeterminantPCP.Curve.Forms

/-!
# The Galois group, and the bound on zeros

Let `u i` be finitely many distinct power series whose power sums are polynomials in `t`. One may think of them as the
branches over `t = 0` of an algebraic function. Their Galois group is defined as Galois defined it: it consists of the
permutations that keep every polynomial relation. Its elements `σ` are the points of the curve over `t = 0`, and the
expansion of a form `f` at the point `σ` is the series `f (u ∘ σ)`.

The main result is `zeros_le`: a nonzero form of weight `m` vanishes at no more than a fraction `m / w` of the points,
counted with multiplicity. The product of all its expansions is invariant, and so is a polynomial in `t` of known degree.
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset

variable {k ι : Type} [Field k] [Fintype ι] {w m : ℕ} {u : ι → k⟦X⟧} {f g : (ι → k⟦X⟧) → k⟦X⟧}

/-- The permutations that keep every polynomial relation among the `u i` and `t`. They are finitely many and closed under
products, and so form a group. -/
def galois (w : ℕ) (u : ι → k⟦X⟧) : Subgroup (Equiv.Perm ι) :=
  subgroupOfIdempotent {σ | ∀ f ∈ forms k ι w, f u = 0 → f (u ∘ σ) = 0} ⟨1, fun _ _ h => h⟩ <| Set.Subset.antisymm
    (Set.mul_subset_iff.2 fun _ hσ τ hτ f hf h => hσ _ (rename_mem_forms hf τ) (hτ f hf h))
    (Set.subset_mul_left _ fun _ _ h => h)

instance : Fintype (galois w u) := Fintype.ofFinite _

theorem conjugate_eq (σ : galois w u) (hf : f ∈ forms k ι w) (hg : g ∈ forms k ι w) (h : f u = g u) :
    f (u ∘ σ.val) = g (u ∘ σ.val) :=
  sub_eq_zero.1 (σ.2 (f - g) (sub_mem hf hg) (sub_eq_zero.2 h))

theorem conjugate_eq_zero (σ : galois w u) (hf : f ∈ forms k ι w) : f (u ∘ σ.val) = 0 ↔ f u = 0 :=
  ⟨fun h => by simpa [Function.comp_def] using σ⁻¹.2 _ (rename_mem_forms hf σ.val) h, σ.2 f hf⟩

/-! ## The action on quotients of forms -/

/-- `a` is a quotient of two forms in the `u i`, and `σ` turns that quotient into `b`. -/
def Sends (σ : galois w u) (a b : k⟦X⟧) : Prop :=
  ∃ f ∈ forms k ι w, ∃ g ∈ forms k ι w, g u ≠ 0 ∧ f u = a * g u ∧ f (u ∘ σ.val) = b * g (u ∘ σ.val)

namespace Sends

variable {σ : galois w u} {a b a' b' : k⟦X⟧}

theorem of_hasWeight (h : HasWeight w m a) : Sends σ a a :=
  ⟨fun _ => a, ⟨m, .const h⟩, 1, one_mem _, one_ne_zero, by simp, by simp⟩

theorem of_mul_eq_one {i : ι} (ha : a * u i = 1) (hb : b * u (σ.val i) = 1) : Sends σ a b :=
  ⟨1, one_mem _, _, var_mem_forms i, right_ne_zero_of_mul_eq_one ha, ha.symm, hb.symm⟩

theorem add (h : Sends σ a b) (h' : Sends σ a' b') : Sends σ (a + a') (b + b') := by
  obtain ⟨⟨f, hf, g, hg, ne, ha, hb⟩, f', hf', g', hg', ne', ha', hb'⟩ := h, h'
  refine ⟨f * g' + f' * g, add_mem (mul_mem hf hg') (mul_mem hf' hg), g * g', mul_mem hg hg',
    mul_ne_zero ne ne', ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.mul_apply, ha, hb, ha', hb'] <;> ring

theorem mul (h : Sends σ a b) (h' : Sends σ a' b') : Sends σ (a * a') (b * b') := by
  obtain ⟨⟨f, hf, g, hg, ne, ha, hb⟩, f', hf', g', hg', ne', ha', hb'⟩ := h, h'
  refine ⟨f * f', mul_mem hf hf', g * g', mul_mem hg hg', mul_ne_zero ne ne', ?_, ?_⟩ <;>
    simp only [Pi.mul_apply, ha, hb, ha', hb'] <;> ring

theorem pow (h : Sends σ a b) (n : ℕ) : Sends σ (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using of_hasWeight (σ := σ) (m := 0) .one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem unique (h : Sends σ a b) (h' : Sends σ a b') : b = b' := by
  obtain ⟨f, hf, g, hg, ne, ha, hb⟩ := h.add (h'.mul (of_hasWeight (m := 0) HasWeight.one.neg))
  rw [(conjugate_eq_zero σ hf).2 (by rw [ha]; ring)] at hb
  linear_combination (mul_eq_zero.1 hb.symm).resolve_right (mt (conjugate_eq_zero σ hg).1 ne)

end Sends

/-! ## Invariant forms -/

/-- The series `u i` are distinct, and their power sum of degree `e` is a polynomial in `t` of weight at most `e`. -/
structure AreBranches (w : ℕ) (u : ι → k⟦X⟧) : Prop where
  distinct : Function.Injective u
  powerSum : ∀ e, HasWeight w e (∑ i, u i ^ e)

namespace AreBranches

variable (hu : AreBranches w u)
include hu

/-- The sum of a form over all ways of substituting branches for its variables is a polynomial in the power sums. -/
theorem hasWeight_sum [DecidableEq ι] (hf : IsForm w m f) : HasWeight w m (∑ γ : ι → ι, f (u ∘ γ)) := by
  suffices ∀ e : ι → ℕ, HasWeight w (m + ∑ i, e i) (∑ γ : ι → ι, (∏ i, u (γ i) ^ e i) * f (u ∘ γ)) by simpa using this 0
  induction hf with
  | const hc =>
    intro e
    have product := (HasWeight.prod univ fun i => hu.powerSum (e i)).mul hc
    rwa [prod_univ_sum, Fintype.piFinset_univ, sum_mul, add_comm] at product
  | add _ _ h h' => exact fun e => by simpa only [mul_add, sum_add_distrib] using (h e).add (h' e)
  | var_mul i _ h =>
    intro e
    convert h fun i' => e i' + if i' = i then 1 else 0 using 1
    · simp [sum_add_distrib]; omega
    · simp only [pow_add, prod_mul_distrib, mul_assoc]
      simp

/-- A substitution that is not in the Galois group makes some nonzero form vanish. -/
theorem exists_form_vanishing {γ : ι → ι} (outside : ∀ σ : galois w u, γ ≠ σ.val) :
    ∃ f ∈ forms k ι w, f u ≠ 0 ∧ f (u ∘ γ) = 0 := by
  by_contra! none
  have injective : Function.Injective γ := fun i i' h => by
    by_contra ne
    exact none _ (sub_mem (var_mem_forms i) (var_mem_forms i')) (sub_ne_zero.2 (hu.distinct.ne ne)) (by simp [h])
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm ι, σ = γ := ⟨.ofBijective γ (Finite.injective_iff_bijective.1 injective), rfl⟩
  refine outside ⟨σ, (galois w u).inv_mem_iff.1 fun f hf relation => ?_⟩ rfl
  by_contra ne
  exact none _ (rename_mem_forms hf ⇑σ⁻¹) ne (by simpa [Function.comp_def] using relation)

/-- Some multiple of a nonzero form has a nonzero sum, by Dedekind's independence of characters. -/
theorem exists_sum_ne_zero [DecidableEq ι] (nonzero : f u ≠ 0) :
    ∃ g ∈ forms k ι w, ∑ γ : ι → ι, f (u ∘ γ) * g (u ∘ γ) ≠ 0 := by
  by_contra! none
  let character (γ : ι → ι) : forms k ι w →* k⟦X⟧ := ⟨⟨fun g => g.val (u ∘ γ), rfl⟩, fun _ _ => rfl⟩
  have independent := (linearIndependent_monoidHom _ _).comp character fun γ δ same =>
    funext fun i => hu.distinct (DFunLike.congr_fun same ⟨_, var_mem_forms i⟩)
  exact nonzero <| Fintype.linearIndependent_iff.1 independent (fun γ => f (u ∘ γ))
    (funext fun g => by simpa [character] using none g g.2) id

/-- **Invariant forms are rational functions of `t`**, with one common denominator, and the weight bounds the numerator. -/
theorem exists_denominator : ∃ D ≠ 0, ∃ c, ∀ m f, IsForm w m f → (∀ σ : galois w u, f (u ∘ σ.val) = f u) →
    HasWeight w (c + m) (D * f u) := by
  classical
  choose e he nonzero vanishes using fun γ : {γ : ι → ι // ∀ σ : galois w u, γ ≠ σ.val} => hu.exists_form_vanishing γ.2
  obtain ⟨g, hg, sum⟩ := hu.exists_sum_ne_zero (f := ∏ γ, e γ)
    (by rw [Finset.prod_apply]; exact prod_ne_zero_iff.2 fun γ _ => nonzero γ)
  obtain ⟨c, hc⟩ : (∏ γ, e γ) * g ∈ forms k ι w := mul_mem (prod_mem fun γ _ => he γ) hg
  refine ⟨_, sum, c, fun m f hf invariant => ?_⟩
  convert hu.hasWeight_sum (hc.mul hf) using 1
  rw [sum_mul]
  refine sum_congr rfl fun γ _ => ?_
  by_cases h : ∃ σ : galois w u, γ = σ.val
  · obtain ⟨σ, rfl⟩ := h
    rw [invariant, Pi.mul_apply]
  · have : (∏ δ, e δ) (u ∘ γ) = 0 := by
      rw [Finset.prod_apply]
      exact prod_eq_zero (mem_univ _) (vanishes ⟨γ, not_exists.1 h⟩)
    simp only [Pi.mul_apply, this, zero_mul]

/-- **An invariant form is a polynomial in `t`**, and its weight bounds the degree. The reason is that all its powers have
one denominator. -/
theorem hasWeight_of_invariant (hf : IsForm w m f) (invariant : ∀ σ : galois w u, f (u ∘ σ.val) = f u) :
    HasWeight w m (f u) := by
  obtain ⟨D, hD, c, rational⟩ := hu.exists_denominator
  choose p degree power using fun N => rational _ _ (hf.pow N) fun σ => by rw [invariant]
  have nonzero : p 0 ≠ 0 := fun h => hD (by simpa [h] using power 0)
  -- In lowest terms `f = b / a`, and every power of `a` divides the same polynomial.
  obtain ⟨b, a, g, coprime, hb, ha⟩ := UniqueFactorizationMonoid.exists_reduced_factors' (p 1) (p 0) nonzero
  have hg : g ≠ 0 := left_ne_zero_of_mul (ha ▸ nonzero)
  have quotient : (a : k⟦X⟧) * f u = b := mul_left_cancel₀ (mt (Polynomial.coe_eq_zero_iff).1 hg) <| by
    rw [← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ha, hb, ← power, ← power, pow_zero, pow_one, mul_one]
  have divides (N : ℕ) : a ^ N ∣ p 0 := (coprime.symm.pow (m := N) (n := N)).dvd_of_dvd_mul_right
    ⟨p N, Polynomial.coe_injective k (by
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, ← power, ← quotient]
      ring)⟩
  have constant : a.natDegree = 0 := by
    have := Polynomial.natDegree_le_of_dvd (divides ((p 0).natDegree + 1)) nonzero
    rw [Polynomial.natDegree_pow] at this
    nlinarith
  obtain ⟨a', inverse⟩ := (Polynomial.isUnit_iff_degree_eq_zero.2 <| by
    rw [Polynomial.degree_eq_natDegree (right_ne_zero_of_mul (ha ▸ nonzero)), constant, Nat.cast_zero]).exists_left_inv
  have polynomial : f u = (a' * b : Polynomial k) := by
    rw [Polynomial.coe_mul, ← quotient, ← mul_assoc, ← Polynomial.coe_mul, inverse, Polynomial.coe_one, one_mul]
  generalize a' * b = q at polynomial
  refine ⟨q, ?_, polynomial⟩
  obtain rfl | hq := eq_or_ne q 0
  · simp
  -- A high power makes the denominator negligible.
  have bound := degree (c + 1)
  rw [show p (c + 1) = p 0 * q ^ (c + 1) from Polynomial.coe_injective k (by
      simp only [Polynomial.coe_mul, Polynomial.coe_pow, ← power, ← polynomial, pow_zero, mul_one]),
    Polynomial.natDegree_mul nonzero (pow_ne_zero _ hq), Polynomial.natDegree_pow] at bound
  by_contra! more
  nlinarith [Nat.mul_le_mul_right (c + 1) (Nat.succ_le_of_lt more), Nat.zero_le (w * (p 0).natDegree)]

/-- **A nonzero form has few zeros.** If it has weight `m` and vanishes to order `z σ` at each point `σ`, then the mean of
the orders is at most `m / w`. -/
theorem zeros_le (hf : IsForm w m f) (nonzero : f u ≠ 0) (z : galois w u → ℕ) (vanishes : ∀ σ, t ^ z σ ∣ f (u ∘ σ.val)) :
    w * ∑ σ, z σ ≤ m * Fintype.card (galois w u) := by
  let norm (y : ι → k⟦X⟧) := ∏ σ : galois w u, f (y ∘ σ.val)
  have weight : IsForm w (m * Fintype.card (galois w u)) norm := .prod univ fun σ : galois w u => hf.rename σ.val
  have invariant (τ : galois w u) : norm (u ∘ τ.val) = norm u :=
    Equiv.prod_comp (Equiv.mulLeft τ) fun σ : galois w u => f (u ∘ σ.val)
  have ne : norm u ≠ 0 := prod_ne_zero_iff.2 fun σ _ => mt (conjugate_eq_zero σ ⟨m, hf⟩).1 nonzero
  have order : t ^ ∑ σ, z σ ∣ norm u := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun σ _ => vanishes σ
  exact (hu.hasWeight_of_invariant weight invariant).order_le ne order

/-- No form is equal to `1 / (1 + t)`, since it would be invariant, and that function is not a polynomial. -/
theorem one_add_t_mul_ne_one (hf : f ∈ forms k ι w) : (1 + t) * f u ≠ 1 := by
  intro inverse
  obtain ⟨m, hm⟩ := id hf
  have invariant (σ : galois w u) : f (u ∘ σ.val) = f u := by
    have : (1 + t) * f (u ∘ σ.val) = 1 := conjugate_eq σ (f := (fun _ => 1 + t) * f) (g := 1)
      (mul_mem ⟨w, .const (HasWeight.one.add .var)⟩ hf) (one_mem _) inverse
    linear_combination f u * this - f (u ∘ σ.val) * inverse
  obtain ⟨p, -, hp⟩ := hu.hasWeight_of_invariant hm invariant
  have divides : Polynomial.X + Polynomial.C 1 ∣ (1 : Polynomial k) := ⟨p, Polynomial.coe_injective k (by
    rw [Polynomial.coe_mul, ← hp]
    simp [add_comm _ (1 : k⟦X⟧), inverse])⟩
  have := Polynomial.natDegree_le_of_dvd divides one_ne_zero
  rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_one] at this
  omega

end AreBranches

end DeterminantPCP.Curve
