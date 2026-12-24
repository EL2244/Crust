import DegreeFalls.Curve.Functionals
import DegreeFalls.Curve.Products
import DegreeFalls.Regularity.Derivative

/-!
# From interpolation to regular linear forms (Section 6.3, Steps 2 and 3)

In each degree, a functional annihilates the products `xₚ yₚ`, `xₚ zₚ` and `yₚ zₚ` of some points exactly if its
polynomial vanishes on the loci of these points. Multiplying by the linear form of a new point is dual to substituting
its value for one variable. So if polynomials can be extended from this value, then the linear form is regular modulo
the products.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset Λ

variable {K V : Type} [Field K] {size k d e : Colour → ℕ} {P : Finset K} {p : K} {S : Finset Colour}

/-- The three linear forms `xₚ`, `yₚ` and `zₚ` of a point `p` of the curve. -/
def formAt (size k : Colour → ℕ) (p : K) (χ : Colour) : Λ K (Coloured size) := linearForm size χ (phi k χ p)

/-- The degrees in the three colours that occur up to the bidegree `(a, b)`. -/
def colourDegreesUpTo (a b : ℕ) : Set (Colour → ℕ) := {d | d .x + d .z ≤ a ∧ d .y + d .z ≤ b}

private theorem mem_colourDegreesUpTo {a b : ℕ} {s : Finset (Coloured size)} {χ : Colour}
    (h : degree (fun v : Coloured size => v.1.bidegree) s + χ.bidegree ∈ Set.Iic (a, b)) :
    degree colourDegree s + Pi.single χ 1 ∈ colourDegreesUpTo a b := by
  let total : (Colour → ℕ) →+ ℕ × ℕ :=
    { toFun d := (d .x + d .z, d .y + d .z)
      map_zero' := rfl
      map_add' _ _ := Prod.ext (add_add_add_comm ..) (add_add_add_comm ..) }
  have unit (χ : Colour) : total (Pi.single χ 1) = χ.bidegree := by cases χ <;> rfl
  change total _ ∈ Set.Iic (a, b)
  simpa only [degree, map_add, map_sum, colourDegree, unit] using h

/-! ## Dividing a functional by a linear form -/

/-- The largest ideal on which a functional vanishes. -/
private def annihilated (φ : Λ K V →ₗ[K] K) : Ideal (Λ K V) where
  carrier := {g | ∀ u, φ (u * g) = 0}
  zero_mem' u := by rw [mul_zero, map_zero]
  add_mem' hg hg' u := by rw [mul_add, map_add, hg, hg', add_zero]
  smul_mem' c g hg u := by rw [smul_eq_mul, ← mul_assoc, hg]

/-- If the polynomial of a functional vanishes on the loci of `P` and whenever a variable of a colour in `S` is at `p`,
then in its degree the functional annihilates the products of `P` and these linear forms of `p`. -/
private theorem le_annihilated [Infinite K] {φ : Λ K (Coloured size) →ₗ[K] K}
    (onLoci : ∀ η : Coloured d → K, η ∈ loci k Sigma.fst P → φ (productAt size η) = 0)
    (atPoint : ∀ (η : Coloured d → K) v, v.1 ∈ S → η v = phi k v.1 p → φ (productAt size η) = 0) :
    pairIdeal (formAt size k) P ⊔ idealOf (formAt size k p) S ≤ annihilated (φ ∘ₗ component colourDegree {d}) := by
  have absent {χ : Colour} (q : K) (zero : d χ = 0) :
      formAt size k q χ ∈ annihilated (φ ∘ₗ component colourDegree {d}) := fun u => by
    rw [LinearMap.comp_apply, formAt, component_mul (linearForm_mem_colour χ _), component_shift_eq_zero zero, zero_mul,
      map_zero]
  refine sup_le (pairIdeal_le fun q hq χ χ' ne => ?_) (idealOf_le.2 fun χ hχ => ?_)
  · obtain zero | pos := (d χ).eq_zero_or_pos
    · exact Ideal.mul_mem_right _ _ (absent q zero)
    obtain zero | pos' := (d χ').eq_zero_or_pos
    · exact Ideal.mul_mem_left _ _ (absent q zero)
    have := apply_component_eq_zero (φ := φ) (d := d) {⟨χ, 0, pos⟩, ⟨χ', 0, pos'⟩} (fun v => phi k v.1 q)
      fun η h => onLoci η ⟨⟨χ, 0, pos⟩, ⟨χ', 0, pos'⟩, ne, q, hq, h _ (by simp), h _ (by simp)⟩
    rwa [prod_pair fun h => ne (congrArg Sigma.fst h)] at this
  · obtain zero | pos := (d χ).eq_zero_or_pos
    · exact absent p zero
    have := apply_component_eq_zero (φ := φ) (d := d) {⟨χ, 0, pos⟩} (fun v => phi k v.1 p)
      fun η h => atPoint η ⟨χ, 0, pos⟩ hχ (h _ (mem_singleton_self _))
    rwa [prod_singleton] at this

variable [CharP K 2]

/-- Before any products are imposed, a functional that annihilates a linear form can be divided by it. The quotient
still annihilates the same linear forms of the other colours. -/
private theorem exists_divided {χ₀ : Colour} (pos : 0 < size χ₀) (ψ : Λ K (Coloured size) →ₗ[K] K) :
    ∃ φ : Λ K (Coloured size) →ₗ[K] K, ∀ χ t, linearForm size χ t ∈ annihilated ψ →
      ∀ u, φ (u * linearForm size χ t) = if χ = χ₀ then ψ u else 0 := by
  refine ⟨ψ ∘ₗ (pderiv (⟨χ₀, 0, pos⟩ : Coloured size)).toLinearMap, fun χ t mem u => ?_⟩
  have derivative : pderiv (⟨χ₀, 0, pos⟩ : Coloured size) (linearForm size χ t) = if χ = χ₀ then 1 else 0 := by
    simp only [linearForm, map_sum, Derivation.map_smul, pderiv_var]
    rcases eq_or_ne χ χ₀ with rfl | ne
    · simp
    · simp [ne, ne.symm]
  rw [LinearMap.comp_apply, Derivation.coeFn_coe, pderiv_mul, map_add, mem, zero_add, derivative]
  split_ifs <;> simp

variable [Infinite K]

/-- The interpolation problem in the degree `d`, in terms of functionals. A functional that annihilates the products and
a linear form of `p` can be divided by this form, so that the quotient still annihilates the products. -/
private theorem ExtendsFrom.functional {v₀ : Coloured d}
    (ordered : ExtendsFrom (loci k Sigma.fst P) (e ·.1) v₀ (phi k v₀.1 p)) (first : v₀.2.val = 0) (hS : v₀.1 ∉ S)
    (new : ∀ q ∈ P, ∀ χ, phi k χ q ≠ phi k χ p) (sizes : ∀ χ, e χ + d χ + (if χ ∈ S then 1 else 0) = size χ)
    {ψ : Λ K (Coloured size) →ₗ[K] K} (pairs : pairIdeal (formAt size k) P ≤ annihilated ψ)
    (linear : ∀ χ ∈ insert v₀.1 S, formAt size k p χ ∈ annihilated ψ) :
    ∃ φ, pairIdeal (formAt size k) P ⊔ idealOf (formAt size k p) S ≤ annihilated φ ∧
      ∀ u, φ (u * formAt size k p v₀.1) = ψ (component colourDegree (shift {d} (Pi.single v₀.1 1)) u) := by
  obtain ⟨Z, mem_Z, sizes⟩ : ∃ Z : Colour → Finset K, (∀ χ t, t ∈ Z χ ↔ χ ∈ S ∧ t = phi k χ p) ∧
      ∀ χ, e χ + d χ + #(Z χ) = size χ := by
    refine ⟨fun χ => if χ ∈ S then {phi k χ p} else ∅, fun χ t => ?_, fun χ => sizes χ ▸ ?_⟩ <;>
      by_cases h : χ ∈ S <;> simp [h]
  have pos (v : Coloured d) : 0 < size v.1 := by have := sizes v.1; have := v.2.pos; omega
  have single (η : Coloured d → K) (v : Coloured d) :
      productAt size η = (∏ v' ∈ univ.erase v, linearForm size v'.1 (η v')) * linearForm size v.1 (η v) :=
    (prod_erase_mul _ _ (mem_univ v)).symm
  -- Divide without regard to the products, and take the polynomial `Φ` of the quotient.
  obtain ⟨φ₀, hφ₀⟩ := exists_divided (pos v₀) ψ
  have quotient (u) : φ₀ (u * linearForm size v₀.1 (phi k v₀.1 p)) = ψ u :=
    (hφ₀ _ _ (linear _ (mem_insert_self _ _)) u).trans (ite_eq_left rfl)
  obtain ⟨Φ, deg, hΦ⟩ := exists_polynomial φ₀ d
  have alternating (η : Coloured d → K) (h : vandermonde Z η = 0) : MvPolynomial.eval η Φ = 0 := by
    obtain ⟨⟨χ, i⟩, ⟨j, ne, same⟩ | ⟨t, ht, value : _ = t⟩⟩ := vandermonde_eq_zero.1 h
    · rw [hΦ, single η ⟨χ, i⟩, ← prod_erase_mul _ _ (show ⟨χ, j⟩ ∈ univ.erase (⟨χ, i⟩ : Coloured d) by simpa using ne),
        mul_assoc, same, linearForm_mul_self, mul_zero, map_zero]
    · obtain ⟨hχ, rfl⟩ := (mem_Z _ _).1 ht
      rw [hΦ, single η ⟨χ, i⟩, value, hφ₀ _ _ (linear χ (mem_insert_of_mem hχ)), ite_eq_right (ne_of_mem_of_not_mem hχ hS)]
  have vanishes : ∀ η ∈ loci k Sigma.fst P, η v₀ = phi k v₀.1 p → MvPolynomial.eval η Φ = 0 := by
    rintro η ⟨v, v', ne, q, hq, hv, hv'⟩ h₀
    have others : {v, v'} ⊆ univ.erase v₀ := by have := new q hq v₀.1; grind
    obtain ⟨c, hc⟩ := prod_dvd_prod_of_subset _ _ (fun v => linearForm size v.1 (η v)) others
    rw [hΦ, single η v₀, h₀, quotient, hc, prod_pair fun h => ne (congrArg Sigma.fst h), hv, hv', mul_comm]
    exact pairs (mul_mem_pairIdeal hq ne) c
  -- Correct the polynomial outside the hyperplane, and go back to a functional.
  obtain ⟨G, degG, atPoint, onLoci, agrees⟩ := ordered.alternating (Z := Z) (Φ := Φ) first
    ⟨fun h => hS ((mem_Z _ _).1 h).1, fun q hq χ h => new q hq χ ((mem_Z _ _).1 h).2⟩ (fun q hq => new q hq _)
    (fun v => sizes v.1 ▸ Nat.lt_of_le_sub_one (pos v) (deg v)) (fun σ η => by rw [hΦ, hΦ, productAt_permute])
    alternating vanishes
  obtain ⟨φ, hφ⟩ := exists_functional (size := size) fun v => (degG v).trans_eq (sizes v.1)
  refine ⟨φ ∘ₗ component colourDegree {d}, le_annihilated (fun η h => (hφ η).trans (onLoci η h))
    fun η v hv h => (hφ η).trans (atPoint η v ((mem_Z _ _).2 ⟨hv, h⟩)), fun u => ?_⟩
  have same := apply_component_eq_zero (φ := φ - φ₀) {v₀} (fun _ => phi k v₀.1 p)
    (fun η h => by rw [LinearMap.sub_apply, hφ, agrees η (h _ (mem_singleton_self _)), hΦ, sub_self]) u
  rw [prod_singleton, LinearMap.sub_apply, sub_eq_zero] at same
  rw [← quotient, ← component_mul (linearForm_mem_colour _ _)]
  exact same

/-! ## Regularity -/

/-- **Interpolation gives regular linear forms.** Suppose that in each degree up to `(a, b)` the polynomials that vanish
on the loci of `P` can be extended from the values of a new point `p`. Then the three linear forms of `p` are regular
modulo the products of `P`. -/
theorem regular_formAt {a b : ℕ} (new : ∀ q ∈ P, ∀ χ, phi k χ q ≠ phi k χ p)
    (room : ∀ d ∈ colourDegreesUpTo a b, ∀ χ, d χ < size χ)
    (interpolation : ∀ d ∈ colourDegreesUpTo a b, ∀ e : Colour → ℕ, (∀ χ, size χ ≤ e χ + d χ + 1) →
      ∀ v₀ : Coloured d, ExtendsFrom (loci k Sigma.fst P) (e ·.1) v₀ (phi k v₀.1 p)) :
    Regular (fun v => v.1.bidegree) Colour.bidegree (Set.Iic (a, b)) (pairIdeal (formAt size k) P) (formAt size k p)
      univ := by
  have graded := graded_pairIdeal (ℓ := formAt size k)
    (fun q χ => linearForm_mem_forms Colour.bidegree χ (phi k χ q)) (by decide) P p
  induction (univ : Finset Colour) using Finset.induction_on with
  | empty => exact regular_empty
  | insert χ₀ S hS ih =>
    refine (regular_insert graded (isLowerSet_Iic (a, b)) hS).2 ⟨ih, fun u hu mem => ?_⟩
    -- We show that every functional `ψ` that annihilates the larger ideal annihilates `u`.
    rw [sup_assoc, ← idealOf_insert, ← Submodule.restrictScalars_mem K]
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ u).1 fun ψ zero => ?_
    have larger : pairIdeal (formAt size k) P ⊔ idealOf (formAt size k p) (insert χ₀ S) ≤ annihilated ψ :=
      fun g hg c => (Submodule.mem_dualAnnihilator ψ).1 zero _ (Ideal.mul_mem_left _ c hg)
    obtain ⟨A, sub, split⟩ := exists_sum_components (k := K) (colourDegree (size := size))
      (fun χ : Colour => Pi.single χ 1) univ (colourDegreesUpTo a b)
    replace hu : u ∈ piece K colourDegree (shift (colourDegreesUpTo a b) (Pi.single χ₀ 1)) := by
      refine supported_mono (fun s hs => ?_) hu
      exact mem_colourDegreesUpTo (s := s) (χ := χ₀) hs
    rw [← split χ₀ (mem_univ χ₀) u hu, map_sum]
    refine sum_eq_zero fun d hd => ?_
    obtain absent | pos := (d χ₀).eq_zero_or_pos
    · rw [component_shift_eq_zero absent, map_zero]
    -- In each degree, the quotient of `ψ` by the linear form annihilates the product of `u` with this form.
    let e (χ : Colour) := size χ - d χ - if χ ∈ S then 1 else 0
    have ordered := interpolation d (sub d hd) e (fun χ => by simp only [e]; split_ifs <;> omega) ⟨χ₀, 0, pos⟩
    obtain ⟨φ, annihilates, divides⟩ := ordered.functional rfl hS new
      (fun χ => by have := room d (sub d hd) χ; simp only [e]; split_ifs <;> omega)
      (le_sup_left.trans larger) (idealOf_le.1 (le_sup_right.trans larger))
    simpa only [one_mul, divides] using annihilates mem 1

end
end DegreeFalls.Curve
