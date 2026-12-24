import DegreeFalls.Curve.Maps
import DegreeFalls.Regularity.Minors
import Shared.Algebra.MvPolynomial.SchwartzZippel

/-!
# From regular linear forms to regular products (Section 6.3, Steps 1 and 2)

Each point `p` has three linear forms `xₚ`, `yₚ` and `zₚ`, of the bidegrees `(1, 0)`, `(0, 1)` and `(1, 1)`. Suppose
that these are regular modulo the products `xy`, `xz` and `yz` of the earlier points. Then the quotient by those
products is free over the exterior algebra on `xₚ, yₚ, zₚ`, and the products of `p` leave `1, xₚ, yₚ, zₚ` of its eight
monomials. So each point divides the Hilbert series by `1 + xy`, as one regular bilinear form would.

As `ζ` tends to `0`, each product is a limit of multiples of the form `xₚ yₚ + ζ zₚ`. So for some `ζ` the quotient by
these forms is no larger, and they are regular.
-/

namespace DegreeFalls.Curve
noncomputable section
open Finset Λ

variable {K V ι : Type} [Field K]

/-- The bidegree of a linear form of each colour. -/
def Colour.bidegree : Colour → ℕ × ℕ
  | .x => (1, 0)
  | .y => (0, 1)
  | .z => (1, 1)

theorem Colour.univ_eq : (univ : Finset Colour) = insert .x (insert .y (insert .z ∅)) := by decide

theorem Colour.sum_univ (f : Colour → ℕ) : ∑ χ, f χ = f .x + (f .y + f .z) := by simp [Colour.univ_eq]

/-- The ideal of the products `xₚ yₚ`, `xₚ zₚ` and `yₚ zₚ` for the points `p ∈ P`, whose linear forms are `ℓ p`. -/
def pairIdeal (ℓ : ι → Colour → Λ K V) (P : Finset ι) : Ideal (Λ K V) :=
  Ideal.span {g | ∃ p ∈ P, ∃ χ χ', χ ≠ χ' ∧ g = ℓ p χ * ℓ p χ'}

variable {ℓ : ι → Colour → Λ K V} {P : Finset ι} {p : ι}

theorem mul_mem_pairIdeal (hp : p ∈ P) {χ χ' : Colour} (ne : χ ≠ χ') : ℓ p χ * ℓ p χ' ∈ pairIdeal ℓ P :=
  Ideal.subset_span ⟨p, hp, χ, χ', ne, rfl⟩

theorem pairIdeal_le {I : Ideal (Λ K V)} (h : ∀ p ∈ P, ∀ χ χ', χ ≠ χ' → ℓ p χ * ℓ p χ' ∈ I) : pairIdeal ℓ P ≤ I :=
  Ideal.span_le.2 (by rintro _ ⟨p, hp, χ, χ', ne, rfl⟩; exact h p hp χ χ' ne)

theorem graded_pairIdeal {G : Type} [AddCommMonoid G] [DecidableEq G] {w : V → G} {δ : Colour → G}
    (hℓ : ∀ p χ, ℓ p χ ∈ forms K w (δ χ)) (hδ : ∀ χ, δ χ ≠ 0) (P : Finset ι) (p : ι) :
    Graded w δ (pairIdeal ℓ P) (ℓ p) := by
  refine ⟨Ideal.homogeneous_span _ _ ?_, hℓ p, hδ⟩
  rintro _ ⟨q, -, χ, χ', -, rfl⟩
  exact ⟨_, mul_mem_forms (hℓ q χ) (hℓ q χ')⟩

variable {w : V → ℕ × ℕ} {T T' : Set (ℕ × ℕ)}

theorem graded_products (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) (ζ : K) :
    Graded w (fun _ => (1, 1)) ⊥ fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z where
  ideal := .bot _
  form p := add_mem (mul_mem_forms (hℓ p .x) (hℓ p .y) :) (Submodule.smul_mem _ ζ (hℓ p .z))
  ne_zero _ := by decide

/-! ## The deformation -/

/-- The three products of each point, named by the colour that they omit, with `ζ zₚ` added to `xₚ yₚ`. -/
private def deformed (ℓ : ι → Colour → Λ K V) (ζ : K) : ι × Colour → Λ K V
  | (p, .x) => ℓ p .y * ℓ p .z
  | (p, .y) => ℓ p .x * ℓ p .z
  | (p, .z) => ℓ p .x * ℓ p .y + ζ • ℓ p .z

private theorem exists_graded_deformed (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) :
    ∃ δ, ∀ ζ : K, Graded w δ ⊥ (deformed ℓ ζ) := by
  have each (g : ι × Colour) : ∃ e : ℕ × ℕ, e ≠ 0 ∧ ∀ ζ : K, deformed ℓ ζ g ∈ forms K w e := by
    obtain ⟨p, χ⟩ := g
    cases χ <;> dsimp only [deformed]
    · exact ⟨Colour.y.bidegree + Colour.z.bidegree, by decide, fun _ => mul_mem_forms (hℓ p .y) (hℓ p .z)⟩
    · exact ⟨Colour.x.bidegree + Colour.z.bidegree, by decide, fun _ => mul_mem_forms (hℓ p .x) (hℓ p .z)⟩
    · exact ⟨(1, 1), by decide, fun ζ => (graded_products hℓ ζ).form p⟩
  choose δ nonzero form using each
  exact ⟨δ, fun ζ => ⟨.bot _, fun g => form g ζ, nonzero⟩⟩

private theorem isPolynomialIn_deformed (g : ι × Colour) :
    IsPolynomialIn (k := K) (σ := Unit) id (fun ζ => deformed ℓ (ζ ()) g) 1 := by
  obtain ⟨p, χ⟩ := g
  cases χ <;> dsimp only [deformed]
  exacts [.const _, .const _, .add (.const _) (.smul (HasDegreeLEIn.coord ()) _)]

private theorem pairIdeal_le_deformed : pairIdeal ℓ P ≤ idealOf (deformed ℓ 0) (P ×ˢ univ) := by
  refine pairIdeal_le fun p hp χ χ' ne => ?_
  have mem (χ : Colour) : deformed ℓ 0 (p, χ) ∈ idealOf (deformed ℓ 0) (P ×ˢ univ) :=
    mem_idealOf (mem_product.2 ⟨hp, mem_univ χ⟩)
  generalize idealOf (deformed ℓ 0) (P ×ˢ univ) = J at mem ⊢
  have xy : ℓ p .x * ℓ p .y ∈ J := by simpa only [deformed, zero_smul, add_zero] using mem .z
  have xz : ℓ p .x * ℓ p .z ∈ J := mem .y
  have yz : ℓ p .y * ℓ p .z ∈ J := mem .x
  have swap {u v : Λ K V} (h : u * v ∈ J) : v * u ∈ J := by rwa [mul_comm]
  cases χ <;> cases χ'
  exacts [absurd rfl ne, xy, xz, swap xy, absurd rfl ne, yz, swap xz, swap yz, absurd rfl ne]

/-- For `ζ ≠ 0`, the products `xₚ zₚ` and `yₚ zₚ` are multiples of `xₚ yₚ + ζ zₚ`. -/
private theorem idealOf_deformed_le {ζ : K} (nonzero : ζ ≠ 0) (square : ∀ p χ, ℓ p χ * ℓ p χ = 0) :
    idealOf (deformed ℓ ζ) (P ×ˢ univ) ≤ idealOf (fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) P := by
  refine idealOf_le.2 fun ⟨p, χ⟩ mem => ?_
  have xy : ℓ p .x * ℓ p .y + ζ • ℓ p .z ∈ idealOf (fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) P :=
    mem_idealOf (f := fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) (i := p) (mem_product.1 mem).1
  generalize idealOf (fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) P = J at xy ⊢
  have times_z (χ χ' : Colour) (h : ℓ p χ * ℓ p χ' + ζ • ℓ p .z ∈ J) : ℓ p χ * ℓ p .z ∈ J := by
    have := Submodule.smul_of_tower_mem J ζ⁻¹ (J.mul_mem_left (ℓ p χ) h)
    rwa [mul_add, ← mul_assoc, square, zero_mul, zero_add, mul_smul_comm, inv_smul_smul₀ nonzero] at this
  cases χ <;> dsimp only [deformed]
  exacts [times_z .y .x (by rwa [mul_comm]), times_z .x .y xy, xy]

/-! ## The count -/

variable [Fintype V] [CharP K 2]

/-- Each point divides the Hilbert series by `1 + xy`. -/
theorem hilbert_pairIdeal_insert [DecidableEq ι] (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) (hT : IsLowerSet T)
    (reg : Regular w Colour.bidegree T (pairIdeal ℓ P) (ℓ p) univ) (sub : T' ⊆ T) :
    hilbert w (pairIdeal ℓ (insert p P)) T' + hilbert w (pairIdeal ℓ (insert p P)) (shift T' (1, 1)) ≤
      hilbert w (pairIdeal ℓ P) T' := by
  have graded := fun P => graded_pairIdeal hℓ (by decide) P p
  -- In terms of the series `H` of the quotient by the linear forms, the old series is `(1 + x) (1 + y) (1 + xy) H`,
  rw [reg.hilbert_eq (graded P) hT sub]
  -- and the new one is at most `(1 + x + y + xy) H`.
  have new (S : Finset Colour) (T : Set (ℕ × ℕ)) : hilbert w (pairIdeal ℓ (insert p P)) T ≤
      hilbert w (pairIdeal ℓ (insert p P) ⊔ idealOf (ℓ p) S) T +
        ∑ χ ∈ S, hilbert w (pairIdeal ℓ P ⊔ idealOf (ℓ p) univ) (shift T χ.bidegree) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert χ S hχ ih =>
      rw [sum_insert hχ, idealOf_insert, ← sup_assoc, ← add_assoc]
      refine ih.trans (Nat.add_le_add_right (hilbert_le_add ((graded _).sup_idealOf S).ideal (hℓ p χ) ?_ T) _)
      refine sup_le (pairIdeal_le fun q hq _ _ ne => ?_) (idealOf_le.2 fun χ' _ => ?_)
      · exact Ideal.le_colon (Ideal.mem_sup_left (mul_mem_pairIdeal (mem_insert_of_mem hq) ne))
      · refine Submodule.mem_colon_singleton.2 (Ideal.mem_sup_left (show ℓ p χ' * ℓ p χ ∈ _ from ?_))
        rcases eq_or_ne χ' χ with rfl | ne
        · rw [(graded P).mul_self]
          exact zero_mem _
        · exact mul_mem_pairIdeal (mem_insert_self p P) ne
  have grows : pairIdeal ℓ P ≤ pairIdeal ℓ (insert p P) :=
    pairIdeal_le fun _ hq _ _ => mul_mem_pairIdeal (mem_insert_of_mem hq)
  replace new := fun T => (new univ T).trans (Nat.add_le_add_right (hilbert_anti (sup_le_sup_right grows _)) _)
  generalize hilbert w (pairIdeal ℓ P ⊔ idealOf (ℓ p) univ) = H at new ⊢
  refine (add_le_add (new T') (new _)).trans_eq ?_
  rw [Colour.sum_univ, Colour.sum_univ, Colour.univ_eq, timesΦ_insert (by decide), timesΦ_insert (by decide),
    timesΦ_insert (by decide)]
  simp only [timesΦ_empty, shift_shift, Colour.bidegree, Prod.mk_add_mk, Nat.reduceAdd, Nat.zero_add, Nat.add_zero]
  omega

/-- So the quotient by the products of `N` points is no larger than the quotient by `N` regular bilinear forms. -/
theorem timesΦ_hilbert_pairIdeal_le (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) (hT : IsLowerSet T)
    (reg : ∀ p ∈ P, ∀ Q ⊆ P, p ∉ Q → Regular w Colour.bidegree T (pairIdeal ℓ Q) (ℓ p) univ) :
    timesΦ (fun _ => (1, 1)) P (hilbert w (pairIdeal ℓ P)) T ≤ hilbert w (⊥ : Ideal (Λ K V)) T := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [timesΦ_empty]
    exact hilbert_anti bot_le
  | insert p P hp ih =>
    have last := reg p (mem_insert_self p P) P (subset_insert p P) hp
    refine le_trans ?_ (ih fun q hq Q sub => reg q (mem_insert_of_mem hq) Q (sub.trans (subset_insert p P)))
    rw [timesΦ_insert hp]
    exact timesΦ_le_timesΦ hT Set.Subset.rfl fun _ sub => hilbert_pairIdeal_insert hℓ hT last sub

/-- For some `ζ`, the quotient by the forms `xₚ yₚ + ζ zₚ` is no larger than the quotient by all the products. -/
theorem exists_hilbert_le_pairIdeal [Infinite K] (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) (P : Finset ι) :
    ∃ ζ : K, ∀ T, hilbert w (idealOf (fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) P) T ≤ hilbert w (pairIdeal ℓ P) T := by
  obtain ⟨δ, graded⟩ := exists_graded_deformed hℓ
  obtain ⟨_, ⟨minor, -, value⟩, nonzero, smaller⟩ := exists_minor_hilbert_le (v := id) (S := P ×ˢ univ) (T := Set.univ)
    (fun ζ : Unit → K => graded (ζ ())) (fun g _ => isPolynomialIn_deformed g) univ (fun _ _ _ _ => mem_univ _) 0
  obtain ⟨ζ, hζ⟩ := MvPolynomial.exists_eval_ne_zero (p := MvPolynomial.X () * minor)
    (mul_ne_zero (MvPolynomial.X_ne_zero ()) fun h => nonzero (by rw [value, h, map_zero]))
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hζ
  refine ⟨ζ (), fun T => ?_⟩
  have generic := smaller ζ (value ζ ▸ hζ.2) T (Set.subset_univ T)
  simp only [bot_sup_eq, Pi.zero_apply] at generic
  have square (p : ι) := (graded_pairIdeal hℓ (by decide) P p).mul_self
  exact (hilbert_anti (idealOf_deformed_le hζ.1 square)).trans (generic.trans (hilbert_anti pairIdeal_le_deformed))

/-- **Regular linear forms give regular products.** If the three linear forms of each point are regular modulo the
products of any other points, then the forms `xₚ yₚ + ζ zₚ` are regular for some `ζ`. -/
theorem exists_regular_products [Infinite K] (hℓ : ∀ p χ, ℓ p χ ∈ forms K w χ.bidegree) (hT : IsLowerSet T)
    (reg : ∀ p ∈ P, ∀ Q ⊆ P, p ∉ Q → Regular w Colour.bidegree T (pairIdeal ℓ Q) (ℓ p) univ) :
    ∃ ζ : K, Regular w (fun _ => (1, 1)) T ⊥ (fun p => ℓ p .x * ℓ p .y + ζ • ℓ p .z) P := by
  obtain ⟨ζ, smaller⟩ := exists_hilbert_le_pairIdeal hℓ P
  refine ⟨ζ, .of_hilbert (graded_products hℓ ζ) hT (le_trans ?_ (timesΦ_hilbert_pairIdeal_le hℓ hT reg))⟩
  rw [bot_sup_eq]
  exact timesΦ_le_timesΦ hT Set.Subset.rfl fun T _ => smaller T

end
end DegreeFalls.Curve
