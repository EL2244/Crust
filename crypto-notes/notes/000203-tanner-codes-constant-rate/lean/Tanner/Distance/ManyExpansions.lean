import Tanner.Distance.Coverings
import Tanner.Series.Taylor

/-!
# Step 1: a large space of expansions

On a hypergraph with counters, every polynomial in the counters has a Taylor expansion, as it does on the grid. Take one
expansion for each of the `n` edges over the origin, and multiply these by the monomials with exponents below `D`. The
`n D ^ s` products are linearly independent, and their excess is `D` plus a constant.
-/

namespace Tanner
open Finset Hypergraph MvPowerSeries
open MvPolynomial (taylor taylor_X taylor_C)

variable {F Ω : Type} [Field F] {s : ℕ}

variable (F s) in
/-- The grid `F ^ s`. A map to the grid that respects the steps gives each edge its *counters*. -/
def Hypergraph.grid : Hypergraph F s (Fin s → F) where
  line i a t := a + Pi.single i t

variable {H : Hypergraph F s Ω} {b : Fin s → Fin s → ℕ} {a : Ω → Fin s → F}

/-- The Taylor expansion of a monomial in the counters. -/
theorem isTaylor_monomial (ha : RespectsSteps H (grid F s) a) {m : Fin s →₀ ℕ} {D : ℕ} (hm : ∀ j, m j ≤ D) :
    IsTaylor H b D fun ω => toSeries (taylor (a ω) (MvPolynomial.monomial m 1)) := fun i ω P => by
  have product (τ : Fin s → F) : taylor τ (MvPolynomial.monomial m 1) = ∏ j, (.X j + .C (τ j)) ^ m j := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    simp
  refine ⟨taylor (a ω) (MvPolynomial.monomial m 1), ?_, fun t => congrArg _ (congrArg _ ?_)⟩
  · have self := (hasExcess_X_self.add ((hasExcess_C (b := b) (i := i) (a ω i)).mono zero_le_one)).pow (m i)
    have others : HasExcess (F := F) b i 0 (∏ j ∈ univ.erase i, (.X j + .C (a ω j)) ^ m j) :=
      prod_induction _ _ (fun _ _ h h' => h.mul h') (hasExcess_C 1) fun j hj =>
        ((((hasExcess_X_of_ne (ne_of_mem_erase hj)).mono (by omega)).add (hasExcess_C _)).pow _).mono (by simp)
    rw [product, ← mul_prod_erase _ _ (mem_univ i)]
    exact (self.mul others).mono (by simpa using hm i)
  · simp only [product, ha i ω t, grid, map_prod, map_pow, map_add, taylor_X, taylor_C, Pi.add_apply]
    exact prod_congr rfl fun j _ => congrArg (· ^ m j) (by ring)

/-- A square matrix of power series that is the identity at the origin has independent rows. -/
theorem eq_zero_of_sum_mul_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {φ : ι → ι → MvPowerSeries (Fin s) F}
    (hφ : ∀ k e, constantCoeff (φ k e) = if e = k then 1 else 0) {v : ι → MvPowerSeries (Fin s) F}
    (hv : ∀ e, ∑ k, v k * φ k e = 0) (e : ι) : v e = 0 := by
  have one : constantCoeff.mapMatrix (.of φ) = 1 := by ext k e; simp [hφ, Matrix.one_apply, eq_comm]
  have det : constantCoeff (Matrix.of φ).det = 1 := by rw [RingHom.map_det, one, Matrix.det_one]
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (M := .of φ) (fun zero => by simp [zero] at det) (funext hv)) e

variable (H b) in
/-- The space of Taylor expansions of excess at most `D`. -/
def expansions (D : ℕ) : Submodule F (Ω → MvPowerSeries (Fin s) F) where
  carrier := {ψ | IsTaylor H b D ψ}
  zero_mem' := isTaylor_zero (H := H)
  add_mem' := IsTaylor.add
  smul_mem' c ψ h := by
    have : c • ψ = fun ω => toSeries (.C c) * ψ ω :=
      funext fun ω => (Algebra.smul_def c (ψ ω)).trans (congrArg (· * ψ ω) (toSeries.commutes c).symm)
    exact this ▸ ((isTaylor_const c).mul h).mono (by omega)

theorem mem_expansions {D : ℕ} {ψ : Ω → MvPowerSeries (Fin s) F} : ψ ∈ expansions H b D ↔ IsTaylor H b D ψ := Iff.rfl

/-- **Step 1.** If `n` edges lie over the origin, there are `n D ^ s` independent expansions of excess `D + D₀`. -/
theorem exists_many_expansions [Finite Ω] (ha : RespectsSteps H (grid F s) a) (hasTaylor : ∀ φ, HasTaylor H b φ) :
    ∃ D₀, ∀ D, ∃ V ≤ expansions H b (D + D₀),
      FiniteDimensional F V ∧ Module.finrank F V = {ω | a ω = 0}.ncard * D ^ s := by
  classical
  have := Fintype.ofFinite Ω
  choose E φ hφ indicator using fun k : {ω // a ω = 0} => hasTaylor fun ω => if ω = k then 1 else 0
  refine ⟨univ.sup E, fun D => ?_⟩
  let box (m : Fin s → Fin D) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => m j
  have box_injective : box.Injective := fun m m' h => funext fun j => Fin.ext (congrArg (· j) h)
  let v (x : {ω // a ω = 0} × (Fin s → Fin D)) (ω : Ω) :=
    toSeries (taylor (a ω) (MvPolynomial.monomial (box x.2) 1)) * φ x.1 ω
  have independent : LinearIndependent F v := Fintype.linearIndependent_iff.2 fun c relation ⟨k, m⟩ => by
    have zero : ∑ m, c (k, m) • toSeries (MvPolynomial.monomial (box m) (1 : F)) = 0 := by
      refine eq_zero_of_sum_mul_eq_zero (φ := fun k e => φ k e) (fun k e => by simp [indicator, Subtype.ext_iff])
        (v := fun k => ∑ m, c (k, m) • toSeries (MvPolynomial.monomial (box m) 1)) (fun e => ?_) k
      simpa [v, e.2, Fintype.sum_prod_type, sum_mul] using congrFun relation e
    simpa [box_injective.eq_iff] using congrArg (coeff (box m)) zero
  refine ⟨.span F (Set.range v), Submodule.span_le.2 ?_, .span_of_finite F (Set.finite_range v), ?_⟩
  · rintro _ ⟨⟨k, m⟩, rfl⟩
    exact (isTaylor_monomial ha (m := box m) fun j => (m j).2.le).mul ((hφ k).mono (le_sup (mem_univ k)))
  · simp [finrank_span_eq_card independent, ncard_setOf, Fintype.card_subtype]

/-- An edge of the cover is determined by its image and its counters, and both have expansions. -/
theorem hasTaylor_component [Finite F] [Finite Ω] (hasTaylor : ∀ φ, HasTaylor H b φ) (e₀ : Ω × (Fin s → F)) (φ) :
    HasTaylor (H.cover.component e₀) b φ := by
  refine hasTaylor_of_separating (fun e e' ne => ?_) φ
  by_contra! same
  refine ne (Subtype.ext (Prod.ext ?_ (funext fun j => ?_)))
  · classical
    obtain ⟨D, ψ, hψ, indicator⟩ := hasTaylor fun ω => if ω = e'.1.1 then 1 else 0
    simpa using same _ ⟨D, _, hψ.comp (·.1.1) fun _ _ _ => rfl, fun _ => indicator _⟩
  · refine same (·.1.2 j) ⟨1, _, isTaylor_monomial (a := (·.1.2)) (m := .single j 1) (fun _ _ _ => rfl) fun l => ?_,
      fun e => (coeff_toSeries _ 0).trans ?_⟩
    · rw [Finsupp.single_apply]; split <;> omega
    · show (taylor _ (.X j)).coeff 0 = _
      simp [MvPolynomial.coeff_X]

end Tanner
