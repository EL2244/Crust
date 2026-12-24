import AffineExtractors.Sources
import Shared.Algebra.Polynomial.Roots

/-!
# The folded Wronskian

A string `x` is read as a polynomial, and `Ev θ z e` sends it to `x(z), x(θz), …, x(θ^(e-1) z)`. On a subspace of
dimension `w`, the dimension that `Ev θ z w` loses is at most the multiplicity of `z` as a root of one nonzero
polynomial, the folded Wronskian (9.2). So the losses of all `z` together are bounded by its degree. Lemmas 9.2 and A.2
are two readings of this one inequality, `sum_loss_le`.
-/

noncomputable section

namespace AffineExtractors

open Finset Module Polynomial

variable {l w e : ℕ} {𝕂 : Type} [Field 𝕂] [Algebra 𝔽₂ 𝕂] {θ : 𝕂} {U : Submodule 𝔽₂ (BitString l)}

/-- The value at `z` of the polynomial whose coefficients are the bits of a string. -/
def valueAt {A : Type} [CommRing A] [Algebra 𝔽₂ A] (z : A) : BitString l →ₗ[𝔽₂] A :=
  Fintype.linearCombination 𝔽₂ fun i => z ^ i.val

theorem valueAt_apply {A : Type} [CommRing A] [Algebra 𝔽₂ A] (z : A) (x : BitString l) :
    valueAt z x = ∑ i, x i • z ^ i.val := rfl

/-- The map (9.1): one symbol of a folded Reed–Solomon code. -/
def Ev (θ z : 𝕂) (e : ℕ) : BitString l →ₗ[𝔽₂] Fin e → 𝕂 := LinearMap.pi fun b => valueAt (θ ^ b.val * z)

theorem mem_ker_Ev {z : 𝕂} {x : BitString l} : x ∈ LinearMap.ker (Ev θ z e) ↔ ∀ b < e, valueAt (θ ^ b * z) x = 0 :=
  funext_iff.trans Fin.forall_iff

/-- The determinant of the polynomials `x_a(θ^b Z)`. -/
def wronskian (θ : 𝕂) (x : Fin w → BitString l) : 𝕂[X] :=
  (Matrix.of fun a b : Fin w => valueAt (C (θ ^ b.val) * X) (x a)).det

theorem coeff_valueAt (c : 𝕂) (x : BitString l) (i : Fin l) : (valueAt (C c * X) x).coeff i = x i • c ^ i.val := by
  simp [valueAt_apply, mul_pow, ← C_pow, coeff_X_pow, Fin.val_inj, -map_pow]

theorem eval_valueAt (c z : 𝕂) (x : BitString l) : (valueAt (C c * X) x).eval z = valueAt (c * z) x := by
  simp [valueAt_apply, eval_finsetSum]

theorem natDegree_wronskian_le (θ : 𝕂) (x : Fin w → BitString l) : (wronskian θ x).natDegree ≤ w * l := by
  have entry (c : 𝕂) (y : BitString l) : (valueAt (C c * X) y).natDegree ≤ l := by
    rw [valueAt_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_smul_le _ _).trans ?_
    simpa only [mul_pow, C_pow] using (natDegree_C_mul_X_pow_le (c ^ i.val) i).trans i.2.le
  rw [wronskian, Matrix.det_apply]
  exact natDegree_sum_le_of_forall_le _ _ fun π _ => (natDegree_smul_le _ _).trans <| (natDegree_prod_le _ _).trans <|
    (sum_le_sum fun b _ => entry _ _).trans (by simp)

/-- A subspace of dimension `w` has `w` members whose first ones are in different places. -/
theorem exists_echelon (dim : finrank 𝔽₂ U = w) : ∃ (x : Fin w → BitString l) (first : Fin w ↪ Fin l),
    ∀ a, x a ∈ U ∧ x a (first a) = 1 ∧ ∀ i < first a, x a i = 0 := by
  classical
  let Place := {d : Fin l // ∃ x ∈ U, x d = 1 ∧ ∀ i < d, x i = 0}
  have determined : Function.Injective (LinearMap.funLeft 𝔽₂ 𝔽₂ (Subtype.val : Place → Fin l) ∘ₗ U.subtype) :=
    (injective_iff_map_eq_zero _).2 fun x zero => Subtype.ext <| funext fun d => by
      induction d using WellFoundedLT.induction with | _ d ih =>
      have bit : ∀ b : 𝔽₂, b ≠ 0 → b = 1 := by decide
      exact by_contra fun ne => ne (congrFun zero ⟨d, x, x.2, bit _ ne, ih⟩)
  have many : Fintype.card (Fin w) ≤ Fintype.card Place := by
    simpa [← dim] using LinearMap.finrank_le_finrank_of_injective determined
  obtain ⟨first⟩ := Function.Embedding.nonempty_of_card_le many
  choose x hx using fun a => (first a).2
  exact ⟨x, first.trans (.subtype _), hx⟩

/-- The Wronskian of such a family is not zero: its lowest coefficient is a Vandermonde determinant. -/
theorem exists_wronskian_ne_zero (hθ : Function.Injective fun i : Fin l => θ ^ i.val) (dim : finrank 𝔽₂ U = w) :
    ∃ x : Fin w → BitString l, (∀ a, x a ∈ U) ∧ wronskian θ x ≠ 0 := by
  obtain ⟨x, first, hx⟩ := exists_echelon dim
  have factor (a b : Fin w) : X ^ (first a).val ∣ valueAt (C (θ ^ b.val) * X) (x a) := X_pow_dvd_iff.2 fun i hi => by
    rw [coeff_valueAt _ _ ⟨i, hi.trans (first a).2⟩, (hx a).2.2 _ hi, zero_smul]
  choose rest hrest using factor
  have lowest : constantCoeff.mapMatrix (.of rest) = Matrix.vandermonde fun a => θ ^ (first a).val :=
    Matrix.ext fun a b => by
      have := coeff_valueAt (θ ^ b.val) (x a) (first a)
      rw [hrest, (hx a).2.1, one_smul, pow_right_comm] at this
      simpa [coeff_X_pow_mul'] using this
  refine ⟨x, fun a => (hx a).1, ?_⟩
  simp only [wronskian, hrest]
  refine (Matrix.det_mul_column _ (.of rest)).trans_ne <|
    mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ X_ne_zero) fun zero => ?_
  refine Matrix.det_vandermonde_ne_zero_iff.2 (hθ.comp first.injective) ?_
  rw [Function.comp_def, ← lowest, ← RingHom.map_det, zero, map_zero]

/-- A change of basis multiplies the Wronskian by a determinant. -/
theorem wronskian_dvd {x y : Fin w → BitString l} (h : ∀ a, y a ∈ Submodule.span 𝔽₂ (Set.range x)) :
    wronskian θ x ∣ wronskian θ y := by
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun 𝔽₂).1 (h a)
  refine Dvd.intro_left (Matrix.of fun a a' => algebraMap 𝔽₂ 𝕂[X] (c a a')).det ?_
  rw [wronskian, ← Matrix.det_mul]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  simp only [Matrix.mul_apply, Matrix.of_apply, ← hc a, map_sum, map_smul, ← Algebra.smul_def]

/-- If `Ev θ z w` kills a subspace `V` of `U`, then in a suitable basis `dim V` rows vanish at `z`. -/
theorem pow_dvd_wronskian {V : Submodule 𝔽₂ (BitString l)} {z : 𝕂} {y : Fin w → BitString l} (dim : finrank 𝔽₂ U = w)
    (mem : ∀ a, y a ∈ U) (le : V ≤ U) (killed : V ≤ LinearMap.ker (Ev θ z w)) :
    (X - C z) ^ finrank 𝔽₂ V ∣ wronskian θ y := by
  obtain ⟨V', -, disjoint, rfl⟩ := Submodule.exists_disjoint_sup_eq le
  obtain rfl : finrank 𝔽₂ V + finrank 𝔽₂ V' = w := (Submodule.finrank_sup_of_disjoint disjoint).symm.trans dim
  obtain ⟨x, -, spans⟩ := V.exists_linearIndependent_span_eq (d := finrank 𝔽₂ V) rfl
  obtain ⟨x', -, spans'⟩ := V'.exists_linearIndependent_span_eq (d := finrank 𝔽₂ V') rfl
  have basis : V ⊔ V' ≤ Submodule.span 𝔽₂ (Set.range (Fin.append x x')) :=
    sup_le (spans.ge.trans <| Submodule.span_mono <| Set.range_subset_iff.2 fun a => ⟨_, Fin.append_left x x' a⟩)
      (spans'.ge.trans <| Submodule.span_mono <| Set.range_subset_iff.2 fun a => ⟨_, Fin.append_right x x' a⟩)
  refine dvd_trans ?_ (wronskian_dvd fun a => basis (mem a))
  have rows (a b : Fin (finrank 𝔽₂ V + finrank 𝔽₂ V')) :
      Fin.append (fun _ => X - C z) (fun _ => 1) a ∣ valueAt (C (θ ^ b.val) * X) (Fin.append x x' a) := by
    refine a.addCases (fun a => ?_) fun a => by simp
    rw [Fin.append_left, Fin.append_left, dvd_iff_isRoot, IsRoot, eval_valueAt]
    exact mem_ker_Ev.1 (killed (spans.le (Submodule.subset_span ⟨a, rfl⟩))) b b.2
  choose rest hrest using rows
  simp only [wronskian, hrest]
  exact ⟨(Matrix.of rest).det, (Matrix.det_mul_column _ (.of rest)).trans (by simp [Fin.prod_univ_add])⟩

/-- The dimensions that the maps `Ev θ z w` lose on a subspace of dimension `w` add up to at most `w l`. -/
theorem sum_loss_le (hθ : Function.Injective fun i : Fin l => θ ^ i.val) (dim : finrank 𝔽₂ U = w) (S : Finset 𝕂) :
    ∑ z ∈ S, finrank 𝔽₂ (U ⊓ LinearMap.ker (Ev θ z w) : Submodule 𝔽₂ _) ≤ w * l := by
  obtain ⟨x, mem, ne⟩ := exists_wronskian_ne_zero hθ dim
  calc _ ≤ ∑ z ∈ S, rootMultiplicity z (wronskian θ x) :=
        sum_le_sum fun z _ => (le_rootMultiplicity_iff ne).2 (pow_dvd_wronskian dim mem inf_le_left inf_le_right)
    _ ≤ (wronskian θ x).natDegree := sum_rootMultiplicity_le_natDegree _ _
    _ ≤ w * l := natDegree_wronskian_le θ x

end AffineExtractors
