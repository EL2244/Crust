import Toolkit.Background.Matrices.CountingRank
import Toolkit.Background.Probability.Conditioning
import Toolkit.Background.Probability.Independence
/-! A matrix over a local ring has full rank as often as one over its residue field. -/

namespace Toolkit
noncomputable section
open Classical Law Matrix

open IsLocalRing in
/-- The paper's definition: `R` maps onto a field of `ρ` elements, and what does not go to zero is a unit. -/
theorem localWithResidue_iff {R : Type} [CommRing R] {ρ : ℕ} : LocalWithResidue R ρ ↔
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (φ : R →+* K),
      Fintype.card K = ρ ∧ Function.Surjective φ ∧ ∀ x, φ x ≠ 0 → IsUnit x := by
  constructor
  · rintro ⟨_, size⟩
    have : Finite (ResidueField R) := ENat.card_lt_top.1 (size ▸ ENat.natCast_lt_top ρ)
    have := Fintype.ofFinite (ResidueField R)
    exact ⟨ResidueField R, inferInstance, this, residue R, by simpa using size, residue_surjective,
      fun x => (residue_ne_zero_iff_isUnit x).1⟩
  · rintro ⟨K, _, _, φ, rfl, onto, units⟩
    have : IsLocalHom φ := ⟨fun x h => units x h.ne_zero⟩
    have := φ.domain_isLocalRing
    have same : ResidueField R ≃+* K :=
      (Ideal.quotEquivOfEq (ker_eq_maximalIdeal φ onto).symm).trans (φ.quotientKerEquivOfSurjective onto)
    exact ⟨this, (ENat.card_congr same.toEquiv).trans ENat.card_eq_coe_fintype_card⟩

alias ⟨LocalWithResidue.exists_field, _⟩ := localWithResidue_iff

theorem residue_field (K : Type) [Field K] [Fintype K] : LocalWithResidue K (Fintype.card K) :=
  localWithResidue_iff.2 ⟨K, _, _, RingHom.id K, rfl, Function.surjective_id, fun _ h => Ne.isUnit h⟩

theorem residue_zmod {p q : ℕ} (hp : p.Prime) (e : ℕ) (hq : q = p ^ (e + 1)) : LocalWithResidue (ZMod q) p := by
  have := Fact.mk hp
  have : NeZero q := ⟨hq ▸ pow_ne_zero _ hp.ne_zero⟩
  refine localWithResidue_iff.2 ⟨ZMod p, inferInstance, inferInstance, ZMod.castHom (hq ▸ dvd_pow_self p e.succ_ne_zero) _,
    ZMod.card p, ZMod.ringHom_surjective _, fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at hx
  rw [ZMod.isUnit_iff_coprime, hq]
  exact ((hp.coprime_iff_not_dvd.2 hx).symm).pow_right _

theorem PrimePower.local {q ρ : ℕ} (h : PrimePower q ρ) : LocalWithResidue (ZMod q) ρ :=
  let ⟨prime, e, power⟩ := h
  residue_zmod prime e power

variable {R m n : Type} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n] {q : ℕ}

theorem LocalWithResidue.two_le (h : LocalWithResidue R q) : (2 : ℝ) ≤ q := by
  obtain ⟨K, _, _, -, rfl, -⟩ := h.exists_field
  exact_mod_cast Fintype.one_lt_card

theorem LocalWithResidue.one_lt (h : LocalWithResidue R q) : (1 : ℝ) < q := by linarith [h.two_le]

theorem LocalWithResidue.nontrivial (h : LocalWithResidue R q) : Nontrivial R := by
  obtain ⟨_, -⟩ := h
  infer_instance

variable [Finite R]

/-- Among `n + k` uniform rows some `n` form an invertible matrix with probability exactly `fullRank q n k`. -/
theorem pr_hasPivots (h : LocalWithResidue R q) {k : ℕ} (hk : Fintype.card m = Fintype.card n + k) :
    (unif (Matrix m n R)).pr HasPivots = fullRank q (Fintype.card n) k := by
  obtain ⟨K, _, _, φ, rfl, hs, hu⟩ := h.exists_field
  have down : ∀ A : Matrix m n R, HasPivots A ↔ HasPivots (A.map φ) := fun A => exists_congr fun p => by
    have : ((A.map φ).submatrix p id).det = φ (A.submatrix p id).det := (φ.map_det (A.submatrix p id)).symm
    rw [this]
    exact ⟨fun h => h.map φ, fun h => hu _ h.ne_zero⟩
  have onto := ex_unif_onto (fun A : Matrix m n R => A.map φ) (fun A B => by ext; simp)
    (fun A => ⟨A.map (Function.surjInv hs), by ext; simp [Function.surjInv_eq hs]⟩)
    fun A => if HasPivots A then 1 else 0
  simp only [← down] at onto
  exact onto.trans (pr_hasPivots_field hk)

/-! ## Uniform invertible matrices -/

variable (R n) in
/-- The probability that a uniform `n × n` matrix is invertible. -/
def invertibleFraction : ℝ := (unif (Matrix n n R)).pr fun M => IsUnit M.det

theorem invertibleFraction_pos : 0 < invertibleFraction R n := pr_unif_pos ⟨1, by simp⟩

theorem invertibleFraction_le_one : invertibleFraction R n ≤ 1 := pr_le_one _ _

theorem invertibleFraction_eq (h : LocalWithResidue R q) : invertibleFraction R n = fullRank q (Fintype.card n) 0 := by
  rw [← pr_hasPivots (m := n) h rfl, invertibleFraction]
  exact congrArg _ (funext fun M => propext (hasPivots_square M).symm)

theorem two_sevenths_le_invertibleFraction (h : LocalWithResidue R q) : 2 / 7 ≤ invertibleFraction R n := by
  rw [invertibleFraction_eq h]; exact two_sevenths_le_fullRank h.two_le _ _

/-- Over a finite ring a square matrix is invertible exactly when its kernel is zero. -/
theorem isUnit_det_iff_ker (M : Matrix n n R) : IsUnit M.det ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit, ← Finite.injective_iff_surjective]
  exact injective_iff_map_eq_zero M.mulVecLin

theorem ex_unif_mul_unit {M : Matrix n n R} (h : IsUnit M.det) (F : Matrix m n R → ℝ) :
    ((unif (Matrix m n R)).ex fun A => F (A * M)) = (unif _).ex F :=
  ex_unif_onto (· * M) (fun _ _ => Matrix.add_mul ..) (fun A => ⟨A * M⁻¹, nonsing_inv_mul_cancel_right M A h⟩) F

theorem ex_uniformGL (F : Matrix n n R → ℝ) :
    ((unif (Matrix n n R)).ex fun M => if IsUnit M.det then F M else 0)
      = invertibleFraction R n * (uniformGL R n).ex F := by
  rw [uniformGL, ex_cond invertibleFraction_pos]
  exact (mul_div_cancel₀ _ (invertibleFraction_pos (R := R) (n := n)).ne').symm

theorem ex_uniformGL_mono {F G : Matrix n n R → ℝ} (h : ∀ M, IsUnit M.det → F M ≤ G M) :
    (uniformGL R n).ex F ≤ (uniformGL R n).ex G :=
  ex_mono_support _ fun M drawn => h M ((mem_support_cond invertibleFraction_pos).1 drawn).2

theorem ex_uniformGL_congr {F G : Matrix n n R → ℝ} (h : ∀ M, IsUnit M.det → F M = G M) :
    (uniformGL R n).ex F = (uniformGL R n).ex G :=
  le_antisymm (ex_uniformGL_mono fun M hM => (h M hM).le) (ex_uniformGL_mono fun M hM => (h M hM).ge)

/-- The distribution is kept by every injection of the invertible matrices into themselves. -/
theorem ex_uniformGL_inj (g : Matrix n n R → Matrix n n R) (hg : ∀ M, IsUnit M.det → IsUnit (g M).det)
    (inj : ∀ M N, IsUnit M.det → IsUnit N.det → g M = g N → M = N) (F : Matrix n n R → ℝ) :
    ((uniformGL R n).ex fun M => F (g M)) = (uniformGL R n).ex F := by
  refine mul_left_cancel₀ (invertibleFraction_pos (R := R) (n := n)).ne' ?_
  have bij : Function.Bijective fun M : Matrix n n R => if IsUnit M.det then g M else M :=
    Finite.injective_iff_bijective.1 fun M N h => by
      by_cases hM : IsUnit M.det <;> by_cases hN : IsUnit N.det <;> simp only [hM, hN, ite_true, ite_false] at h
      exacts [inj M N hM hN h, absurd (h ▸ hg M hM) hN, absurd (h ▸ hg N hN) hM, h]
  rw [← ex_uniformGL, ← ex_uniformGL, ← ex_unif_comp (law_bijective bij) fun M => if IsUnit M.det then F M else 0]
  exact ex_congr _ fun M => by by_cases hM : IsUnit M.det <;> simp [hM, hg]

theorem ex_uniformGL_inv (F : Matrix n n R → ℝ) : ((uniformGL R n).ex fun M => F M⁻¹) = (uniformGL R n).ex F :=
  ex_uniformGL_inj _ isUnit_nonsing_inv_det
    (fun M N hM hN h => by rw [← nonsing_inv_nonsing_inv M hM, h, nonsing_inv_nonsing_inv N hN]) F

theorem ex_uniformGL_transpose (F : Matrix n n R → ℝ) :
    ((uniformGL R n).ex fun M => F Mᵀ) = (uniformGL R n).ex F :=
  ex_uniformGL_inj transpose (fun _ h => by rwa [det_transpose]) (fun _ _ _ _ h => congrArg transpose h) F

/-- At most a fraction `1 / r` of the elements are not units. -/
theorem LocalWithResidue.pr_nonunit {r : ℕ} (h : LocalWithResidue R r) :
    ((unif R).pr fun x => ¬ IsUnit x) ≤ (r : ℝ)⁻¹ := by
  obtain ⟨K, _, _, φ, hK, hs, hu⟩ := h.exists_field
  refine (pr_mono _ (E' := fun x => φ x = 0) fun x hx => by_contra fun h => hx (hu x h)).trans (le_of_eq ?_)
  rw [← hK, ← one_div]
  exact pr_eq_of_unif (law_of_surjective φ.toAddMonoidHom hs) 0

/-- A bound on the probability that `k` uniform vectors of length `k + g` are dependent. -/
def rankDeficit (q : ℝ) (g : ℕ) : ℝ := q⁻¹ ^ g / (q - 1)

omit [Finite R] in
theorem rankDeficit_le (res : LocalWithResidue R q) (k : ℕ) : rankDeficit q k ≤ (q : ℝ)⁻¹ ^ k :=
  div_le_self (by positivity) (by linarith [res.two_le])

end
end Toolkit
