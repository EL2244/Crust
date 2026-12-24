import RigidMatrices.Curve.Laurent

/-! # Degrees and leading terms of Laurent series -/

noncomputable section

namespace RigidMatrices.Curve.Laurent

open scoped LaurentSeries

variable {𝔸 K : Type} [CommRing 𝔸] [Field K] [Algebra K 𝔸] {d e : ℤ} {α β : 𝔸} {f g : 𝔸⸨X⸩}

/-- No power of `v` above the `d`-th occurs in `f`. So `f` has poles of order at most `d` at the rational points or,
if `d` is negative, zeros of order at least `-d`. -/
def DegreeLE (d : ℤ) (f : 𝔸⸨X⸩) : Prop := ∀ k, d < k → coeff k f = 0

theorem exists_degreeLE (f : 𝔸⸨X⸩) : ∃ d : ℕ, DegreeLE d f :=
  ⟨f.order.natAbs, fun k _ => HahnSeries.coeff_eq_zero_of_lt_order (i := -k) (by omega)⟩

/-- Induction on the degree, starting from any degree `d`. -/
theorem induction_on_degree {motive : 𝔸⸨X⸩ → Prop} (d : ℤ) (small : ∀ f, DegreeLE d f → motive f)
    (step : ∀ k, d < k → ∀ f, DegreeLE k f → (∀ g, DegreeLE (k - 1) g → motive g) → motive f) (f : 𝔸⸨X⸩) :
    motive f := by
  have all (n : ℕ) : ∀ f, DegreeLE (d + n) f → motive f := by
    induction n with
    | zero => simpa using small
    | succ n ih => exact fun f hf => step _ (by omega) f hf fun g hg => ih g fun k _ => hg k (by omega)
  obtain ⟨e, degree⟩ := exists_degreeLE f
  exact all (e - d).toNat f fun k _ => degree k (by omega)

theorem degreeLE_iff : DegreeLE d f ↔ ∃ s, f = vpow d * ofSeries s :=
  ⟨fun h => ⟨_, Laurent.ext fun k => (coeff_mk h k).symm⟩,
    fun ⟨s, eq⟩ k above => by rw [eq, coeff_eq, ite_eq_right (by omega)]⟩

theorem degreeLE_vpow (d : ℤ) : DegreeLE d (vpow d : 𝔸⸨X⸩) := degreeLE_iff.2 ⟨1, by simp⟩

theorem degreeLE_v_pow (d : ℕ) : DegreeLE d (v ^ d : 𝔸⸨X⸩) := vpow_natCast (𝔸 := 𝔸) d ▸ degreeLE_vpow d

namespace DegreeLE

theorem zero : DegreeLE d (0 : 𝔸⸨X⸩) := fun _ _ => map_zero _

theorem mono (h : DegreeLE d f) (le : d ≤ e) : DegreeLE e f := fun k _ => h k (by omega)

theorem add (hf : DegreeLE d f) (hg : DegreeLE d g) : DegreeLE d (f + g) := fun k h => by simp [hf k h, hg k h]

theorem neg (hf : DegreeLE d f) : DegreeLE d (-f) := fun k h => by simp [hf k h]

theorem sub (hf : DegreeLE d f) (hg : DegreeLE d g) : DegreeLE d (f - g) := fun k h => by simp [hf k h, hg k h]

theorem sum {ι : Type} {I : Finset ι} {f : ι → 𝔸⸨X⸩} (hf : ∀ i ∈ I, DegreeLE d (f i)) :
    DegreeLE d (∑ i ∈ I, f i) := fun k h => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi k h

theorem mul (hf : DegreeLE d f) (hg : DegreeLE e g) : DegreeLE (d + e) (f * g) := by
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (degreeLE_iff.1 hf) (degreeLE_iff.1 hg)
  exact degreeLE_iff.2 ⟨s * t, by rw [vpow_add, map_mul]; ring⟩

theorem pow (hf : DegreeLE d f) (q : ℕ) : DegreeLE (q * d) (f ^ q) := by
  obtain ⟨s, rfl⟩ := degreeLE_iff.1 hf
  exact degreeLE_iff.2 ⟨s ^ q, by rw [mul_pow, vpow_pow, map_pow]⟩

theorem pred (hf : DegreeLE d f) (top : coeff d f = 0) : DegreeLE (d - 1) f := fun k _ => by
  by_cases eq : k = d
  · rwa [eq]
  · exact hf k (by omega)

end DegreeLE

/-- `f` is `α vᵈ` plus terms of lower degree. -/
structure Leading (d : ℤ) (α : 𝔸) (f : 𝔸⸨X⸩) : Prop where
  degreeLE : DegreeLE d f
  coeff_eq : coeff d f = α

theorem leading_iff : Leading d α f ↔ ∃ s, PowerSeries.constantCoeff s = α ∧ f = vpow d * ofSeries s := by
  constructor
  · rintro ⟨degree, top⟩
    obtain ⟨s, rfl⟩ := degreeLE_iff.1 degree
    exact ⟨s, by simpa [coeff_eq] using top, rfl⟩
  · rintro ⟨s, rfl, rfl⟩
    exact ⟨degreeLE_iff.2 ⟨s, rfl⟩, by simp [coeff_eq]⟩

theorem DegreeLE.leading (h : DegreeLE d f) : Leading d (coeff d f) f := ⟨h, rfl⟩

theorem leading_v_pow (d : ℕ) : Leading d 1 (v ^ d : 𝔸⸨X⸩) := leading_iff.2 ⟨1, by simp, by simp⟩

theorem leading_v : Leading 1 1 (v : 𝔸⸨X⸩) := by simpa using leading_v_pow (𝔸 := 𝔸) 1

theorem leading_algebraMap (a : K) : Leading 0 (algebraMap K 𝔸 a) (algebraMap K 𝔸⸨X⸩ a) :=
  leading_iff.2 ⟨PowerSeries.C (algebraMap K 𝔸 a), by simp, by rw [vpow_zero, one_mul, algebraMap_eq]⟩

namespace Leading

theorem add (hf : Leading d α f) (hg : Leading d β g) : Leading d (α + β) (f + g) :=
  ⟨hf.1.add hg.1, by rw [map_add, hf.2, hg.2]⟩

theorem add_lower (hf : Leading d α f) (hg : DegreeLE e g) (lt : e < d) : Leading d α (f + g) :=
  ⟨hf.1.add (hg.mono lt.le), by rw [map_add, hf.2, hg d lt, add_zero]⟩

theorem mul (hf : Leading d α f) (hg : Leading e β g) : Leading (d + e) (α * β) (f * g) := by
  obtain ⟨⟨s, rfl, rfl⟩, t, rfl, rfl⟩ := And.intro (leading_iff.1 hf) (leading_iff.1 hg)
  exact leading_iff.2 ⟨s * t, map_mul _ _ _, by rw [vpow_add, map_mul]; ring⟩

theorem pow (hf : Leading d α f) (q : ℕ) : Leading (q * d) (α ^ q) (f ^ q) := by
  obtain ⟨s, rfl, rfl⟩ := leading_iff.1 hf
  exact leading_iff.2 ⟨s ^ q, map_pow _ _ _, by rw [mul_pow, vpow_pow, map_pow]⟩

/-- Equal leading terms cancel. -/
theorem cancel (hf : Leading d α f) (hg : Leading d α g) : DegreeLE (d - 1) (f - g) :=
  (hf.1.sub hg.1).pred (by rw [map_sub, hf.2, hg.2, sub_self])

/-- A series is invertible if its leading coefficient is. -/
theorem isUnit (hf : Leading d α f) (unit : IsUnit α) : IsUnit f := by
  obtain ⟨s, rfl, rfl⟩ := leading_iff.1 hf
  exact (isUnit_vpow d).mul ((PowerSeries.isUnit_iff_constantCoeff.2 unit).map ofSeries)

open Polynomial in
/-- By Hensel's lemma, a series with the leading term `v ^ (ℓ + 1)` has an `(ℓ + 1)`-th root with the leading term
`v`. -/
theorem exists_root {ℓ : ℕ} (hf : Leading (ℓ + 1 : ℕ) 1 f) (zero : (ℓ : 𝔸) = 0) :
    ∃ y, Leading 1 1 y ∧ y ^ (ℓ + 1) = f := by
  obtain ⟨s, one, rfl⟩ := leading_iff.1 hf
  have zero : (ℓ : PowerSeries 𝔸) = 0 := by rw [← map_natCast PowerSeries.C, zero, map_zero]
  obtain ⟨w, root, near⟩ := HenselianRing.is_henselian (I := .span {PowerSeries.X}) (X ^ (ℓ + 1) - C s)
    (monic_X_pow_sub_C s ℓ.succ_ne_zero) 1 (by simp [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, one])
    (by simp [zero])
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, map_one, sub_eq_zero] at near
  obtain rfl : w ^ (ℓ + 1) = s := by simpa [sub_eq_zero] using root
  exact ⟨_, leading_iff.2 ⟨w, near, rfl⟩, by rw [mul_pow, vpow_pow, mul_one, map_pow]⟩

end Leading

open Polynomial in
/-- A polynomial in `v` has the expected leading term. -/
theorem leading_aeval (P : K[X]) : Leading P.natDegree (algebraMap K 𝔸 P.leadingCoeff) (aeval (v : 𝔸⸨X⸩) P) := by
  have term (i : ℕ) := (leading_algebraMap (𝔸 := 𝔸) (P.coeff i)).mul (leading_v_pow i)
  simp only [zero_add, mul_one] at term
  rw [aeval_def, eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  exact (term _).add_lower (e := P.natDegree - 1) (.sum fun i hi => (term i).1.mono (by grind)) (by omega)

end RigidMatrices.Curve.Laurent
