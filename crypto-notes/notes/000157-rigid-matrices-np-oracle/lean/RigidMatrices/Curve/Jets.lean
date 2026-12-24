import RigidMatrices.Curve.Laws
import RigidMatrices.Curve.Merge

/-!
# From Laurent series to jets

A function with poles of order at most `j` is `v ^ j` times a power series, whose first coefficients are its jet. This
file restates the facts on the ring of regular functions in those terms.
-/

noncomputable section

-- Mathlib's own setting. Instances on a subalgebra of the Laurent series need it.
set_option maxSynthPendingDepth 3

namespace RigidMatrices.Curve

open Finset Laurent
open scoped LaurentSeries

variable {K L : Type} [Field K] [Field L] {n j μ b c q : ℕ} {R : Subalgebra K (Fin n → K)⸨X⸩}

/-- Some member of `R` is `v ^ j` times the power series `s`, and has the value `y`. -/
private def IsFunction (value : R →+* L) (j : ℕ) (s : Series K n) (y : L) : Prop :=
  ∃ f : R, f.val = vpow j * ofSeries s ∧ value f = y

/-- Two jets agree if the difference of their Laurent series vanishes to a high order. -/
private theorem agree_iff {s t : Series K n} :
    Agree (j + μ) s t ↔ DegreeLE (-μ) (vpow j * ofSeries t - vpow j * ofSeries s) := by
  refine ⟨fun agree k above => ?_, fun small i below => ?_⟩
  · rw [map_sub, coeff_eq, coeff_eq, sub_eq_zero]
    split_ifs
    exacts [(agree _ (by omega)).symm, rfl]
  · have := small (j - i) (by omega)
    rw [map_sub, coeff_eq, coeff_eq, sub_eq_zero, ite_eq_left (by omega), ite_eq_left (by omega)] at this
    simpa using this.symm

/-- So a series is the jet of a function exactly if it is near one. -/
private theorem near_iff (value : R →+* L) {x : Series K n} :
    (∃ s y, IsFunction value j s y ∧ Agree (j + μ) s x) ↔ Near R μ (vpow j * ofSeries x) := by
  refine ⟨fun ⟨s, _, ⟨f, eq, _⟩, agree⟩ => ⟨f, f.2, eq ▸ agree_iff.1 agree⟩, fun ⟨f, mem, small⟩ => ?_⟩
  obtain ⟨s, eq⟩ := degreeLE_iff.1 ((degreeLE_iff.2 ⟨x, rfl⟩).sub (small.mono (e := j) (by omega)))
  rw [sub_sub_cancel] at eq
  exact ⟨s, _, ⟨⟨f, mem⟩, eq, rfl⟩, agree_iff.2 (eq ▸ small)⟩

/-- The leading coefficient of a function is the constant term of its power series. -/
private theorem isFunction_of_leading (value : R →+* L) (f : R) {α : Fin n → K} (leading : Leading j α f.val) :
    ∃ s, IsFunction value j s (value f) ∧ PowerSeries.coeff 0 s = α := by
  obtain ⟨s, top, eq⟩ := leading_iff.1 leading
  exact ⟨s, ⟨f, eq, rfl⟩, by simpa using top⟩

/-- The map `H ↦ x * H ^ q` is linear in the coefficients of a jet. -/
private theorem exists_mix [Fintype K] (hq : FrobeniusPower K q) {x : (Fin n → K)⸨X⸩} {J : ℕ}
    (degree : DegreeLE b x) (room : b + q * j ≤ J) : ∃ mix : ℕ → Series K n, ∀ (α : ℕ → Fin n → K) (m : ℕ),
      vpow J * ofSeries (∑ k ∈ range m, PowerSeries.C (α k) * mix k) =
        x * (vpow j * ofSeries (∑ k ∈ range m, PowerSeries.C (α k) * PowerSeries.X ^ k)) ^ q := by
  choose mix eq using fun k => degreeLE_iff.1 <|
    (degree.mul ((degreeLE_iff (d := j).2 ⟨PowerSeries.X ^ k, rfl⟩).pow q)).mono (e := J) (by exact_mod_cast room)
  refine ⟨mix, fun α m => ?_⟩
  rw [← hq.hom_apply]
  simp only [map_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have fixed : ofSeries (PowerSeries.C (α k)) ^ q = ofSeries (PowerSeries.C (α k)) := by
    rw [← map_pow, ← map_pow, hq.tuple_pow_eq]
  rw [hq.hom_apply, map_mul, map_mul, mul_left_comm, ← eq, mul_left_comm (vpow j), mul_pow (ofSeries _), fixed,
    mul_left_comm]

/-- So a change of multiplicity for series gives one for jets, by componentwise linear maps. -/
private theorem exists_merge [Fintype K] (value : R →+* L) {σ : CurveShape} (hq : FrobeniusPower K q)
    {x : ℕ → (Fin n → K)⸨X⸩} (degree : ∀ k, DegreeLE b (x k)) (room : σ.batch * b + q * σ.level ≤ σ.mergedLevel)
    (merges : ∀ H : ℕ → (Fin n → K)⸨X⸩, (∀ i < σ.batch, Near R σ.slack (H i)) ↔
      ∀ k < σ.merged, Near R (σ.steps * σ.full + σ.slack) (∑ i ∈ range σ.batch, x k ^ i * H i ^ q)) :
    ∃ mix : ℕ → ℕ → ℕ → Series K n, ∀ H : ℕ → Series K n,
      (∀ l < σ.batch, ∃ f y, IsFunction value σ.level f y ∧ Agree (σ.level + σ.slack) f (H l)) ↔
        ∀ i < σ.merged, ∃ f y, IsFunction value σ.mergedLevel f y ∧ Agree (σ.mergedLevel + σ.steps * σ.full + σ.slack) f
          (∑ l ∈ range σ.batch, ∑ k ∈ range (σ.level + σ.slack),
            PowerSeries.C (PowerSeries.coeff k (H l)) * mix i l k) := by
  choose! mix linear using fun k i (hi : i < σ.batch) =>
    exists_mix (b := σ.batch * b) hq (((degree k).pow i).mono (by exact_mod_cast Nat.mul_le_mul_right b hi.le)) room
  have jet (s t : Series K n) (m : ℕ) :
      Agree m s t ↔ Agree m s (∑ k ∈ range m, PowerSeries.C (PowerSeries.coeff k t) * PowerSeries.X ^ k) :=
    forall₂_congr fun k small => by
      simp only [map_sum, PowerSeries.coeff_C_mul_X_pow, sum_ite_eq, mem_range, ite_eq_left small]
  refine ⟨mix, fun H => ?_⟩
  have merges := merges fun i => vpow σ.level *
    ofSeries (∑ k ∈ range (σ.level + σ.slack), PowerSeries.C (PowerSeries.coeff k (H i)) * PowerSeries.X ^ k)
  refine ((forall₂_congr fun i _ => ?_).trans merges).trans (forall₂_congr fun k _ => ?_)
  · simp only [← near_iff value, ← jet]
  · rw [add_assoc σ.mergedLevel, near_iff, map_sum, mul_sum, sum_congr rfl fun i hi => linear k i (mem_range.1 hi) _ _]

/-- Every residue class modulo `u` has a member with any given leading term of a degree just above that of `u`. -/
private theorem IsLattice.exists_congruent (hR : IsLattice R c) {a d : ℕ} {u : R} (monic : Leading a 1 u.val)
    (high : a + c ≤ d) (h : R) (α : Fin n → K) : ∃ g : R, Leading d α (h + u * g).val := by
  obtain ⟨f, mem, small⟩ := hR.division monic h
  obtain ⟨g, mem', leading⟩ := hR.exists_leading (d := d - a) (by omega) (α - coeff d (h.val - u.val * f))
  have product := monic.mul leading
  rw [one_mul, add_sub_cancel] at product
  have sum := product.add (small.mono (by omega)).leading
  rw [sub_add_cancel, show u.val * g + (h.val - u.val * f) = h.val + u.val * (g - f) by ring] at sum
  exact ⟨⟨g - f, sub_mem mem' mem⟩, sum⟩

/-- **A lattice with a principal place and a change of multiplicity obeys the laws.** -/
theorem IsLattice.laws [Fintype K] (hR : IsLattice R c) {σ : CurveShape} (slack : c < σ.slack) (value : R →+* L)
    (onto : Function.Surjective value) {u : R} (monic : Leading (σ.degree + 1 : ℕ) 1 u.val)
    (kernel : ∀ f, value f = 0 ↔ u ∣ f) (hq : FrobeniusPower K q) {x : ℕ → (Fin n → K)⸨X⸩}
    (degree : ∀ k, DegreeLE b (x k)) (room : σ.batch * b + q * σ.level ≤ σ.mergedLevel)
    (merges : ∀ H : ℕ → (Fin n → K)⸨X⸩, (∀ i < σ.batch, Near R σ.slack (H i)) ↔
      ∀ k < σ.merged, Near R (σ.steps * σ.full + σ.slack) (∑ i ∈ range σ.batch, x k ^ i * H i ^ q)) :
    Nonempty (CurveLaws K σ n L) := by
  obtain ⟨mix, merge⟩ := exists_merge value hq degree room merges
  exact ⟨{
    IsFunction := IsFunction value
    zero j := ⟨0, by simp, map_zero _⟩
    const a := ⟨_, algebraMap K R a, by rw [Nat.cast_zero, vpow_zero, one_mul]; exact algebraMap_eq a, rfl⟩
    sub := fun ⟨f, eq, y⟩ ⟨g, eq', z⟩ =>
      ⟨f - g, by rw [map_sub, mul_sub, ← eq, ← eq']; rfl, by rw [value.map_sub, y, z]⟩
    mul := fun ⟨f, eq, y⟩ ⟨g, eq', z⟩ =>
      ⟨f * g, by rw [map_mul, Nat.cast_add, vpow_add, mul_mul_mul_comm, ← eq, ← eq']; rfl, by rw [value.map_mul, y, z]⟩
    shift {j s _} := by rw [IsFunction, IsFunction, Nat.cast_succ, vpow_mul_X]
    one := ⟨_, ⟨v, hR.v_mem⟩, by simp, rfl⟩
    unique := by
      rintro s _ ⟨f, eq, rfl⟩ zero
      have leading : Leading 0 0 f.val := leading_iff.2 ⟨s, by simpa using zero, eq⟩
      rw [show f = 0 from Subtype.ext (hR.discrete f f.2 (leading.1.pred leading.2)), map_zero]
    injective := by
      rintro s ⟨f, eq, zero⟩
      obtain ⟨g, rfl⟩ := (kernel f).1 zero
      have eq : u.val * g.val = _ := eq
      rw [hR.discrete g g.2 (.of_mul monic ((degreeLE_iff.2 ⟨s, eq⟩).mono (by omega))), mul_zero] at eq
      exact HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        ((isUnit_vpow σ.degree).mul_left_cancel (by rw [← eq, map_zero, mul_zero]))
    interpolate α := by
      obtain ⟨f, mem, leading⟩ := hR.exists_leading (d := σ.slack) (by omega) α
      exact (isFunction_of_leading value ⟨f, mem⟩ leading).imp fun _ h => ⟨_, h⟩
    interpolate_value α y := by
      obtain ⟨h, rfl⟩ := onto y
      obtain ⟨g, leading⟩ := hR.exists_congruent (d := σ.degree + σ.slack) monic (by omega) h α
      simpa only [value.map_add, value.map_mul, (kernel u).2 dvd_rfl, zero_mul, add_zero] using
        isFunction_of_leading value _ leading
    mix, merge }⟩

end RigidMatrices.Curve
