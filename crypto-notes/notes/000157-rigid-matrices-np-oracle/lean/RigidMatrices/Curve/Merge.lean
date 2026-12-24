import RigidMatrices.Curve.Normalization
import RigidMatrices.Curve.Uniformizer

/-!
# Changing the multiplicity

If each series `Hᵢ` is near a function, then `∑ xⁱ Hᵢ ^ q` is about `q` times as near one. We want the converse. With
`x = v` we learn that each `Hᵢ` is near a section of that function, which may have poles at the zeros of `δ`. A second
`x`, with simple zeros there, rules these poles out.
-/

noncomputable section

namespace RigidMatrices.Curve

open Finset Laurent
open scoped LaurentSeries

variable {K : Type} [Field K] [Fintype K] {n q batch b μ ρ : ℕ} {R : Subalgebra K (Fin n → K)⸨X⸩}
  {x : (Fin n → K)⸨X⸩} {H : ℕ → (Fin n → K)⸨X⸩}

/-- `H` differs from a member of `R` by a series that vanishes to order `μ`. -/
def Near (R : Subalgebra K (Fin n → K)⸨X⸩) (μ : ℕ) (H : (Fin n → K)⸨X⸩) : Prop :=
  ∃ f ∈ R, DegreeLE (-μ) (H - f)

/-- The Frobenius map multiplies the precision of an approximation by `q`. -/
private theorem degreeLE_error (hq : FrobeniusPower K q) (degree : DegreeLE b x) {f : ℕ → (Fin n → K)⸨X⸩}
    (near : ∀ i < batch, DegreeLE (-μ) (H i - f i)) (enough : ρ + batch * b ≤ q * μ) :
    DegreeLE (-ρ) (∑ i ∈ range batch, x ^ i * H i ^ q - ∑ i ∈ range batch, x ^ i * f i ^ q) := by
  rw [← sum_sub_distrib]
  refine .sum fun i hi => ?_
  rw [mem_range] at hi
  rw [← mul_sub, ← hq.hom_apply, ← hq.hom_apply, ← map_sub, hq.hom_apply]
  refine ((degree.pow i).mul ((near i hi).pow q)).mono ?_
  have : (ρ + i * b : ℤ) ≤ q * μ := by exact_mod_cast le_trans (by gcongr) enough
  linarith

/-- `x` is a function of bounded degree, and merging with `x` hides no poles at the zeros of `δ`. -/
private structure IsSecond (R : Subalgebra K (Fin n → K)⸨X⸩) (x : (Fin n → K)⸨X⸩) : Prop where
  mem : x ∈ R
  degree : DegreeLE (5 * Fintype.card K : ℕ) x
  faithful : ∀ q (f : ℕ → (Fin n → K)⸨X⸩), (∀ i < q, branch K v ^ 2 * f i ∈ R) → merge q x f ∈ R → ∀ i < q, f i ∈ R

/-- Take a function with simple zeros at the zeros of `δ`, and reduce its degree by division with remainder. -/
private theorem IsTame.exists_second (hR : IsTame R) : ∃ x, IsSecond R x := by
  obtain ⟨D, eq⟩ : ∃ D : R, D.val = branch K v ^ 2 := ⟨branch K ⟨v, hR.v_mem⟩ ^ 2, rfl⟩
  have monic : Leading (2 * Fintype.card K : ℕ) 1 D.val := eq ▸ leading_branch_pow 2
  have unit := monic.isUnit isUnit_one
  have := (hR.card_quotient_le monic).1
  obtain ⟨ϖ, uniformizer⟩ := exists_uniformizer (δ := D)
    (fun _ _ same => Subtype.ext (unit.mul_left_cancel (congrArg Subtype.val same))) fun g bounded => by
      obtain ⟨w, quotient⟩ : D.val ∣ g.val := unit.dvd
      refine ⟨⟨w, hR.normal w fun i => ?_⟩, Subtype.ext quotient⟩
      obtain ⟨r, multiple⟩ := bounded i
      have multiple : D.val * g.val ^ i = D.val ^ i * r.val := congrArg Subtype.val multiple
      rw [← eq, (unit.pow i).mul_left_cancel (b := D * w ^ i) (c := r) (by rw [← multiple, quotient]; ring)]
      exact r.2
  obtain ⟨r, mem, small⟩ := hR.division (leading_branch_pow 4) ϖ
  have value : (ϖ + D ^ 2 * -⟨r, mem⟩ : R).val = ϖ.val - branch K v ^ 4 * r := by
    change ϖ.val + D.val ^ 2 * -r = _
    rw [eq]
    ring
  refine ⟨_, (ϖ + D ^ 2 * -⟨r, mem⟩ : R).2, value ▸ small.mono (by omega), fun q f poles regular i hi => ?_⟩
  choose! g numerator using fun i (hi : i < q) => (⟨⟨_, poles i hi⟩, by rw [eq]⟩ : ∃ g : R, g.val = D.val * f i)
  obtain ⟨s, multiple⟩ := uniformizer (-⟨r, mem⟩) q g ⟨⟨_, regular⟩, Subtype.ext <| by
    refine (map_sum R.val _ _).trans (.trans (sum_congr rfl fun k hk => ?_) (pow_mul_merge _ D.val f).symm)
    exact congrArg (_ * · ^ q) (numerator k (mem_range.1 hk))⟩ i hi
  rw [unit.mul_left_cancel ((numerator i hi).symm.trans (congrArg Subtype.val multiple))]
  exact s.2

/-- The converse, for a full batch. Here `x` is the second separating element. -/
private theorem IsTame.near_of_merged (hR : IsTame R) (hq : FrobeniusPower K q) (second : IsSecond R x)
    (precise : 7 * Fintype.card K < μ) (lower : q * μ < ρ + q) (first : Near R ρ (merge q v H))
    (other : Near R ρ (merge q x H)) : ∀ i < q, Near R μ (H i) := by
  have large := Fintype.one_lt_card (α := K)
  obtain ⟨F, regular, near⟩ := first
  obtain ⟨F', regular', near'⟩ := other
  -- The series are near the sections of the first function.
  have sections (i : ℕ) (hi : i < q) : DegreeLE (-μ) (H i - sectionOf q i F) := by
    rw [← merge_sectionOf hq F, merge_sub hq] at near
    have : (q * μ : ℤ) < ρ + q := by exact_mod_cast lower
    simpa only [sectionOf_merge hq hi] using near.sectionOf (i := i) (e := -μ) hq (by linarith [Int.natCast_nonneg i])
  have poles (i : ℕ) (hi : i < q) := hR.sections q hq i hi F regular
  -- So these sections merge, with `x` in place of `v`, into the second function.
  suffices equal : (merge q x fun i => sectionOf q i F) = F' from
    fun i hi => ⟨_, second.faithful q _ poles (equal ▸ regular') i hi, sections i hi⟩
  have room : 2 * q * Fintype.card K + q + q * (5 * Fintype.card K) ≤ q * μ :=
    le_of_eq_of_le (by ring) (Nat.mul_le_mul_left q (show 7 * Fintype.card K + 1 ≤ μ from precise))
  have error := (near'.mono (e := -(2 * q * Fintype.card K + 1 : ℕ)) (by omega)).sub
    (degreeLE_error hq second.degree sections (by have := hq.pos; omega))
  rw [merge, sub_sub_sub_cancel_left] at error
  -- Their difference vanishes at the rational points even after its denominator is cleared.
  refine sub_eq_zero.1 (((leading_branch_pow (2 * q)).isUnit isUnit_one).mul_left_cancel ?_)
  rw [mul_zero]
  refine hR.discrete _ ?_ (((leading_branch_pow _).1.mul error).mono (by omega))
  rw [mul_sub, pow_mul, pow_mul_merge]
  exact sub_mem (R.sum_mem fun i hi => mul_mem (pow_mem second.mem i) (pow_mem (poles i (mem_range.1 hi)) q))
    (mul_mem ((branch K (⟨v, hR.v_mem⟩ : R) ^ 2) ^ q).2 regular')

/-- **Change of multiplicity.** A batch of conditions of precision `μ` is equivalent to two conditions of a precision
`ρ` close to `q μ`. -/
theorem IsTame.change_of_multiplicity (hR : IsTame R) (hq : FrobeniusPower K q) (precise : 7 * Fintype.card K < μ)
    (lower : q * μ < ρ + q) (upper : ρ + batch * (5 * Fintype.card K) ≤ q * μ) :
    ∃ x : ℕ → (Fin n → K)⸨X⸩, (∀ k, DegreeLE (5 * Fintype.card K : ℕ) (x k)) ∧ ∀ H : ℕ → (Fin n → K)⸨X⸩,
      (∀ i < batch, Near R μ (H i)) ↔ ∀ k < 2, Near R ρ (∑ i ∈ range batch, x k ^ i * H i ^ q) := by
  have large := Fintype.one_lt_card (α := K)
  obtain ⟨x, second⟩ := hR.exists_second
  have both (k : ℕ) : (if k = 0 then v else x) ∈ R ∧ DegreeLE (5 * Fintype.card K : ℕ) (if k = 0 then v else x) := by
    split_ifs
    exacts [⟨hR.v_mem, leading_v.1.mono (by omega)⟩, ⟨second.mem, second.degree⟩]
  refine ⟨_, fun k => (both k).2, fun H => ⟨fun near k _ => ?_, fun merged i hi => ?_⟩⟩
  · choose! f regular near using near
    exact ⟨_, R.sum_mem fun i hi => mul_mem (pow_mem (both k).1 i) (pow_mem (regular i (mem_range.1 hi)) q),
      degreeLE_error hq (both k).2 near upper⟩
  -- For the converse, fill the batch up with zeros.
  have short : batch ≤ q := by
    have := Nat.le_mul_of_pos_right batch (show 0 < 5 * Fintype.card K by omega)
    omega
  have padded (x) : ∑ i ∈ range batch, x ^ i * H i ^ q = merge q x fun i => if i < batch then H i else 0 := by
    rw [merge, ← sum_subset (range_subset_range.2 short) fun i _ out => by simp [mem_range.not.1 out, hq.pos.ne']]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  simp only [padded] at merged
  simpa only [ite_eq_left hi] using
    hR.near_of_merged hq second precise lower (merged 0 (by omega)) (merged 1 (by omega)) i (by omega)

end RigidMatrices.Curve
