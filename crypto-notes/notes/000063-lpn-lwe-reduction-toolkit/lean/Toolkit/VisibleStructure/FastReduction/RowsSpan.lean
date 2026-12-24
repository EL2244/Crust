import Toolkit.VisibleStructure.FastReduction.Sylvester
/-!
# The rows of the matrices `G Fⁱ` usually span

If they do not, then `G` vanishes on `v, F v, …, F ^ (ℓ - 1) v` for some nonzero `v` over the residue field. Either these
vectors are independent, or they span a subspace that `F` preserves. A union bound shows that each case is unlikely.
-/
namespace Toolkit.SymmetricBlocks
noncomputable section
open Classical Law Matrix Factoring
open Fintype (card)
variable {K : Type} [Field K] [Fintype K] {d g j ℓ : ℕ}

/-- The matrix with the columns `v, F v, …, F ^ (j - 1) v`. -/
def orbit (F : Mat K d d) (v : Fin d → K) (j : ℕ) : Mat K d j := of fun x i => (F ^ i.val *ᵥ v) x

/-- The columns of `V` moved one place to the left, followed by the combination `V c`. -/
def advance (V : Mat K d j) (c : Fin j → K) : Mat K d j :=
  of fun x i => if inside : i.val + 1 < j then V x ⟨_, inside⟩ else (V *ᵥ c) x

/-- A new vector outside the span of the earlier ones keeps the columns independent. -/
theorem orbit_grows {F : Mat K d d} {v : Fin d → K} (independent : LeftInvertible (orbit F v j))
    (outside : ¬ ∃ c, orbit F v j *ᵥ c = F ^ j *ᵥ v) : LeftInvertible (orbit F v (j + 1)) := by
  refine leftInvertible_iff.2 fun c zero => ?_
  have split : orbit F v j *ᵥ (fun i => c i.castSucc) + c (.last j) • (F ^ j *ᵥ v) = 0 := by
    rw [← zero]; ext x
    exact ((Fin.sum_univ_castSucc fun i => orbit F v (j + 1) x i * c i).trans (congrArg _ (mul_comm _ _))).symm
  have last : c (.last j) = 0 := by_contra fun nonzero => outside ⟨(- (c (.last j))⁻¹) • fun i => c i.castSucc, by
    rw [mulVec_smul, eq_neg_of_add_eq_zero_left split]; simp [smul_smul, nonzero]⟩
  rw [last, zero_smul, add_zero] at split
  exact funext (Fin.lastCases last (congrFun (independent.eq_zero _ split)))

/-- The orbit of a nonzero vector stays independent for `ℓ` steps, or closes up after `j` steps. -/
theorem orbit_closes (F : Mat K d d) {v : Fin d → K} (nonzero : v ≠ 0) (ℓ : ℕ) :
    LeftInvertible (orbit F v ℓ) ∨
      ∃ j < ℓ, j ≠ 0 ∧ LeftInvertible (orbit F v j) ∧ ∃ c, F * orbit F v j = advance (orbit F v j) c := by
  induction ℓ with
  | zero => exact .inl (leftInvertible_iff.2 fun _ _ => Subsingleton.elim _ _)
  | succ ℓ ih =>
    rcases ih.symm with ⟨j, early, closed⟩ | independent
    · exact .inr ⟨j, by omega, closed⟩
    by_cases inside : ∃ c, orbit F v ℓ *ᵥ c = F ^ ℓ *ᵥ v
    · obtain ⟨c, combination⟩ := inside
      refine .inr ⟨ℓ, by omega, ?_, independent, c, Matrix.ext fun x i => ?_⟩
      · rintro rfl
        rw [Subsingleton.elim c 0, mulVec_zero, pow_zero, one_mulVec] at combination
        exact nonzero combination.symm
      · show (F *ᵥ (F ^ i.val *ᵥ v)) x = _
        rw [mulVec_mulVec, ← pow_succ', advance, of_apply]
        split
        · rfl
        · rw [combination, show i.val + 1 = ℓ by omega]
    · exact .inl (orbit_grows independent inside)

/-- `G` rarely vanishes on a long orbit: that is `ℓ g` conditions, against `d` degrees of freedom for `v`. -/
theorem pr_long_orbit {s : ℕ} (long : d + s ≤ g * ℓ) :
    ((unif (Mat K d d × Mat K g d)).pr fun x => ∃ v, LeftInvertible (orbit x.1 v ℓ) ∧ x.2 * orbit x.1 v ℓ = 0)
      ≤ (card K : ℝ)⁻¹ ^ s := by
  have one_le : (1 : ℝ) ≤ card K := by exact_mod_cast Fintype.card_pos
  refine (pr_exists_le_card_mul_const _ (p := (card K : ℝ)⁻¹ ^ (d + s)) fun v => ?_).trans_eq (by simp [pow_add])
  rw [← ex_ind, ex_unif_pair]
  simp only [ind_and, ex_const_mul, ex_ind]
  refine ex_le_const _ fun F => ind_mul_le (by positivity) fun independent => ?_
  rw [independent.pr_mul, Fintype.card_fin, Fintype.card_fin, ← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ one_le) long

/-- `G` rarely vanishes on an orbit that closes up after `j` steps: that is `(d + g) j` conditions, against `(d + 1) j`
degrees of freedom. -/
theorem pr_closed_orbit {s : ℕ} (hg : g = s + 1) :
    ((unif (Mat K d d × Mat K g d)).pr fun x =>
        ∃ y : Mat K d j × (Fin j → K), LeftInvertible y.1 ∧ x.1 * y.1 = advance y.1 y.2 ∧ x.2 * y.1 = 0)
      ≤ ((card K : ℝ)⁻¹ ^ s) ^ j := by
  have pos : (0 : ℝ) < card K := Nat.cast_pos.2 Fintype.card_pos
  refine (pr_exists_le_card_mul_const _ (p := ((card K : ℝ) ^ (d * j))⁻¹ * ((card K : ℝ) ^ (g * j))⁻¹)
    fun y => ?_).trans_eq ?_
  · rw [← ex_ind, ex_unif_pair]
    simp only [ind_and, ex_const_mul, ex_mul_const, ex_ind]
    exact ind_mul_le (by positivity) fun independent => by simp only [independent.pr_mul, Fintype.card_fin, le_refl]
  · rw [Fintype.card_prod, Nat.cast_mul, ← Nat.card_eq_fintype_card, card_matrix, Fintype.card_fun, ← pow_mul, inv_pow, hg,
      add_one_mul, pow_add]
    simp only [Fintype.card_fin, Nat.cast_pow]
    field_simp

/-- Over a field of `ρ` elements, the rows fail to span with probability at most `3 ρ ^ (1 - g)`. -/
theorem pr_not_spanning_field {s : ℕ} (hg : g = s + 1) (pos : s ≠ 0) (long : d + s ≤ g * ℓ) :
    ((unif (Mat K d d × Mat K g d)).pr fun x => ¬ LeftInvertible (krylov ℓ x.1 x.2)) ≤ 3 * (card K : ℝ)⁻¹ ^ s := by
  have half : (card K : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (residue_field K).two_le
  have nonneg : 0 ≤ (card K : ℝ)⁻¹ ^ s := by positivity
  have small : (card K : ℝ)⁻¹ ^ s ≤ 2⁻¹ := (pow_le_of_le_one (by positivity) (by linarith) pos).trans half
  have series : ∑ j ∈ Finset.Ico 1 ℓ, ((card K : ℝ)⁻¹ ^ s) ^ j ≤ 2 * (card K : ℝ)⁻¹ ^ s := by
    refine (geom_sum_Ico_le_of_lt_one nonneg (by linarith)).trans ?_
    rw [pow_one, div_le_iff₀ (by linarith)]
    linarith [mul_le_mul_of_nonneg_left small nonneg]
  have closed := (pr_exists_mem_le _ (Finset.Ico 1 ℓ) _).trans
    ((Finset.sum_le_sum fun j _ => pr_closed_orbit (K := K) (d := d) (j := j) hg).trans series)
  have either := (pr_or_le _ _ _).trans (add_le_add (pr_long_orbit long) closed)
  refine (pr_mono _ fun x dependent => ?_).trans (either.trans_eq (by ring))
  simp only [leftInvertible_iff (X := krylov ℓ x.1 x.2), not_forall] at dependent
  obtain ⟨v, zero, nonzero⟩ := dependent
  have vanishes (j : ℕ) (short : j ≤ ℓ) : x.2 * orbit x.1 v j = 0 := Matrix.ext fun row i => by
    show (x.2 *ᵥ (x.1 ^ i.val *ᵥ v)) row = 0
    rw [mulVec_mulVec]
    exact congrFun zero (⟨i, by omega⟩, row)
  rcases orbit_closes x.1 nonzero ℓ with independent | ⟨j, early, late, independent, c, closes⟩
  · exact .inl ⟨v, independent, vanishes ℓ le_rfl⟩
  · exact .inr ⟨j, Finset.mem_Ico.2 ⟨by omega, early⟩, (_, c), independent, closes, vanishes j early.le⟩

/-- The same holds over a local ring with residue size `ρ`. -/
theorem pr_not_spanning {R : Type} [CommRing R] [Finite R] {ρ : ℕ} (res : LocalWithResidue R ρ) (two_le : 2 ≤ g)
    (long : d + g ≤ g * ℓ) :
    ((unif (Mat R d d × Mat R g d)).pr fun x => ¬ LeftInvertible (krylov ℓ x.1 x.2)) ≤ 3 * (ρ : ℝ)⁻¹ ^ (g - 1) := by
  obtain ⟨K, _, _, φ, rfl, onto, units⟩ := res.exists_field
  have map_krylov (F : Mat R d d) (G : Mat R g d) : krylov ℓ (F.map φ) (G.map φ) = (krylov ℓ F G).map φ := by
    have powers (i : ℕ) : (G * F ^ i).map φ = G.map φ * F.map φ ^ i :=
      Matrix.map_mul.trans (congrArg _ (map_pow φ.mapMatrix F i))
    simp only [krylov, ← powers]
    rfl
  refine le_of_eq_of_le ?_ (pr_not_spanning_field (d := d) (g := g) (ℓ := ℓ) (by omega) (by omega) (by omega))
  rw [← ex_ind, ← ex_ind, ex_unif_pair, ex_unif_pair, ← ex_residue onto]
  refine ex_congr _ fun F => ?_
  rw [← ex_residue onto]
  simp only [map_krylov, leftInvertible_map units]

end
end Toolkit.SymmetricBlocks
