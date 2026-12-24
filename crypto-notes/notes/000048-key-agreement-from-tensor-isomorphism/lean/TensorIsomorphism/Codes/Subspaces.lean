import Shared.LinearAlgebra.RankNormalForm
import TensorIsomorphism.Basic.Adversaries
import TensorIsomorphism.Codes.Ladder

/-!
# From matrices to codes and back

A uniform matrix of full rank is a uniform basis of a uniform code. So the assumption on codes is exactly the assumption
on matrices of full rank, and three matrices have to be conditioned on having full rank: one in `(M, [M])` and two in
`(M, M')`.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Matrix LinearCode

variable {F : GF} {k n : ℕ}

/-! ## Bases of a code -/

theorem dim_ofGenerator (M : Mat F k n) : (ofGenerator M).dim = M.rank := (rank_eq_finrank_span_row M).symm

theorem ofGenerator_unit_mul (R : GLn F k) (M : Mat F k n) : ofGenerator (R.val * M) = ofGenerator M :=
  (span_rows_eq_iff.2 ⟨R, rfl⟩).symm

theorem ofGenerator_mul_monomial (M : Mat F k n) (Q : Monomial F n) :
    ofGenerator (M * Q.matrix) = maskCode Q (ofGenerator M) := by
  rw [maskCode, ofGenerator, ofGenerator, Submodule.map_span, ← Set.range_comp]
  rfl

theorem dim_maskCode (Q : Monomial F n) (C : LinearCode F (Fin n)) : (maskCode Q C).dim = C.dim :=
  (Submodule.equivMapOfInjective _ Q.vecMul_injective C).finrank_eq.symm

theorem ofGenerator_echelonBasis {C : LinearCode F (Fin n)} (h : C.dim = k) : ofGenerator (echelonBasis C k) = C :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 (echelonBasis_mem C)))
    (((dim_ofGenerator _).trans (rank_echelonBasis h.ge)).trans h.symm)

/-- Every basis of a code comes from the echelon basis by a row operation. -/
theorem exists_eq_mul_echelonBasis {M : Mat F k n} (h : M.rank = k) :
    ∃ R : GLn F k, M = R.val * echelonBasis (ofGenerator M) k :=
  span_rows_eq_iff.1 (ofGenerator_echelonBasis ((dim_ofGenerator M).trans h))

/-! ## Random bases of random codes -/

/-- A uniform matrix of full rank. -/
def fullRank (F : GF) (k n : ℕ) : Law (Mat F k n) := (unif (Mat F k n)).cond (·.rank = k)

/-- A uniform basis of a code of dimension `k`. -/
def randomBasis (k : ℕ) (C : LinearCode F (Fin n)) : Law (Mat F k n) := law fun R : GLn F k => R.val * echelonBasis C k

theorem randomBasis_ofGenerator {M : Mat F k n} (h : M.rank = k) :
    randomBasis k (ofGenerator M) = law fun R : GLn F k => R.val * M := by
  obtain ⟨R₀, eq⟩ := exists_eq_mul_echelonBasis h
  refine (law_comp (law_mul_right R₀) _).symm.trans (law_congr fun R => ?_)
  rw [Units.val_mul, Matrix.mul_assoc, ← eq]

theorem pr_fullRank_pos (lt : k < n) : 0 < (unif (Mat F k n)).pr (·.rank = k) := by
  have rare := (pr_rank_ne_le (F := F) lt.le).trans (F.inv_pow_le_half (by omega))
  rw [Law.pr_not] at rare
  linarith

theorem dim_of_mem_support (lt : k < n) {C : LinearCode F (Fin n)} (mem : C ∈ (randomCode F k n).support) : C.dim = k :=
  let ⟨M, full⟩ := Law.exists_of_pr_pos _ (pr_fullRank_pos (F := F) lt)
  have some : ∃ C : LinearCode F (Fin n), C.dim = k := ⟨_, (dim_ofGenerator M).trans full⟩
  ((Law.mem_support_cond (pr_unif_pos some)).1 mem).2

/-- The matrices of full rank correspond to the pairs of a code and a row operation. -/
theorem randomCode_bind_randomBasis (lt : k < n) : (randomCode F k n).bind (randomBasis k) = fullRank F k n := by
  obtain ⟨M₀, full⟩ := Law.exists_of_pr_pos _ (pr_fullRank_pos (F := F) lt)
  have : Nonempty {M : Mat F k n // M.rank = k} := ⟨⟨M₀, full⟩⟩
  have : Nonempty {C : LinearCode F (Fin n) // C.dim = k} := ⟨⟨_, (dim_ofGenerator M₀).trans full⟩⟩
  let basis (p : {C : LinearCode F (Fin n) // C.dim = k} × GLn F k) : {M : Mat F k n // M.rank = k} :=
    ⟨p.2.val * echelonBasis p.1.val k, (rank_unit_mul ..).trans (rank_echelonBasis p.1.2.ge)⟩
  have spans (p) : ofGenerator (basis p).val = p.1.val :=
    (ofGenerator_unit_mul ..).trans (ofGenerator_echelonBasis p.1.2)
  have bijective : basis.Bijective := by
    refine ⟨fun ⟨C, R⟩ ⟨C', R'⟩ eq => ?_, fun ⟨M, h⟩ => ?_⟩
    · obtain rfl : C = C' := Subtype.ext (by rw [← spans (C, R), eq, spans])
      obtain ⟨B, inverse⟩ := rank_eq_card_height_iff_exists_right_inverse.1
        ((rank_echelonBasis C.2.ge).trans (Fintype.card_fin k).symm)
      have same := congrArg (fun M : {M : Mat F k n // M.rank = k} => M.val * B) eq
      simp only [basis, Matrix.mul_assoc, inverse, Matrix.mul_one] at same
      exact Prod.ext rfl (Units.ext same)
    · obtain ⟨R, eq⟩ := exists_eq_mul_echelonBasis h
      exact ⟨(⟨_, (dim_ofGenerator M).trans h⟩, R), Subtype.ext eq.symm⟩
  rw [randomCode, fullRank, unif_cond_eq_law, unif_cond_eq_law, ← law_comp (law_bijective bijective), law_prod]
  rfl

theorem fullRank_map_ofGenerator (lt : k < n) : (fullRank F k n).map ofGenerator = randomCode F k n := by
  rw [← randomCode_bind_randomBasis lt, Law.bind_map]
  refine (Law.bind_congr_support _ fun C mem => ?_).trans (Law.bind_pure _)
  simp only [randomBasis, law_map, ofGenerator_unit_mul,
    ofGenerator_echelonBasis (dim_of_mem_support lt mem), law_const]

/-- Random bases of a code and of its image are a matrix of full rank and a masked copy of it. -/
theorem maskedPair_bind_randomBasis (lt : k < n) :
    ((maskedPair (randomCode F k n) maskCode).bind fun p => (randomBasis k p.1).prod (randomBasis k p.2)) =
      maskedPair (fullRank F k n) maskMatrix := by
  rw [← randomCode_bind_randomBasis lt, maskedPair, maskedPair, Law.bind_bind, Law.bind_bind]
  refine Law.bind_congr_support _ fun C hC => Law.ext' fun φ => ?_
  have dim := dim_of_mem_support lt hC
  have image (R : GLn F k) (Q : Monomial F n) :
      randomBasis k (maskCode Q C) = law fun R' => maskMatrix (R', Q) (R.val * echelonBasis C k) := by
    have spans : ofGenerator (R.val * echelonBasis C k * Q.matrix) = maskCode Q C := by
      rw [ofGenerator_mul_monomial, ofGenerator_unit_mul, ofGenerator_echelonBasis dim]
    rw [← spans, randomBasis_ofGenerator (by rw [← dim_ofGenerator, spans, dim_maskCode, dim])]
    simp only [maskMatrix_eq, Matrix.mul_assoc]
  simp only [Law.ex_bind, Law.ex_map, Law.ex_prod]
  rw [Law.ex_comm]
  refine (unif (GLn F k)).ex_congr fun R => ?_
  simp only [Law.ex_pure, image R, ex_law]
  rw [ex_unif_pair (Ξ := GLn F k), Law.ex_comm]

/-! ## The two reductions -/

variable {𝒜 : Adversaries} {S S' t : ℕ} {ε δ : ℝ}

/-- Changing the distribution of the objects by `δ` changes the advantage by at most `3 δ`. -/
theorem MasksHide.of_close {X G : Type} [Bits X] [Finite G] [Nonempty G] {μ ν : Law X} {mask : G → X → X}
    (h : MasksHide 𝒜 ν mask S ε) (close : Close δ μ ν) : MasksHide 𝒜 μ mask S (ε + 3 * δ) :=
  (((Adversaries.CannotTell.of_close (close.bind_left _)).trans h).trans
    (.of_close (close.prod close).symm)).mono le_rfl (by linarith)

theorem close_fullRank (le : k ≤ n) : Close (1 / F.q ^ (n - k)) (unif (Mat F k n)) (fullRank F k n) :=
  (close_cond _ _).mono (pr_rank_ne_le le)

/-- Bases of two codes, from two row operations. -/
def twoBases (R : GLn F k × GLn F k) (C : LinearCode F (Fin n) × LinearCode F (Fin n)) : Mat F k n × Mat F k n :=
  (R.1.val * echelonBasis C.1 k, R.2.val * echelonBasis C.2 k)

/-- The codes that two matrices generate. -/
def twoCodes (M : Mat F k n × Mat F k n) : LinearCode F (Fin n) × LinearCode F (Fin n) :=
  (ofGenerator M.1, ofGenerator M.2)

/-- A distinguisher of matrices is given random bases of the two codes. -/
theorem DCE.on_matrices (h : DCE 𝒜 F k n S' ε) (lt : k < n)
    (circuit : ∀ R, HasCirc (twoBases (F := F) (k := k) (n := n) R) t)
    (le : S + (9 * t + 4 * len (Mat F k n × Mat F k n)) ≤ S') :
    MasksHide 𝒜 (unif (Mat F k n)) maskMatrix S (ε + 3 * (1 / F.q ^ (n - k))) := by
  have draw (π : Law (LinearCode F (Fin n) × LinearCode F (Fin n))) :
      ((unif _).bind fun R => π.map (twoBases R)) = π.bind fun p => (randomBasis k p.1).prod (randomBasis k p.2) :=
    (Law.bind_comm ..).trans (π.bind_congr fun p => law_pair (fun R : GLn F k => R.val * echelonBasis p.1 k)
      fun R : GLn F k => R.val * echelonBasis p.2 k)
  have bases := Adversaries.CannotTell.bind (unif _) fun R => Adversaries.CannotTell.map h (circuit R) le
  have independent :
      (((randomCode F k n).prod (randomCode F k n)).bind fun p => (randomBasis k p.1).prod (randomBasis k p.2)) =
        (fullRank F k n).prod (fullRank F k n) := by
    simp only [Law.prod_bind, Law.bind_prod_right, Law.bind_prod_left, randomCode_bind_randomBasis lt]
  rw [draw, draw, maskedPair_bind_randomBasis lt, independent] at bases
  exact MasksHide.of_close bases (close_fullRank lt.le)

/-- A distinguisher of codes is given the row spaces of the two matrices. -/
theorem DCE.of_matrices (h : MasksHide 𝒜 (unif (Mat F k n)) maskMatrix S' ε) (lt : k < n)
    (circuit : HasCirc (twoCodes (F := F) (k := k) (n := n)) t)
    (le : S + (9 * t + 4 * len (LinearCode F (Fin n) × LinearCode F (Fin n))) ≤ S') :
    DCE 𝒜 F k n S (ε + 3 * (1 / F.q ^ (n - k))) := by
  have spans := Adversaries.CannotTell.map (h.of_close (close_fullRank lt.le).symm) circuit le
  have masked : (maskedPair (fullRank F k n) maskMatrix).map twoCodes =
      maskedPair ((fullRank F k n).map ofGenerator) maskCode :=
    (fullRank F k n).bind_congr fun M => Eq.trans
      (law_congr fun g => by simp only [twoCodes, maskMatrix_eq, ofGenerator_mul_monomial, ofGenerator_unit_mul])
      (law_snd (Ξ := GLn F k) fun Q => (ofGenerator M, maskCode Q (ofGenerator M)))
  rw [masked] at spans
  rw [DCE, ← fullRank_map_ofGenerator lt]
  exact spans

/-! ## Their size -/

local instance : Coded (LinearCode F (Fin n)) := .comap echelon echelon_injective

/-- Both reductions have polynomial size. -/
theorem matrices_iff_codes {α : Type} [Coded α] {F : α → GF} {k n : α → ℕ} (hF : PTime enc F) (hk : PTime enc k)
    (hn : PTime enc n) : ∃ W, PBound enc W ∧ ∀ a, k a < n a → ∀ ⦃𝒜 S S'⦄ ⦃ε : ℝ⦄, S + W a ≤ S' →
      let OnMatrices := MasksHide 𝒜 (unif (Mat (F a) (k a) (n a))) maskMatrix
      let OnCodes := DCE 𝒜 (F a) (k a) (n a)
      let ε' := ε + 3 * (1 / (F a).q ^ (n a - k a))
      (OnCodes S' ε → OnMatrices S ε') ∧ (OnMatrices S' ε → OnCodes S ε') := by
  have squares : Written fun a => Mat (F a) (n a) (n a) := ⟨inferInstance, by polytime⟩
  have matrices : Written fun a => Mat (F a) (k a) (n a) := ⟨inferInstance, by polytime⟩
  have codes : Written fun a => LinearCode (F a) (Fin (n a)) :=
    squares.comap (fun _ => echelon) fun _ => echelon_injective
  obtain ⟨_, twoMatrices⟩ := matrices.prod matrices
  obtain ⟨_, twoSubspaces⟩ := codes.prod codes
  have basis : PTime (ext enc fun a => LinearCode (F a) (Fin (n a))) fun p => echelonBasis p.2 (k p.1) :=
    ptime_echelonBasis hF.weaken hn.weaken hk.weaken PTree.self.snd
  have span : PTime (ext enc fun a => Mat (F a) (k a) (n a)) fun p => ofGenerator p.2 :=
    PTime.echelon (v := fun (p : Σ a, Mat (F a) (k a) (n a)) i j => p.2 i j) (by polytime) (by polytime) (by polytime)
      PTree.self.snd
  obtain ⟨s, hs, first⟩ :=
    hasCirc_seeded (fun a => twoBases (F := F a) (k := k a) (n := n a)) (by polytime) (by polytime)
    twoSubspaces twoMatrices
  obtain ⟨t, ht, second⟩ := PTime.hasCirc (f := fun a => twoCodes (F := F a) (k := k a) (n := n a)) (by polytime)
    twoMatrices twoSubspaces
  refine ⟨_, ((PBound.const 9).mul (hs.add ht)).add
    ((PBound.const 4).mul ((matrices.prod matrices).pbound_len.add (codes.prod codes).pbound_len)),
      fun a lt 𝒜 S S' ε le => ?_⟩
  refine ⟨fun h => DCE.on_matrices (S := S) h lt (first a) ?_, fun h => DCE.of_matrices (S := S) h lt (second a) ?_⟩ <;>
    omega

end TensorIsomorphism
