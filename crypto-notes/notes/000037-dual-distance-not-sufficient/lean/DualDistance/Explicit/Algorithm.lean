import DualDistance.Explicit.Algorithm.Listing
import DualDistance.Explicit.Algorithm.Numbering
import DualDistance.Explicit.Multipliers
import DualDistance.RankTests
import Shared.Algebra.Codes.Dual
import Shared.Complexity.PolyTime.Search.Echelon

/-!
# The system and its test take polynomial time

The paper says this in one sentence: the group can be listed, and a basis of the multipliers found by linear algebra, in
polynomial time. The multipliers are the solutions of a bounded number of linear conditions on each star, so Gaussian
elimination finds them, and a second elimination finds the rank of the syndrome matrix.
-/

noncomputable section
namespace DualDistance
open Complexity Cryptography Finset Matrix
variable {F : Type} [Field F]

/-- The number of equations is the first part of the code of a system. -/
theorem polyTime_M {S : ℕ → System} (h : PolyTime S) : PolyTime fun n => (S n).M := PTime.polyTime (PTree.fst h.ptime)

/-! ## Finding the multipliers -/

section Checks
variable {ι U κ : Type} [Fintype U]

/-- The linear conditions `H`, imposed on the star of every equation in every direction. -/
def localChecks {M : ℕ} (next : Fin M → ι → U → Fin M) (H : κ → U → F) : Matrix (Fin M × ι × κ) (Fin M) F :=
  .of fun c e => ∑ p with next c.1 c.2.1 p = e, H c.2.2 p

theorem localChecks_mulVec {M : ℕ} (next : Fin M → ι → U → Fin M) (H : Matrix κ U F) (β : Fin M → F)
    (c : Fin M × ι × κ) : (localChecks next H *ᵥ β) c = (H *ᵥ fun p => β (next c.1 c.2.1 p)) c.2.2 := by
  simp only [localChecks, mulVec, dotProduct, of_apply, sum_filter, sum_mul]
  rw [sum_comm]
  simp

theorem polyTime_localChecks [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] [Coded U] {M : ℕ → ℕ}
    {next : ∀ n, Fin (M n) → ι → U → Fin (M n)} (size : PolyTime M) (moves : PolyTime next) (H : κ → U → F) :
    PolyTime fun n => localChecks (next n) H := by
  polytime

variable [Group U]

theorem CosetSystem.tannerCode_ofParityCheck {G : Type} [Group G] {σ : ι → U →* G} (S : CosetSystem σ)
    (H : Matrix κ U F) : S.tannerCode (.ofParityCheck H) = .ofParityCheck (localChecks S.next H) := by
  ext β
  change (∀ d g, H *ᵥ _ = 0) ↔ localChecks S.next H *ᵥ β = 0
  simp only [funext_iff, localChecks_mulVec, Prod.forall, next, Pi.zero_apply, S.equation.surjective.forall]
  exact forall_comm

/-- Vectors whose coordinates span the multipliers are found in polynomial time. -/
theorem CosetSystem.Computed.exists_multipliers [Fintype F] [Coded F] [Fintype ι] [Coded ι] [Coded U] {G : ℕ → Type}
    [∀ n, Group (G n)] {σ : ∀ n, ι → U →* G n} {S : ∀ n, CosetSystem (σ n)} (h : Computed S) (C : LinearCode F U) :
    ∃ u : ∀ n, Matrix (Fin (S n).M) (Fin (S n).M) F, PolyTime u ∧ ∀ n, multipliers (u n) = (S n).tannerCode C := by
  classical
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le C.dim_le_card
  obtain ⟨H, rfl, -⟩ := C.exists_parityCheck hk.symm
  have size := polyTime_M h.system
  have checks := polyTime_localChecks size h.moves H
  refine ⟨fun n => kernelProjection (localChecks (S n).next H),
    (PTime.kernelProjection (by polytime) (by polytime) checks.ptime).polyTime, fun n => ?_⟩
  rw [tannerCode_ofParityCheck]
  refine le_antisymm ?_ fun β hβ => ⟨β, kernelProjection_mulVec (localChecks (S n).next H) hβ⟩
  rintro _ ⟨x, rfl⟩
  change _ *ᵥ kernelProjection _ *ᵥ x = 0
  rw [mulVec_mulVec, mul_kernelProjection, zero_mulVec]

end Checks

/-! ## Running the test -/

/-- With computed vectors, the rank of the syndrome matrix is compared with `τ M` in polynomial time. -/
theorem efficient_rank_syndrome_le [Fintype F] [Coded F] {M : ℕ → ℕ} {u : ∀ n, Fin (M n) → Fin (M n) → F}
    (size : PolyTime M) (vectors : PolyTime u) (τ : ℚ) :
    Efficient fun n (y : Str (M n)) => decide ((syndrome (u n) (u n) y).rank ≤ (τ : ℝ) * M n) := by
  have integers (k M : ℕ) : k ≤ (τ : ℝ) * M ↔ (k * τ.den : ℤ) ≤ τ.num * M := by
    rw [Rat.cast_def, div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.2 τ.den_pos)]
    norm_cast
  simp only [Efficient, integers, syndrome, vecMulVec]
  polytime

/-- A rank test whose vectors are computed needs no advice. A machine cannot hold an arbitrary real threshold, so it
uses a rational one between `η'` and `η`. -/
theorem Separates.uniformlyEasy [Fintype F] [Coded F] [CharP F 2] {S : ℕ → System} {B : ∀ n, LinearCode F (Fin (S n).M)}
    {η η' : ℝ} (h : Separates S η fun n y => syndromeRank (B n) (B n) y ≤ η * (S n).M)
    (test : ∀ n, (S n).IsRankTest (B n) (B n)) (explicit : PolyTime S)
    (vectors : ∃ u : ∀ n, Fin (S n).M → Fin (S n).M → F, PolyTime u ∧ ∀ n, multipliers (u n) = B n) (hη : η' < η) :
    UniformlyEasy S η' := by
  obtain ⟨u, computed, spans⟩ := vectors
  obtain ⟨τ, above, below⟩ := exists_rat_btwn hη
  obtain ⟨δ, hδ, rare⟩ := h.sound
  refine ⟨_, efficient_rank_syndrome_le (polyTime_M explicit) computed τ, ?_⟩
  simp only [decide_eq_true_eq, rank_syndrome, spans]
  refine ⟨fun n s flips few => ?_, δ, hδ, fun n => (Law.pr_mono _ fun y small => ?_).trans (rare n)⟩
  · exact ((Nat.cast_le.2 ((test n).syndromeRank_le s flips)).trans few).trans (by gcongr)
  · exact small.trans (by gcongr)

variable (F) in
/-- **The family is explicit.** In some numbering the systems are written down in polynomial time, and a rank test whose
multipliers are given by a fixed condition `C` on each star is carried out by one machine. -/
theorem Explicit.exists_explicit (r : ℕ) [Fintype F] [SquareField F r] :
    ∃ S : ∀ n, Unrolled F r (depth n), (PolyTime fun n => (S n).toSystem) ∧
      ∀ (C : LinearCode F (Curve F r)) (η : ℝ), (∀ n, (S n).IsRankTest ((S n).tannerCode C) ((S n).tannerCode C)) →
        (Separates (fun n => (S n).toSystem) η fun n y =>
          syndromeRank ((S n).tannerCode C) ((S n).tannerCode C) y ≤ η * (S n).M) →
        ∀ η' < η, UniformlyEasy (fun n => (S n).toSystem) η' := by
  let _ : Coded F := .comap (Fintype.equivFin F) (Equiv.injective _)
  obtain ⟨S, computed⟩ := CosetSystem.exists_computed (σ := fun n => move F r (depth n)) (listed_group F r)
    (ptime_move F r) fun n => move_injective (one_le_two.trans (two_le_depth n))
  exact ⟨S, computed.system, fun C η test separates η' =>
    separates.uniformlyEasy test computed.system (computed.exists_multipliers C)⟩

end DualDistance
