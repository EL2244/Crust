import RigidMatrices.Halving.System
import RigidMatrices.Round.RankReset

/-!
# Decomposed families

During a round, a family of the old system is held as `G + X Δ Y`. The verifier knows the sparse part `G`, and the thin
factors are packed, `k` at a time, into unknowns `X` and `Y` of the new system. These are the paper's decomposed
families. We call them registers, since programs will be run on them. They carry no rank or sparsity parameter, because
both are lowered after every operation.
-/

noncomputable section

namespace RigidMatrices.Round

open Finset Matrix

/-- What stays fixed during a round on matrices of order `2 ^ ν`. -/
structure Stage (K : Type) (φ : Format) (ν : ℕ) where
  /-- The number of places. -/
  n : ℕ
  /-- The new families have `2 ^ j` members, and the old ones `k = 2 ^ κ` times as many. -/
  (j κ : ℕ)
  /-- The size of the new system. -/
  (W V : ℕ)
  /-- The old equations are cut into this many batches, which are all treated alike and at the same time. -/
  batches : ℕ
  /-- The size of a program that generates a sparse family for each batch. -/
  (inputs steps : ℕ)
  /-- The parity checks of the codes. -/
  check : CodeName → Fin φ.length × Fin n → Fin φ.length × Fin n → K
  /-- The fixed sparse matrices. -/
  const : Fin φ.constants → KnownMatrix ν (Fin n → K)
  n_le : n ≤ (ν + 2) ^ 2
  j_le : j ≤ ν
  κ_le : 10000 * κ ≤ ν
  batches_le : batches ≤ steps
  inputs_pos : 0 < inputs
  inputs_le : 2 ^ κ * inputs ≤ steps
  steps_le : steps ≤ 2 ^ ν

/-- A stage for each input of the prover or the verifier. -/
abbrev Stages (K : Type) (φ : Format) (Γ : Type) [Context Γ] : Type := ∀ γ : Γ, Stage K φ (logOrder γ)

variable {K T : Type} [Field K] [Fintype T] {φ : Format} {ν : ℕ}

namespace Stage

instance [Finite K] : Data (Stage K φ ν) := .comap fun S =>
  (((S.j, S.κ), (S.W, S.V), S.batches, S.inputs, S.steps),
    (⟨S.n, S.check, S.const⟩ : Σ n, (CodeName → Fin φ.length × Fin n → Fin φ.length × Fin n → K) ×
      (Fin φ.constants → KnownMatrix ν (Fin n → K))))

variable (S : Stage K φ ν)

/-- The codes and the fixed matrices. -/
def tables : Tables K φ (2 ^ ν) S.n := ⟨S.check, fun c => (S.const c).toMatrix⟩

/-- A matrix whose entries have a value at each place. -/
protected abbrev Matrix : Type := Square (2 ^ ν) (Fin S.n → K)

/-- A sparse matrix that the verifier knows. -/
abbrev Known : Type := KnownMatrix ν (Fin S.n → K)

/-- A family of the new system. -/
abbrev NewFamily : Type := Family K ν S.n S.j

/-- A family of the old system, as `k` families of the new one. -/
abbrev OldFamily : Type := BitVec S.κ → S.NewFamily

/-- A sparse family of the old system that the verifier knows. -/
abbrev SparsePart : Type := BitVec S.κ → BitVec S.j → S.Known

end Stage

/-- A decomposed family. -/
structure Register (S : Stage K φ ν) where
  sparse : S.SparsePart
  /-- The packed factors. -/
  (left right : S.NewFamily)

/-- A register for each batch. -/
abbrev Stage.Registers (S : Stage K φ ν) : Type := Fin S.batches → Register S

variable {S : Stage K φ ν}

instance [Finite K] : Data (Register S) := .comap fun H => (H.sparse, H.left, H.right)

instance : Nonempty (Register S) := ⟨Classical.arbitrary _, 0, 0⟩

/-- The family that a register holds. -/
def Register.value (H : Register S) : S.OldFamily := fun σ ℓ => (H.sparse σ ℓ).toMatrix + H.left ℓ * Δ σ * H.right ℓ

/-! ## Decompositions at all places -/

/-- The sparsity `N ^ (1/33)` of one decomposition, times a bound on the number of places. -/
def sparsity (ν : ℕ) : ℕ := 2 ^ (ν / 33 + ν / 10000)

theorem sparsity_le (ν : ℕ) : sparsity ν ≤ 2 ^ (ν / 16) := Nat.pow_le_pow_right two_pos (by omega)

/-- `M` is a sparse matrix plus a product of factors of width `N / k²`. -/
def Splits {R : Type} [CommRing R] (κ : ℕ) (M : Square (2 ^ ν) R) : Prop :=
  ∃ G, Sparse (sparsity ν) G ∧
    ∃ (A : Matrix _ (Fin (2 ^ ν / 4 ^ κ)) R) (B : Matrix (Fin (2 ^ ν / 4 ^ κ)) _ R), M = G + A * B

/-- Decompositions at each of a few places make up one decomposition. -/
theorem splits_of_places {n κ : ℕ} {M : Square (2 ^ ν) (Fin n → K)} (few : n ≤ 2 ^ (ν / 10000))
    (h : ∀ P, Decomposable (2 ^ ν / 4 ^ κ) (2 ^ (ν / 33)) (of fun u v => M u v P)) : Splits κ M := by
  choose G A B sparse split using fun P => Decomposable.iff_factors.1 (h P)
  refine ⟨∑ P, of fun u v => Pi.single P (G P u v), ?_, of fun u c P => A P u c, of fun c v P => B P c v, ?_⟩
  · refine (Sparse.sum univ fun P _ => (sparse P).of_support fun u v zero => by simp [zero]).mono ?_
    rw [card_univ, Fintype.card_fin, sparsity, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ few
  · ext u v P
    simpa [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_apply] using congrFun₂ (split P) u v

/-- A family whose members have decompositions can be put into a register. -/
theorem Register.exists_of_splits {M : S.OldFamily} (h : ∀ σ ℓ, Splits S.κ (M σ ℓ)) :
    ∃ H : Register S, H.value = M ∧ ∀ σ ℓ, Sparse (sparsity ν) (H.sparse σ ℓ).toMatrix := by
  choose G sparse A B split using h
  choose known hknown using fun σ ℓ => KnownMatrix.exists_eq ((sparse σ ℓ).mono (sparsity_le ν))
  obtain ⟨J⟩ : Nonempty (Slots (Fin S.n → K) (2 ^ ν) S.κ Unit (Fin (2 ^ ν / 4 ^ S.κ))) := Slots.nonempty <|
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by simp)).trans (Nat.mul_div_le (2 ^ ν) (4 ^ S.κ))
  refine ⟨⟨known, fun ℓ => J.sideBySide (fun a => A a.2 ℓ) * J.keep (), fun ℓ => J.stacked fun a => B a.2 ℓ⟩,
    funext₂ fun σ ℓ => ?_, fun σ ℓ => (hknown σ ℓ).symm ▸ sparse σ ℓ⟩
  simp only [value, hknown, J.product, split]

/-! ## Sums of products of thin factors -/

/-- The verifier's checks, and the new equations, which show that `H` holds `G + ∑ X t Δ Y t`. -/
def Combines (G : S.OldFamily) (X Y : T → S.NewFamily) (H : Register S) : Prop :=
  ∃ A A' : T → BitVec S.j → S.Known,
    (∀ σ ℓ, (H.sparse σ ℓ).toMatrix = G σ ℓ + ∑ t, (A t ℓ).toMatrix * Δ σ * (A' t ℓ).toMatrix) ∧
    ∀ ℓ, Merges S.κ (X · ℓ) (Y · ℓ) (fun t => (A t ℓ).toMatrix) (fun t => (A' t ℓ).toMatrix) (H.left ℓ) (H.right ℓ)

variable {G : S.OldFamily} {X Y : T → S.NewFamily}

theorem Combines.sound {H : Register S} (h : Combines G X Y H) (σ ℓ) :
    H.value σ ℓ = G σ ℓ + ∑ t, X t ℓ * Δ σ * Y t ℓ := by
  obtain ⟨A, A', sparse, merges⟩ := h
  rw [Register.value, sparse, (merges ℓ).sound, add_assoc]

/-- If the packed factors have decompositions, there is such a register. For each term, its sparse part gains about
`s²` entries in a row. -/
theorem Combines.complete {τ : ℕ} (room : 2 * Fintype.card T ≤ 2 ^ S.κ) (sparse : ∀ σ ℓ, Sparse τ (G σ ℓ))
    (fits : τ + Fintype.card T * sparsity ν ^ 2 ≤ 2 ^ (ν / 16))
    (hX : ∀ t ℓ, Splits S.κ (X t ℓ)) (hY : ∀ t ℓ, Splits S.κ (Y t ℓ)) :
    ∃ H, Combines G X Y H ∧ ∀ σ ℓ, Sparse (τ + Fintype.card T * sparsity ν ^ 2) (H.sparse σ ℓ).toMatrix := by
  choose A sparseA hX using hX
  choose A' sparseA' hY using hY
  have wide : 2 ^ S.κ * (2 * Fintype.card T * (2 ^ ν / 4 ^ S.κ)) ≤ 2 ^ ν := by
    refine le_trans ?_ (Nat.mul_div_le (2 ^ ν) (4 ^ S.κ))
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ room).trans_eq (mul_pow 2 2 _).symm)
  choose left right merges using fun ℓ => Merges.complete wide (hX · ℓ) (hY · ℓ)
  have total (σ ℓ) : Sparse (τ + Fintype.card T * sparsity ν ^ 2) (G σ ℓ + ∑ t, A t ℓ * Δ σ * A' t ℓ) :=
    (sparse σ ℓ).add <| .sum univ fun t _ =>
      (((sparseA t ℓ).mul (sparse_Δ σ)).mul (sparseA' t ℓ)).mono (by rw [mul_one, sq])
  choose known hknown using fun σ ℓ => KnownMatrix.exists_eq ((total σ ℓ).mono fits)
  choose B hB using fun t ℓ => KnownMatrix.exists_eq ((sparseA t ℓ).mono (sparsity_le ν))
  choose B' hB' using fun t ℓ => KnownMatrix.exists_eq ((sparseA' t ℓ).mono (sparsity_le ν))
  refine ⟨⟨known, left, right⟩, ⟨B, B', ?_⟩, fun σ ℓ => (hknown σ ℓ).symm ▸ total σ ℓ⟩
  simp only [hB, hB']
  exact ⟨hknown, merges⟩

end RigidMatrices.Round
