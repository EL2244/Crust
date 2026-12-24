import RigidMatrices.Round.Implementable

/-!
# Sums and products of decomposed families

Sums, and products with fixed sparse matrices, act on the sparse part and on the factors separately. The product of two
decomposed families also has cross terms. The prover supplies these as two more products of thin factors, and the
verifier does not check them. Right or wrong, they have low rank. This is the approximate product of the paper's
section "A product that cannot be slightly wrong".
-/

noncomputable section

set_option synthInstance.maxSize 2000

namespace RigidMatrices.Round

open Finset Matrix

variable {K V : Type} [Field K] {φ : Format} {ν b b' : ℕ} {S : Stage K φ ν} {A B : S.Matrix}

theorem rankAtPlaces_add (h : RankAtPlaces b A) (h' : RankAtPlaces b' B) : RankAtPlaces (b + b') (A + B) :=
  fun P => (rank_add_le (A.map (· P)) (B.map (· P))).trans (Nat.add_le_add (h P) (h' P))

theorem rankAtPlaces_sub (h : RankAtPlaces b A) (h' : RankAtPlaces b' B) : RankAtPlaces (b + b') (A - B) :=
  fun P => (rank_sub_le (A.map (· P)) (B.map (· P))).trans (Nat.add_le_add (h P) (h' P))

/-- A product of thin factors has rank at most `N / k`. -/
theorem rankAtPlaces_thin (A B : S.Matrix) (σ : BitVec S.κ) : RankAtPlaces (2 ^ ν / 2 ^ S.κ) (A * Δ σ * B) := by
  intro P
  have at_place : (A * Δ σ * B).map (· P) = A.map (· P) * (Δ σ : Square (2 ^ ν) K) * B.map (· P) := by
    ext u v
    rw [map_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_apply]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : BitVec.ofNat S.κ w = σ <;> simp [Δ, h]
  rw [at_place]
  exact (rank_mul_mul_le ..).trans (rank_Δ_le σ (pow_dvd_pow 2 (by have := S.κ_le; omega)))

/-- A product is the product of the sparse parts, plus two cross terms. -/
theorem Register.value_mul (H H' : Register S) (σ ℓ) : H.value σ ℓ * H'.value σ ℓ =
    (H.sparse σ ℓ).toMatrix * (H'.sparse σ ℓ).toMatrix +
      ((H.sparse σ ℓ).toMatrix * H'.left ℓ * Δ σ * H'.right ℓ + H.left ℓ * Δ σ * (H.right ℓ * H'.value σ ℓ)) := by
  simp only [value, add_mul, mul_add, mul_assoc]
  abel

/-- The factors of the registers `Z 0` and `Z 1` hold the cross terms of the product of `H` and `H'`. -/
def CrossTerms (H H' : Register S) (Z : Fin 2 → Register S) : Prop :=
  ∀ σ ℓ, H.value σ ℓ * H'.value σ ℓ = (H.sparse σ ℓ).toMatrix * (H'.sparse σ ℓ).toMatrix +
    ((Z 0).left ℓ * Δ σ * (Z 0).right ℓ + (Z 1).left ℓ * Δ σ * (Z 1).right ℓ)

theorem exists_crossTerms (H H' : Register S) : ∃ Z, CrossTerms H H' Z := by
  have left (M : BitVec S.κ → S.Matrix) (σ) : (∑ σ', M σ' * Δ σ') * Δ σ = M σ * Δ σ := by
    simp [Finset.sum_mul, mul_assoc, Δ_mul_Δ]
  have right (X : S.Matrix) (M : BitVec S.κ → S.Matrix) (σ) : X * Δ σ * ∑ σ', Δ σ' * M σ' = X * Δ σ * M σ := by
    rw [mul_assoc, mul_assoc, Finset.mul_sum]
    congr 1
    simp [← mul_assoc, Δ_mul_Δ]
  refine ⟨![⟨H.sparse, fun ℓ => ∑ σ, (H.sparse σ ℓ).toMatrix * H'.left ℓ * Δ σ, H'.right⟩,
    ⟨H.sparse, H.left, fun ℓ => ∑ σ, Δ σ * (H.right ℓ * H'.value σ ℓ)⟩], fun σ ℓ => ?_⟩
  simp only [cons_val_zero, cons_val_one, left, right, H.value_mul]

variable [Fintype K]

/-- The oracle finds the cross terms. -/
theorem supplies_crossTerms (i j : V) :
    Supplies (K := K) (φ := φ) (fun _ _ H => CrossTerms (H i) (H j)) fun _ _ _ _ => True := by
  intro C pre post h
  refine (h.guess (fun _ _ _ => True) (fun _ _ H => CrossTerms (H i) (H j)) (fun Γ _ S H hS hH => ?_)
    fun _ _ _ _ _ _ => .of_ready fun _ _ _ _ => exists_crossTerms ..).rename id
    (fun _ _ _ _ holds => ⟨trivial, holds⟩) fun _ _ _ _ ⟨Z, holds⟩ => ⟨Z, trivial, holds⟩
  checkable

/-- **A product can be implemented,** up to an error of low rank. -/
theorem implementable_mul (i j : V) :
    Implementable (K := K) (φ := φ) (m := 1) fun _ _ b x z => RankAtPlaces b (z 0 - x i * x j) := by
  refine (supplies_crossTerms i j).implementable
    (fun _ => [.sparseProduct (.inl i) (.inl j), .factors (.inr 0) (.inr 0), .factors (.inr 1) (.inr 1)])
    (fun ν S G _ σ ℓ _ => ?_) (fun _ S H Z σ ℓ _ honest => ?_) (fun ν S H Z σ ℓ _ _ => ?_) <;>
    simp only [sumOf, knownSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Summand.known,
      Summand.value, Sum.elim_inl, Sum.elim_inr]
  · refine ((KnownMatrix.sparse _).mul (KnownMatrix.sparse _)).mono ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · rw [honest, sub_self]
    exact fun _ => rank_zero.le
  · rw [Register.value_mul, add_sub_add_left_eq_sub, Stage.error, show ∀ b, 4 * b = b + b + (b + b) by omega]
    exact rankAtPlaces_sub (rankAtPlaces_add (rankAtPlaces_thin _ _ σ) (rankAtPlaces_thin _ _ σ))
      (rankAtPlaces_add (rankAtPlaces_thin _ _ σ) (rankAtPlaces_thin _ _ σ))

/-- An operation that forms a sum of one or two terms `a * x * b` can be implemented exactly. -/
theorem implementable_linear {op : Operation φ V} (terms : List (Coefficient φ × V × Coefficient φ))
    (short : terms.length ≤ 2 := by simp)
    (result : ∀ ⦃ν⦄ (S : Stage K φ ν) b x,
      op.Result S.tables b x (terms.map fun t => t.1.value S * x t.2.1 * t.2.2.value S).sum := by
        simp [Operation.Result, Coefficient.value, Stage.tables]) :
    Implementable (K := K) (m := 1) fun _ S b x z => op.Result S.tables b x (z 0) := by
  refine Supplies.nothing.implementable (fun _ => terms.map fun t => .scaled t.1 (.inl t.2.1) t.2.2)
    (fun ν S G _ σ ℓ ready => ?_) (fun _ S _ _ _ _ _ _ => by rw [sumOf, List.map_map]; exact result S ..)
    fun _ S _ _ _ _ _ _ => by rw [sumOf, List.map_map]; exact result S ..
  rw [knownSum, List.map_map, ← Fin.sum_univ_fun_getElem]
  refine (Sparse.sum univ fun t _ =>
    ((Coefficient.sparse ready.sparse _).mul (KnownMatrix.sparse _)).mul (Coefficient.sparse ready.sparse _)).mono ?_
  rw [card_univ, Fintype.card_fin, ← pow_add, ← pow_add]
  refine (Nat.mul_le_mul_right _ short).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right two_pos (by have := ready.large; omega)

/-- **Every operation can be implemented.** -/
theorem implementable_operation :
    ∀ op : Operation φ V, Implementable (K := K) (m := 1) fun _ S b x z => op.Result S.tables b x (z 0)
  | .zero => implementable_linear []
  | .add i j => implementable_linear [(.one, i, .one), (.one, j, .one)]
  | .neg i => implementable_linear [(.minusOne, i, .one)]
  | .left c i => implementable_linear [(.const c, i, .one)]
  | .right i c => implementable_linear [(.one, i, .const c)]
  | .mul i j => implementable_mul i j

end RigidMatrices.Round
