import Shared.Quantum.Operators

/-! # Queries that read a value from a memory

Every query in either world has the same shape: unpack the memory, add a value that it holds to the response, and pack it again. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
variable {K A Z ρ : Type} [Fintype K] [DecidableEq K]

/-- A Hermitian unitary. -/
structure IsReflection (U : Op K) : Prop where
  hermitian : Uᴴ = U
  mul_self : U * U = 1

theorem IsReflection.isUnitary {U : Op K} (h : IsReflection U) : IsUnitary U := by
  rw [IsUnitary, IsIsometry, h.hermitian, h.mul_self]

theorem isReflection_one : IsReflection (1 : Op K) := ⟨conjTranspose_one, mul_one 1⟩

theorem IsReflection.conj {C U : Op K} (hC : IsReflection C) (hU : IsReflection U) : IsReflection (C * U * C) := by
  refine ⟨by simp only [conjTranspose_mul, hC.hermitian, hU.hermitian, mul_assoc], ?_⟩
  calc C * U * C * (C * U * C) = C * (U * (C * C) * U) * C := by simp only [mul_assoc]
    _ = 1 := by rw [hC.mul_self, mul_one, hU.mul_self, mul_one, hC.mul_self]

theorem isReflection_basisMap {f : K → K} (hf : f.Involutive) : IsReflection (basisMap f) :=
  ⟨conjTranspose_basisMap ⟨f, f, hf, hf⟩, by rw [basisMap_mul_basisMap, hf.comp_self, basisMap_id]⟩

/-- A way to read a value from the memory `K`. -/
structure Reading (K A : Type) : Type where
  unpack : Op K
  value : K → A

/-- The query whose point `z` is in superposition and which is answered by the reading `r z`. -/
def Reading.query [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A] (r : Z → Reading K A) :
    Op ((Z × A) × K) :=
  controlled (fun q : Z × A => (r q.1).unpack) *
    basisMap (fun x : (Z × A) × K => ((x.1.1, x.1.2 + (r x.1.1).value x.2), x.2)) *
    controlled fun q : Z × A => (r q.1).unpack

theorem Reading.isReflection_query [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A]
    (xor : ∀ a : A, a + a = 0) {r : Z → Reading K A} (h : ∀ z, IsReflection (r z).unpack) : IsReflection (Reading.query r) :=
  .conj ⟨by simp only [conjTranspose_controlled, (h _).hermitian], by simp only [controlled_mul, (h _).mul_self, controlled_one]⟩
    (isReflection_basisMap fun x => by simp only [add_assoc, xor, add_zero])

/-! ## Branching on the contents of the memory itself -/

/-- Applies `U (key k)` to the basis state `k`. -/
def switch (key : K → ρ) (U : ρ → Op K) : Op K := of fun k' k => U (key k) k' k

/-- The operator that the key selects does not change the key, so the key can be computed and erased afterwards. -/
def KeepsKey (key : K → ρ) (U : ρ → Op K) : Prop := ∀ k' k, U (key k) k' k ≠ 0 → key k' = key k

omit [DecidableEq K] in
theorem switch_mulVec {key : K → ρ} (U : ρ → Op K) {ψ : Ket K} {r : ρ} (h : ∀ k, ψ k ≠ 0 → key k = r) :
    switch key U *ᵥ ψ = U r *ᵥ ψ := by
  funext k'
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : ψ k = 0
  · simp [hk]
  · simp [switch, h k hk]

theorem KeepsKey.isReflection {key : K → ρ} {U : ρ → Op K} (h : KeepsKey key U) (hU : ∀ r, IsReflection (U r)) :
    IsReflection (switch key U) := by
  have symm (r k' k) : star (U r k k') = U r k' k := congrFun (congrFun (hU r).hermitian k') k
  constructor
  · ext k' k
    show star (U (key k') k k') = U (key k) k' k
    by_cases e : key k' = key k
    · rw [e, symm]
    · rw [of_not_not (mt (h k' k) e), of_not_not (mt (h k k') (Ne.symm e)), star_zero]
  · ext k' k
    rw [← (hU (key k)).mul_self, Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : U (key k) j k = 0
    · simp [switch, hj]
    · simp [switch, h j k hj]

end QuantumSponge
