import RigidMatrices.Halving.Embedding
import RigidMatrices.Halving.Equations
import RigidMatrices.Universal.Size

/-!
# The last system

After all the rounds, the system is so small that the verifier guesses a solution and multiplies it out.
-/

noncomputable section

namespace RigidMatrices

variable {K : Type} [Field K] {φ : Format} {q : ℕ}

/-- Families are multiplied member by member and place by place. -/
theorem Family.mul_eq_iff {ν n j : ℕ} {X Y Z : Family K ν n j} :
    X * Y = Z ↔ ∀ ℓ P, (X ℓ).map (· P) * (Y ℓ).map (· P) = (Z ℓ).map (· P) := by
  simp only [Family.ext_iff, ← Matrix.ext_iff, Pi.mul_apply, Matrix.mul_apply, Finset.sum_apply, Matrix.map_apply]
  exact ⟨fun h ℓ P u v => h ℓ u v P, fun h ℓ u v P => h ℓ P u v⟩

/-- The product equations, and all the others. -/
theorem System.solves_iff {ν n j W V : ℕ} {T : Tables K φ (2 ^ ν) n} {s : System K φ ν n j W V} {X} :
    s.Solves T X ↔
      (∀ i, let e := s.equations i; X (e.product 0) * X (e.product 1) = X (e.product 2)) ∧
      (∀ i, let e := s.equations i; X (e.sum 0) + X (e.sum 1) = X (e.sum 2) ∧
        (∀ c ℓ, T.Member c fun k => X (e.member c k) ℓ) ∧ (∀ ℓ, X e.translate ℓ = X e.original (ℓ ^^^ e.offset)) ∧
        ∀ ℓ, X e.known ℓ = (e.value ℓ).toMatrix) ∧
      ∀ i, X (s.boundary i).1 = (s.boundary i).2 :=
  ⟨fun ⟨holds, boundary⟩ => ⟨fun i => (holds i).product,
      fun i => ⟨(holds i).sum, (holds i).member, (holds i).translate, (holds i).known⟩, boundary⟩,
    fun ⟨products, others, boundary⟩ => ⟨fun i =>
      have ⟨sum, member, translate, known⟩ := others i
      ⟨sum, products i, member, translate, known⟩, boundary⟩⟩

variable [Fintype K] {Γ : Type} [Context Γ] {n j a b e : Γ → ℕ} (char : (q : K) = 0)
include char

/-- A product of families takes one matrix multiplication for each member and each place. -/
theorem Family.hasSize_mul {X Y Z : ∀ γ, Family K (logOrder γ) (n γ) (j γ)} (hn : Accessible n) (few : Polylog n)
    (hj : Accessible j) (short : Polylog j) (hX : Accessible X) (hY : Accessible Y) (hZ : Accessible Z) :
    HasSize q j fun γ => X γ * Y γ = Z γ := by
  simp only [Family.mul_eq_iff, BitVec.forall_ofNatLT]
  refine .all (a := j) (e := fun _ => 0) (by checkable) .two_pow ?_
  refine .all (a := fun _ => 0) (e := fun _ => 0) (by checkable) (by checkable) ?_
  apply HasSize.product char <;> checkable

/-- A system with `2 ^ e` matrices is solved in size `2 ^ e · N²`. -/
theorem System.hasSize_satisfiable {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
    {s : ∀ γ, System K φ (logOrder γ) (n γ) (j γ) (2 ^ a γ) (2 ^ b γ)} (equations : ∀ γ, a γ + j γ ≤ e γ)
    (dense : ∀ γ, b γ + j γ ≤ e γ) (small : Logarithmic e) (hn : Accessible n) (few : Polylog n) (hj : Accessible j)
    (ha : Accessible a) (hb : Accessible b) (hT : Accessible T) (hs : Accessible s) :
    HasSize q e fun γ => (s γ).Satisfiable (T γ) := by
  have := small.of_le a fun γ => (Nat.le_add_right ..).trans (equations γ)
  have := small.of_le b fun γ => (Nat.le_add_right ..).trans (dense γ)
  have := small.of_le j fun γ => (Nat.le_add_left ..).trans (dense γ)
  simp only [Satisfiable, solves_iff]
  refine .guess (by checkable) (.and ?_ (.of_checkable (by checkable)))
  refine .mono (.all (e := fun x : Σ _, _ => j x.1) (by checkable) .two_pow ?_) fun _ => equations _
  apply Family.hasSize_mul char <;> checkable

end RigidMatrices
