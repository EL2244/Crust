import QuantumSponge.Worlds.Hybrid
import QuantumSponge.Worlds.Reading

/-! # Comparing one query in the two worlds

To show that `Γ` nearly commutes with a query, it is enough to find a map near `Γ` after which the ideal world is certain to read
the value that the real world reads. The response register plays no part in this. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
variable {Φ K A Z W : Type} [Fintype Φ] [DecidableEq Φ] [Fintype K] [DecidableEq K]

namespace Reading

/-- The value is read without unpacking anything. -/
def plain (v : K → A) : Reading K A := ⟨1, v⟩

/-- Keeps, of each `χ a`, the component in which the value `a` is read. -/
def select (r : Reading K A) (χ : A → Ket K) : Ket K := r.unpack *ᵥ fun j => (r.unpack *ᵥ χ (r.value j)) j

theorem plain_select (v : K → A) (χ : A → Ket K) : (plain v).select χ = fun k => χ (v k) k := by simp [select, plain]

/-- The query takes the memory from `V t` to `V (t + ℓ)`. -/
def Raises (r : Reading K A) (V : ℕ → Submodule ℂ (Ket K)) (ℓ : ℕ) : Prop :=
  ∀ t (χ : A → Ket K), (∀ a, χ a ∈ V t) → r.select χ ∈ V (t + ℓ)

/-- In the state `Λ |φ⟩`, the value `v φ` is read with certainty. -/
def Certain (r : Reading K A) (Λ : Matrix K Φ ℂ) (v : Φ → A) : Prop := ∀ k φ, (r.unpack * Λ) k φ ≠ 0 → r.value k = v φ

/-- `Γ` is within `ε` of such a map `Λ`, on the states in `V` and on those that the real query makes of them. -/
def Tracks (r : Reading K A) (Γ : Matrix K Φ ℂ) (v : Φ → A) (V : Submodule ℂ (Ket Φ)) (ε : ℝ) : Prop :=
  ∃ Λ, r.Certain Λ v ∧ ∀ χ : A → Ket Φ, (∀ a, χ a ∈ V) → ‖(Γ - Λ) *ᵥ fun φ => χ (v φ) φ‖₂ ≤ ε * ‖fun φ => χ (v φ) φ‖₂

omit [DecidableEq Φ] [DecidableEq K] in
theorem Tracks.mono {r : Reading K A} {Γ : Matrix K Φ ℂ} {v V ε ε'} (h : r.Tracks Γ v V ε) (le : ε ≤ ε') : r.Tracks Γ v V ε' :=
  h.imp fun _ h => ⟨h.1, fun χ hχ => (h.2 χ hχ).trans (mul_le_mul_of_nonneg_right le (norm₂_nonneg _))⟩

omit [DecidableEq Φ] [DecidableEq K] in
theorem Certain.select {r : Reading K A} {Λ : Matrix K Φ ℂ} {v : Φ → A} (h : r.Certain Λ v) [DecidableEq K]
    (hr : IsReflection r.unpack) (χ : A → Ket Φ) : r.select (fun a => Λ *ᵥ χ a) = Λ *ᵥ fun φ => χ (v φ) φ := by
  have unpacked : (fun j => (r.unpack *ᵥ Λ *ᵥ χ (r.value j)) j) = (r.unpack * Λ) *ᵥ fun φ => χ (v φ) φ := by
    funext j
    rw [mulVec_mulVec]
    refine sum_congr rfl fun φ _ => ?_
    by_cases hj : (r.unpack * Λ) j φ = 0
    · simp only [hj, zero_mul]
    · simp only [h j φ hj]
  rw [Reading.select, unpacked, mulVec_mulVec, ← Matrix.mul_assoc, hr.mul_self, Matrix.one_mul]

variable [Fintype Z] [DecidableEq Z] [Fintype A] [DecidableEq A] [AddCommGroup A]

theorem memoryAt_query (r : Z → Reading K A) (ψ : Ket ((Z × A) × K)) (q : Z × A) :
    memoryAt (query r *ᵥ ψ) q = (r q.1).select fun a => memoryAt ψ (q.1, q.2 - a) := by
  let add : (Z × A) × K ≃ (Z × A) × K :=
    ⟨fun x => ((x.1.1, x.1.2 + (r x.1.1).value x.2), x.2), fun x => ((x.1.1, x.1.2 - (r x.1.1).value x.2), x.2),
      fun x => by simp, fun x => by simp⟩
  funext k
  show ((controlled (fun q : Z × A => (r q.1).unpack) * basisMap add * controlled fun q : Z × A => (r q.1).unpack) *ᵥ ψ) (q, k) = _
  simp only [← mulVec_mulVec, controlled_mulVec, basisMap_equiv_mulVec, Function.comp]
  rfl

theorem query_mulVec (r : Z → Reading K A) (ψ : Ket ((Z × A) × K)) (q : Z × A) (k : K) :
    (query r *ᵥ ψ) (q, k) = (r q.1).select (fun a => memoryAt ψ (q.1, q.2 - a)) k := congrFun (memoryAt_query r ψ q) k

/-- The error of a query is at most the distance of the two maps before it plus their distance after it. -/
theorem norm_commutator_le {r : Z → Reading K A} {v : Z → Φ → A} {Γ : Matrix K Φ ℂ} {V : Submodule ℂ (Ket Φ)} {ε : ℝ}
    (xor : ∀ a : A, a + a = 0) (hr : ∀ z, IsReflection (r z).unpack) (hε : 0 ≤ ε) (h : ∀ z, (r z).Tracks Γ (v z) V ε)
    {ψ : Ket ((Z × A) × Φ)} (hψ : MemoryIn V ψ) :
    ‖query r *ᵥ onMemory Γ ψ - onMemory Γ (query (fun z => plain (v z)) *ᵥ ψ)‖₂ ≤ 2 * ε * ‖ψ‖₂ := by
  choose Λ certain close using h
  let L (ψ : Ket ((Z × A) × Φ)) : Ket ((Z × A) × K) := fun x => (Λ x.1.1 *ᵥ memoryAt ψ x.1) x.2
  have near {ψ : Ket ((Z × A) × Φ)} (χ : Z × A → A → Ket Φ) (hχ : ∀ q a, χ q a ∈ V)
      (form : ∀ q, memoryAt ψ q = fun φ => χ q (v q.1 φ) φ) : ‖onMemory Γ ψ - L ψ‖₂ ≤ ε * ‖ψ‖₂ := by
    refine norm_le_of_memoryAt hε fun q => ?_
    have := close q.1 (χ q) (hχ q)
    rw [← form, sub_mulVec] at this
    exact this
  set ψ' := query (fun z => plain (v z)) *ᵥ ψ with hψ'
  have form (q : Z × A) : memoryAt ψ' q = fun φ => memoryAt ψ (q.1, q.2 - v q.1 φ) φ := by
    rw [hψ', memoryAt_query, plain_select]
  have before := near (ψ := ψ) (fun q _ => memoryAt ψ q) (fun q _ => hψ q) fun _ => rfl
  have after := near (fun q a => memoryAt ψ (q.1, q.2 - a)) (fun _ _ => hψ _) form
  have exact : query r *ᵥ L ψ = L ψ' := by
    funext ⟨q, k⟩
    show _ = (Λ q.1 *ᵥ memoryAt ψ' q) k
    rw [query_mulVec, form]
    exact congrFun ((certain q.1).select (hr q.1) fun a => memoryAt ψ (q.1, q.2 - a)) k
  have length : ‖ψ'‖₂ = ‖ψ‖₂ := (isReflection_query (r := fun z => plain (v z)) xor fun _ => isReflection_one).isUnitary.norm₂_mulVec ψ
  rw [← (isReflection_query xor hr).isUnitary.norm₂_mulVec, mulVec_sub, exact] at before
  rw [norm₂_sub_comm, length] at after
  linarith [norm₂_triangle (query r *ᵥ onMemory Γ ψ) (L ψ') (onMemory Γ ψ')]

end Reading

omit [DecidableEq Φ] [DecidableEq K] in
theorem braket_onMemory [Fintype W] (Γ : Matrix K Φ ℂ) (χ : Ket (W × K)) (ψ : Ket (W × Φ)) :
    braket (onMemory Γᴴ χ) ψ = braket χ (onMemory Γ ψ) := by
  simp only [braket_def, Fintype.sum_prod_type]
  exact sum_congr rfl fun w _ => (braket_mulVec_right Γ (memoryAt χ w) (memoryAt ψ w)).symm

/-- **Lemma 9.11.** Since queries are Hermitian, a bound for `Γ` on `V` is also a bound for `Γ†`, as long as its error lies in `V`. -/
theorem norm_adjoint_commutator_le [Fintype W] [DecidableEq W] {Γ : Matrix K Φ ℂ} {O : Op (W × Φ)} {O' : Op (W × K)}
    {V : Submodule ℂ (Ket Φ)} {ε : ℝ} (hO : Oᴴ = O) (hO' : O'ᴴ = O') (hε : 0 ≤ ε)
    (forward : ∀ ψ, MemoryIn V ψ → ‖O' *ᵥ onMemory Γ ψ - onMemory Γ (O *ᵥ ψ)‖₂ ≤ ε * ‖ψ‖₂) {χ : Ket (W × K)}
    (small : MemoryIn V (O *ᵥ onMemory Γᴴ χ - onMemory Γᴴ (O' *ᵥ χ))) :
    ‖O *ᵥ onMemory Γᴴ χ - onMemory Γᴴ (O' *ᵥ χ)‖₂ ≤ ε * ‖χ‖₂ := by
  have turn (e : Ket (W × Φ)) : braket (O *ᵥ onMemory Γᴴ χ - onMemory Γᴴ (O' *ᵥ χ)) e =
      braket χ (onMemory Γ (O *ᵥ e) - O' *ᵥ onMemory Γ e) := by
    rw [braket_sub_left, braket_sub_right, braket_mulVec_left, braket_onMemory, braket_onMemory, braket_mulVec_left, hO, hO']
  generalize O *ᵥ onMemory Γᴴ χ - onMemory Γᴴ (O' *ᵥ χ) = e at small turn
  have square : ‖e‖₂ ^ 2 ≤ ‖χ‖₂ * (ε * ‖e‖₂) := by
    rw [norm₂_sq, normSq_eq_re, turn]
    refine (re_braket_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm₂_nonneg _))
    rw [norm₂_sub_comm]
    exact forward e small
  rcases (norm₂_nonneg e).eq_or_lt with zero | pos
  · rw [← zero]; exact mul_nonneg hε (norm₂_nonneg _)
  · exact le_of_mul_le_mul_right (by linarith) pos

end QuantumSponge
