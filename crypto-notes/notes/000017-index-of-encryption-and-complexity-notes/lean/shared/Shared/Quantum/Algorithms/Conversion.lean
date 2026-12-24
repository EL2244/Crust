import Shared.Quantum.Algorithms.Gram

/-! # Converting one family of states into another

The oracle is `O k`, for an unknown `k`. `Converts O q φ ψ` says that `q` queries take the vector `φ k` to the vector `ψ k`, for
every `k` at once. Whatever preserves the inner products of the family is free, so the notion is defined on Gram matrices, and
no bookkeeping of registers is needed. That it gives an actual algorithm is proved in `Realization`. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
variable {K J Q R α ι κ μ ν : Type} [Fintype Q] [Fintype R]

/-- One query takes a family of vectors with the Gram matrix `G` to one with the Gram matrix `G'`. The vector `X w k` is the
part of the state in which the workspace holds `w`. -/
def QueryStep (O : K → Op Q) (G G' : K → K → ℂ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (X : W → K → Ket Q),
    (∀ k l, G k l = ∑ w, braket (X w k) (X w l)) ∧ ∀ k l, G' k l = ∑ w, braket (O k *ᵥ X w k) (O l *ᵥ X w l)

/-- `q` queries lead from the Gram matrix `G` to `G'`. -/
def QuerySteps (O : K → Op Q) : ℕ → (G G' : K → K → ℂ) → Prop
  | 0, G, G' => G = G'
  | q + 1, G, G' => ∃ F, QuerySteps O q G F ∧ QueryStep O F G'

variable {O : K → Op Q} {q r : ℕ}

namespace QuerySteps
variable {G G' F F' : K → K → ℂ}

theorem congr (h : QuerySteps O q G G') (e : ∀ k l, F k l = G k l) (e' : ∀ k l, F' k l = G' k l) : QuerySteps O q F F' := by
  rwa [show F = G from funext fun k => funext (e k), show F' = G' from funext fun k => funext (e' k)]

theorem trans (h : QuerySteps O q G F) (h' : QuerySteps O r F G') : QuerySteps O (q + r) G G' := by
  induction r generalizing G' with
  | zero => exact (show F = G' from h') ▸ h
  | succ r ih => obtain ⟨M, before, last⟩ := h'; exact ⟨M, ih before, last⟩

/-- Computations in orthogonal branches share their queries. -/
theorem sum [Fintype α] {G G' : α → K → K → ℂ} (h : ∀ a, QuerySteps O q (G a) (G' a)) :
    QuerySteps O q (fun k l => ∑ a, G a k l) fun k l => ∑ a, G' a k l := by
  induction q generalizing G' with
  | zero => obtain rfl : G = G' := funext h; rfl
  | succ q ih =>
    choose M before W _ X e e' using h
    exact ⟨_, ih before, Σ a, W a, inferInstance, fun w => X w.1 w.2, fun k l => by simp only [Fintype.sum_sigma, e],
      fun k l => by simp only [Fintype.sum_sigma, e']⟩

theorem scale (h : QuerySteps O q G G') (c : K → ℂ) :
    QuerySteps O q (fun k l => c l * (star (c k) * G k l)) fun k l => c l * (star (c k) * G' k l) := by
  induction q generalizing G' with
  | zero => obtain rfl : G = G' := h; rfl
  | succ q ih =>
    obtain ⟨M, before, W, _, X, e, e'⟩ := h
    refine ⟨_, ih before, W, inferInstance, fun w k => c k • X w k, fun k l => ?_, fun k l => ?_⟩ <;>
      simp only [e, e', mulVec_smul, braket_smul_left, braket_smul_right, mul_sum, mul_left_comm]

theorem comp (h : QuerySteps O q G G') (f : J → K) :
    QuerySteps (fun j => O (f j)) q (fun i j => G (f i) (f j)) fun i j => G' (f i) (f j) := by
  induction q generalizing G' with
  | zero => obtain rfl : G = G' := h; rfl
  | succ q ih =>
    obtain ⟨M, before, W, _, X, e, e'⟩ := h
    exact ⟨_, ih before, W, inferInstance, fun w j => X w (f j), fun _ _ => e _ _, fun _ _ => e' _ _⟩

theorem symm [DecidableEq Q] (hO : ∀ k, IsUnitary (O k)) (h : QuerySteps O q G G') : QuerySteps (fun k => (O k)ᴴ) q G' G := by
  induction q generalizing G' with
  | zero => exact Eq.symm h
  | succ q ih =>
    obtain ⟨M, before, W, _, X, e, e'⟩ := h
    rw [add_comm]
    refine trans (q := 1) ⟨_, rfl, W, inferInstance, fun w k => O k *ᵥ X w k, e', fun k l => ?_⟩ (ih before)
    simp only [e, mulVec_mulVec, (hO _).conjTranspose_mul, one_mulVec]

end QuerySteps

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Exactly `q` queries to `O k`, and operations that do not depend on `k`, take `φ k` to `ψ k`. -/
def Converts (O : K → Op Q) (q : ℕ) (φ : K → Ket ι) (ψ : K → Ket κ) : Prop := QuerySteps O q (gram φ) (gram ψ)

namespace Converts
variable {φ : K → Ket ι} {ψ : K → Ket κ}

/-- What preserves inner products costs no query. -/
theorem of_braket_eq (h : ∀ k l, braket (φ k) (φ l) = braket (ψ k) (ψ l)) : Converts O 0 φ ψ :=
  funext fun k => funext (h k)

theorem query (O : K → Op Q) (φ : K → Ket Q) : Converts O 1 φ fun k => O k *ᵥ φ k :=
  ⟨_, rfl, Unit, inferInstance, fun _ => φ, by simp [gram], by simp [gram]⟩

theorem congr {φ' : K → Ket μ} {ψ' : K → Ket ν} (h : Converts O q φ ψ)
    (e : ∀ k l, braket (φ' k) (φ' l) = braket (φ k) (φ l)) (e' : ∀ k l, braket (ψ' k) (ψ' l) = braket (ψ k) (ψ l)) :
    Converts O q φ' ψ' := QuerySteps.congr h e e'

theorem cast (h : Converts O q φ ψ) (e : q = r) : Converts O r φ ψ := e ▸ h

theorem trans {χ : K → Ket μ} (h : Converts O q φ χ) (h' : Converts O r χ ψ) : Converts O (q + r) φ ψ := QuerySteps.trans h h'

/-- It is enough to convert each of several orthogonal parts. -/
theorem of_parts [Fintype α] {μ ν : α → Type} [∀ a, Fintype (μ a)] [∀ a, Fintype (ν a)] {φs : ∀ a, K → Ket (μ a)}
    {ψs : ∀ a, K → Ket (ν a)} (h : ∀ a, Converts O q (φs a) (ψs a))
    (e : ∀ k l, braket (φ k) (φ l) = ∑ a, braket (φs a k) (φs a l))
    (e' : ∀ k l, braket (ψ k) (ψ l) = ∑ a, braket (ψs a k) (ψs a l)) : Converts O q φ ψ := (QuerySteps.sum h).congr e e'

theorem smul (h : Converts O q φ ψ) (c : K → ℂ) : Converts O q (fun k => c k • φ k) fun k => c k • ψ k := by
  refine (QuerySteps.scale h c).congr (fun k l => ?_) fun k l => ?_ <;>
    exact (braket_smul_right _ _ _).trans (congrArg _ (braket_smul_left _ _ _))

/-- The family of oracles may be restricted or renamed. -/
theorem comp (h : Converts O q φ ψ) (f : J → K) : Converts (fun j => O (f j)) q (fun j => φ (f j)) fun j => ψ (f j) :=
  QuerySteps.comp h f

/-- With the inverse oracle, a computation can be run backwards. -/
theorem symm [DecidableEq Q] (hO : ∀ k, IsUnitary (O k)) (h : Converts O q φ ψ) : Converts (fun k => (O k)ᴴ) q ψ φ :=
  QuerySteps.symm hO h

/-- Another register, whose state may depend on the oracle, can stand by. -/
theorem tensor_left (h : Converts O q φ ψ) (χ : K → Ket μ) :
    Converts O q (fun k => tensor (χ k) (φ k)) fun k => tensor (χ k) (ψ k) :=
  of_parts (fun m => h.smul fun k => χ k m) (fun _ _ => braket_eq_sum_fst _ _) fun _ _ => braket_eq_sum_fst _ _

/-- Each query to `O` is replaced by `c` queries to `P`. -/
theorem substitute {P : K → Op R} {c : ℕ} (h : Converts O q φ ψ) (each : ∀ χ, Converts P c χ fun k => O k *ᵥ χ k) :
    Converts P (c * q) φ ψ := by
  unfold Converts at h ⊢
  generalize gram ψ = G at h
  induction q generalizing G with
  | zero => exact h
  | succ q ih =>
    obtain ⟨M, before, W, _, X, e, e'⟩ := h
    exact (ih M before).trans ((QuerySteps.sum fun w => each (X w)).congr e e')

end Converts

end Shared.Quantum
