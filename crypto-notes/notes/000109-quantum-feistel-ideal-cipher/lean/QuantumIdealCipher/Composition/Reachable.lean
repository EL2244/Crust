import QuantumIdealCipher.Background.Blocks
import Shared.Quantum.Algorithms.Gram

/-! # Building distinguishers who choose their interfaces in superposition

`Reachable Z t ψ` says that one algorithm, with `t` queries to `Z k`, reaches the joint state `ψ k` for every `k`. The
rules below let it keep its state in any register, and query only in a part of the state. In the other part it keeps the
query register idle, which means in a state that no query changes. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {K S R R' W : Type} [Fintype R] [Fintype R']

private theorem mul_kronecker_one {M : Type} [Fintype M] [DecidableEq M] (A : Matrix W R' ℂ) (B : Matrix R' R ℂ)
    (ψ : Ket (R × M)) : (A * B) ⊗ₖ (1 : Op M) *ᵥ ψ = A ⊗ₖ (1 : Op M) *ᵥ B ⊗ₖ (1 : Op M) *ᵥ ψ := by
  rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul]

variable [Fintype S] [DecidableEq S] [DecidableEq R] [DecidableEq R'] [Fintype W] [DecidableEq W] {t : ℕ}

/-- The algorithm may be asked to hold its part of the state in any form `J`, in any workspace that is large enough. -/
def Reachable (Z : K → StatefulOracle S) (t : ℕ) (ψ : ∀ k, Ket (R × (Z k).Memory)) : Prop :=
  ∃ size, ∀ (Work : Type) [Fintype Work] [DecidableEq Work], size ≤ Fintype.card Work →
    ∀ J : Matrix (S × Work) R ℂ, IsIsometry J →
    ∃ (start : Ket (S × Work)) (step : ℕ → Op (S × Work)), IsState start ∧ (∀ s, IsUnitary (step s)) ∧ ∀ k,
      evolve (fun s => step s ⊗ₖ (1 : Op (Z k).Memory) * onOuter ((Z k).call s)) t *ᵥ tensor start (Z k).start =
        J ⊗ₖ (1 : Op (Z k).Memory) *ᵥ ψ k

namespace Reachable

section
variable {Z : K → StatefulOracle S} {ψ ψ' : ∀ k, Ket (R × (Z k).Memory)}

theorem start {φ : Ket R} (state : IsState φ) : Reachable Z 0 fun k => tensor φ (Z k).start :=
  ⟨0, fun _ _ _ _ J hJ =>
    ⟨J *ᵥ φ, 1, hJ.isState_mulVec state, fun _ => isUnitary_one, fun k => by simp [kronecker_mulVec_tensor]⟩⟩

theorem isometry (h : Reachable Z t ψ) {U : Matrix R' R ℂ} (hU : IsIsometry U) :
    Reachable Z t fun k => U ⊗ₖ (1 : Op (Z k).Memory) *ᵥ ψ k :=
  h.imp fun _ h Work _ _ large J hJ => by simpa only [mul_kronecker_one] using h Work large (J * U) (hJ.mul hU)

/-- One query, made while the state is held in the form `J₀`. -/
theorem query (h : Reachable Z t ψ) {J₀ : Matrix (S × W) R ℂ} (hJ₀ : IsIsometry J₀)
    (effect : ∀ k, onOuter ((Z k).call t) *ᵥ J₀ ⊗ₖ (1 : Op (Z k).Memory) *ᵥ ψ k = J₀ ⊗ₖ (1 : Op (Z k).Memory) *ᵥ ψ' k) :
    Reachable Z (t + 1) ψ' := by
  obtain ⟨size, h⟩ := h
  refine ⟨size + Fintype.card W, fun Work _ _ large J hJ => ?_⟩
  obtain ⟨f⟩ : Nonempty (W ↪ Work) := Function.Embedding.nonempty_of_card_le (by omega)
  have held : IsIsometry ((1 : Op S) ⊗ₖ basisMap f * J₀) :=
    (isUnitary_one.kronecker (isIsometry_basisMap f.injective)).mul hJ₀
  obtain ⟨start, step, state, unitary, run⟩ := h Work (by omega) _ held
  -- The step after the query changes the form from `J₀` to `J`.
  obtain ⟨U, hU, maps⟩ := exists_unitary_of_gram_eq (φ := fun r : R => ((1 : Op S) ⊗ₖ basisMap f * J₀) *ᵥ ket r)
    (ψ := fun r => J *ᵥ ket r) (Matrix.ext fun _ _ => (held.braket_mulVec _ _).trans (hJ.braket_mulVec _ _).symm)
  obtain rfl : U * ((1 : Op S) ⊗ₖ basisMap f * J₀) = J := ext_ket fun r => by rw [← mulVec_mulVec, maps]
  refine ⟨start, Function.update step t U, state,
    (Function.forall_update_iff step fun _ => IsUnitary).2 ⟨hU, fun s _ => unitary s⟩, fun k => ?_⟩
  rw [evolve_succ_mulVec, evolve_congr (V := fun s => step s ⊗ₖ (1 : Op (Z k).Memory) * onOuter ((Z k).call s))
    fun s lt => by rw [Function.update_of_ne lt.ne], run]
  simp only [Function.update_self, ← mulVec_mulVec, mul_kronecker_one, ← effect]
  generalize J₀ ⊗ₖ (1 : Op (Z k).Memory) *ᵥ ψ k = χ
  refine congrArg _ ?_
  rw [mulVec_mulVec, mulVec_mulVec]
  refine congrArg (· *ᵥ χ) (Matrix.ext fun a b => ?_)
  simp [Matrix.mul_apply, onOuter, Fintype.sum_prod_type, Matrix.one_apply, basisMap_apply]

/-- A query to the interface `ι`, made only in the part `S' × A` of the state. In the part `B` the query register is
idle. -/
theorem query_part {S' A B : Type} [Fintype S'] [DecidableEq S'] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (h : Reachable Z t ψ) (parts : S' × A ⊕ B ≃ R) {ι : Matrix S S' ℂ} (hι : IsIsometry ι) {idle : Ket S}
    (state : IsState idle) (fixed : ∀ k σ, (Z k).call t *ᵥ tensor idle σ = tensor idle σ)
    (O : ∀ k, Op (S' × (Z k).Memory))
    (interface : ∀ k, (Z k).call t * ι ⊗ₖ (1 : Op (Z k).Memory) = ι ⊗ₖ (1 : Op (Z k).Memory) * O k)
    (asks : ∀ k a z, ψ' k (parts (.inl (z.1, a)), z.2) = (O k *ᵥ fun z => ψ k (parts (.inl (z.1, a)), z.2)) z)
    (rests : ∀ k b m, ψ' k (parts (.inr b), m) = ψ k (parts (.inr b), m)) : Reachable Z (t + 1) ψ' := by
  let J : Matrix (S × (A ⊕ B)) R ℂ := of fun z r =>
    (parts.symm r).elim (fun y => if z.2 = .inl y.2 then ι z.1 y.1 else 0) fun b => if z.2 = .inr b then idle z.1 else 0
  have left (φ : Ket R) (s a) : (J *ᵥ φ) (s, .inl a) = (ι *ᵥ fun s' => φ (parts (.inl (s', a)))) s := by
    simp [mulVec, dotProduct, ← parts.sum_comp, J, Fintype.sum_prod_type]
  have right (φ : Ket R) (s b) : (J *ᵥ φ) (s, .inr b) = idle s * φ (parts (.inr b)) := by
    simp [mulVec, dotProduct, ← parts.sum_comp, J]
  have hJ : IsIsometry J := isIsometry_of_normSq fun φ => by
    have preserves := hι.normSq_mulVec
    simp only [IsState, normSq] at preserves state ⊢
    simp only [← parts.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type_right, left, right, preserves, norm_mul,
      mul_pow, ← Finset.sum_mul, state, one_mul]
  refine h.query hJ fun k => funext fun ⟨⟨s, w⟩, m⟩ => (ActsOn.onOuter _ w _ (s, m)).trans ?_
  rcases w with a | b
  · have slice (χ : Ket (R × (Z k).Memory)) (z : S × _) : (J ⊗ₖ (1 : Op (Z k).Memory) *ᵥ χ) ((z.1, .inl a), z.2) =
        (ι ⊗ₖ (1 : Op (Z k).Memory) *ᵥ fun z => χ (parts (.inl (z.1, a)), z.2)) z := by
      simp only [kronecker_one_mulVec, left]
    simp only [slice, slice _ (s, m), asks, mulVec_mulVec, interface]
  · simp only [kronecker_one_mulVec, right, rests]
    exact congrFun (fixed k fun m => ψ k (parts (.inr b), m)) (s, m)

/-- The algorithm ends by measuring its register. -/
theorem exists_algorithm [Nonempty S] (h : Reachable Z t ψ) (output : R → Bool) :
    ∃ D : QueryAlgorithm S Bool, D.queries = t ∧
      ∀ k, D.probAgainst (Z k) (· = true) = outcomeProb (ψ k) fun z => output z.1 = true := by
  obtain ⟨size, h⟩ := h
  let f (r : R) : S × (R ⊕ Fin size) := (Classical.arbitrary S, .inl r)
  have injective : f.Injective := fun _ _ same => Sum.inl_injective (congrArg Prod.snd same)
  obtain ⟨start, step, state, unitary, run⟩ := h (R ⊕ Fin size) (by simp) _ (isIsometry_basisMap injective)
  refine ⟨⟨R ⊕ Fin size, t, start, state, step, unitary, fun z => z.2.elim output fun _ => false⟩, rfl, fun k => ?_⟩
  simp only [QueryAlgorithm.probAgainst, QueryAlgorithm.jointState, run, outcomeProb, kronecker_one_mulVec]
  refine (Fintype.sum_of_injective _ (injective.prodMap Function.injective_id) _ _ (fun z unused => ?_)
    fun z => ?_).symm
  · have other (r) : z.1 ≠ f r := fun same => unused ⟨(r, z.2), Prod.ext same.symm rfl⟩
    simp [mulVec, dotProduct, basisMap_apply, other]
  · simp only [Prod.map, basisMap_mulVec_image injective]
    by_cases accepted : output z.1 = true <;> simp [f, accepted]

end

/-! ## Worlds with two interfaces, of which the second has an idle state -/

variable {T A B : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {Z : K → StatefulOracle S} {O : K → Op T} {ψ ψ' : ∀ k, Ket (R × (Z k).Memory)}
  (idle : ∃ φ, IsState φ ∧ ∀ k, O k *ᵥ φ = φ)
include idle

omit [DecidableEq S] [DecidableEq T] in
private theorem exists_idle (Z : K → StatefulOracle S) (t : ℕ) :
    ∃ φ, IsState φ ∧ ∀ k σ, ((Z k).beside (O k)).call t *ᵥ tensor φ σ = tensor φ σ := by
  obtain ⟨φ, state, fixed⟩ := idle
  refine ⟨Sum.elim 0 φ, by simpa [IsState, normSq] using state, fun k σ => funext ?_⟩
  rintro ⟨x | x, m⟩
  · exact (actsOn_beside_left _ _ t _ (x, m)).trans (by simp [tensor, mulVec, dotProduct])
  · refine (actsOn_beside_right (Z k) (O k) t m _ x).trans (.trans ?_ (congrArg (· x * σ m) (fixed k)))
    simp [tensor, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem query_left (h : Reachable (fun k => (Z k).beside (O k)) t ψ) (parts : S × A ⊕ B ≃ R)
    (asks : ∀ k a z, ψ' k (parts (.inl (z.1, a)), z.2) = ((Z k).call t *ᵥ fun z => ψ k (parts (.inl (z.1, a)), z.2)) z)
    (rests : ∀ k b m, ψ' k (parts (.inr b), m) = ψ k (parts (.inr b), m)) :
    Reachable (fun k => (Z k).beside (O k)) (t + 1) ψ' := by
  obtain ⟨φ, state, fixed⟩ := exists_idle idle Z t
  refine h.query_part parts (isIsometry_basisMap Sum.inl_injective) state fixed _ (fun k => ?_) asks rests
  ext ⟨_ | _, _⟩ _ <;> simp [Matrix.mul_apply, either, Fintype.sum_prod_type, Matrix.one_apply, basisMap_apply]

theorem query_right (h : Reachable (fun k => (Z k).beside (O k)) t ψ) (parts : T × A ⊕ B ≃ R)
    (asks : ∀ k a m x, ψ' k (parts (.inl (x, a)), m) = (O k *ᵥ fun x => ψ k (parts (.inl (x, a)), m)) x)
    (rests : ∀ k b m, ψ' k (parts (.inr b), m) = ψ k (parts (.inr b), m)) :
    Reachable (fun k => (Z k).beside (O k)) (t + 1) ψ' := by
  obtain ⟨φ, state, fixed⟩ := exists_idle idle Z t
  refine h.query_part parts (isIsometry_basisMap Sum.inr_injective) state fixed (fun k => O k ⊗ₖ 1) (fun k => ?_)
    (fun k a z => by rw [kronecker_one_mulVec, asks]) rests
  ext ⟨_ | _, _⟩ _ <;> simp [Matrix.mul_apply, either, Fintype.sum_prod_type, Matrix.one_apply, basisMap_apply]

end Reachable
end QuantumIdealCipher
