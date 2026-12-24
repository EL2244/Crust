import QuantumSponge.Definitions.Model
import Shared.Quantum.Compressed.Stateful
import Shared.LinearAlgebra.VectorNorm

/-! # The hybrid argument (Lemma 9.12)

A *world* keeps all its randomness in a quantum memory. If a map between the memories of two worlds nearly commutes with each
query, then the errors add up, also for a distinguisher whose measurements choose its queries. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum
open scoped Kronecker
variable {Q Kind T T' W W' ι : Type} {R : Kind → Type}

/-! ## Vectors on a workspace and a memory -/

/-- The state of the memory beside the basis state `w` of the workspace. -/
def memoryAt (ψ : Ket (W × T)) (w : W) : Ket T := fun m => ψ (w, m)

/-- Applies `Θ` to the memory. -/
def onMemory [Fintype T] (Θ : Matrix T' T ℂ) (ψ : Ket (W × T)) : Ket (W × T') := fun x => (Θ *ᵥ memoryAt ψ x.1) x.2

/-- The memory lies in the subspace `V`. -/
def MemoryIn (V : Submodule ℂ (Ket T)) (ψ : Ket (W × T)) : Prop := ∀ w, memoryAt ψ w ∈ V

variable [Fintype Q] [∀ κ, Fintype (R κ)] [Fintype T] [Fintype T']

theorem norm_le_of_memoryAt [Fintype W] {χ : Ket (W × T')} {ψ : Ket (W × T)} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ w, ‖memoryAt χ w‖₂ ≤ ε * ‖memoryAt ψ w‖₂) : ‖χ‖₂ ≤ ε * ‖ψ‖₂ := by
  refine Real.sqrt_sq hε ▸ norm₂_le_sqrt_mul ?_
  rw [normSq_eq_sum_fst, normSq_eq_sum_fst, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [← norm₂_sq, ← norm₂_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm₂_nonneg _) (h w) 2

/-- Minkowski's inequality. -/
theorem sqrt_sum_le_add [Fintype ι] {a b : ι → ℝ} {χ : ι → Ket T} {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, √(a i) ≤ √(b i) + ε * ‖χ i‖₂) : √(∑ i, a i) ≤ √(∑ i, b i) + ε * √(∑ i, normSq (χ i)) := by
  have norm {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) : √(∑ i, a i) = l2Norm fun i => √(a i) := by
    simp only [l2Norm_real, Real.sq_sqrt (ha _)]
  rw [norm ha, norm hb, norm fun i => normSq_nonneg (χ i), ← abs_of_nonneg hε, ← l2Norm_real_smul]
  simp only [← norm₂_eq_sqrt]
  exact (l2Norm_mono fun i => abs_le_abs_of_nonneg (Real.sqrt_nonneg _) (h i)).trans (l2Norm_add_le _ _)

theorem norm_onMemory_le [Fintype W] {Θ : Matrix T' T ℂ} (hΘ : ∀ ψ, ‖Θ *ᵥ ψ‖₂ ≤ ‖ψ‖₂) (ψ : Ket (W × T)) :
    ‖onMemory Θ ψ‖₂ ≤ ‖ψ‖₂ := by
  rw [norm₂_le_norm₂, normSq_eq_sum_fst, normSq_eq_sum_fst]
  exact sum_le_sum fun w _ => norm₂_le_norm₂.1 (hΘ (memoryAt ψ w))

variable [DecidableEq T] [DecidableEq T']

theorem memoryAt_kronecker [Fintype W] (M : Matrix W' W ℂ) (ψ : Ket (W × T)) (w' : W') :
    memoryAt (M ⊗ₖ (1 : Op T) *ᵥ ψ) w' = ∑ w, M w' w • memoryAt ψ w := by
  funext m
  rw [memoryAt, kronecker_one_mulVec, Finset.sum_apply]
  rfl

theorem onMemory_kronecker [Fintype W] (M : Matrix W' W ℂ) (Θ : Matrix T' T ℂ) (ψ : Ket (W × T)) :
    M ⊗ₖ (1 : Op T') *ᵥ onMemory Θ ψ = onMemory Θ (M ⊗ₖ (1 : Op T) *ᵥ ψ) := by
  funext x
  rw [onMemory, memoryAt_kronecker, mulVec_sum, Finset.sum_apply, kronecker_one_mulVec]
  simp only [mulVec_smul]
  rfl

theorem sum_normSq_kronecker [Fintype W] [Fintype W'] [Fintype ι] {M : ι → Matrix W' W ℂ}
    (complete : ∀ ψ, ∑ i, normSq (M i *ᵥ ψ) = normSq ψ) (ψ : Ket (W × T)) :
    ∑ i, normSq (M i ⊗ₖ (1 : Op T) *ᵥ ψ) = normSq ψ := by
  simp only [normSq_eq_sum_snd (κ := T), kronecker_one_mulVec]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => complete _

omit [DecidableEq T] [DecidableEq T'] in
theorem normSq_applyOuter [Fintype W] {O : Matrix (Q × T') (Q × T) ℂ} (hO : ∀ ψ, normSq (O *ᵥ ψ) = normSq ψ) (ψ : Ket ((Q × W) × T)) :
    normSq (applyOuter O ψ) = normSq ψ := by
  rw [normSq_eq_sum_workSlice, normSq_eq_sum_workSlice]
  exact sum_congr rfl fun w _ => hO (workSlice w ψ)

omit [DecidableEq T] in
theorem norm_applyOuter_sub [Fintype W] {O : Op (Q × T)} (hO : ∀ ψ, normSq (O *ᵥ ψ) = normSq ψ) (ψ χ : Ket ((Q × W) × T)) :
    ‖applyOuter O ψ - applyOuter O χ‖₂ = ‖ψ - χ‖₂ := by
  rw [norm₂_eq_sqrt, norm₂_eq_sqrt, ← normSq_applyOuter hO (ψ - χ)]
  congr 2
  exact funext fun x => (congrFun (mulVec_sub O (workSlice x.1.2 ψ) (workSlice x.1.2 χ)) _).symm

/-! ## Worlds -/

/-- The unitaries on a memory `T` that answer a call and each kind of hash query. -/
structure World (Q : Type) [Fintype Q] (R : Kind → Type) [∀ κ, Fintype (R κ)] (T : Type) [Fintype T] : Type where
  call : Op (Q × T)
  hash : ∀ κ, Op (R κ × T)
  normSq_call : ∀ ψ, normSq (call *ᵥ ψ) = normSq ψ
  normSq_hash : ∀ κ ψ, normSq (hash κ *ᵥ ψ) = normSq ψ

/-- The probability of the output `b`, from the joint state `ψ`. -/
def World.prob (w : World Q R T) (b : Bool) [Fintype W] (D : Distinguisher Q R W) : Ket (W × T) → ℝ :=
  D.rec (motive := fun W _ _ => Ket (W × T) → ℝ) (fun b' ψ => if b' = b then normSq ψ else 0)
    (fun M _ _ next ψ => ∑ i, next i (M i ⊗ₖ (1 : Op T) *ᵥ ψ)) (fun _ next ψ => next (applyOuter w.call ψ))
    fun κ _ next ψ => next (applyOuter (w.hash κ) ψ)

namespace World
variable (w : World Q R T) (b : Bool) [Fintype W]

theorem prob_nonneg (D : Distinguisher Q R W) : ∀ ψ, 0 ≤ w.prob b D ψ := by
  induction D with
  | output b' => exact fun ψ => ite_nonneg (normSq_nonneg ψ) le_rfl
  | measure M _ next ih => exact fun ψ => sum_nonneg fun i _ => ih i _
  | call next ih => exact fun ψ => ih _
  | hash κ next ih => exact fun ψ => ih _

theorem prob_true_add_false (D : Distinguisher Q R W) : ∀ ψ, w.prob true D ψ + w.prob false D ψ = normSq ψ := by
  induction D with
  | output b' => intro ψ; cases b'; exacts [zero_add _, add_zero _]
  | measure M complete next ih =>
    exact fun ψ => (sum_add_distrib.symm.trans (sum_congr rfl fun i _ => ih i _)).trans (sum_normSq_kronecker complete ψ)
  | call next ih => exact fun ψ => (ih _).trans (normSq_applyOuter w.normSq_call ψ)
  | hash κ next ih => exact fun ψ => (ih _).trans (normSq_applyOuter (w.normSq_hash κ) ψ)

/-- Close states give close amplitudes. -/
theorem sqrt_prob_le (D : Distinguisher Q R W) : ∀ ψ χ, √(w.prob b D ψ) ≤ √(w.prob b D χ) + ‖ψ - χ‖₂ := by
  induction D with
  | output b' =>
    intro ψ χ
    show √(if b' = b then normSq ψ else 0) ≤ √(if b' = b then normSq χ else 0) + _
    split_ifs
    · simpa only [← norm₂_eq_sqrt] using sub_le_iff_le_add'.1 (l2Norm_sub_l2Norm_le ψ χ)
    · exact le_add_of_nonneg_right (norm₂_nonneg _)
  | measure M complete next ih =>
    intro ψ χ
    rw [← one_mul ‖ψ - χ‖₂, norm₂_eq_sqrt, ← sum_normSq_kronecker complete]
    refine sqrt_sum_le_add zero_le_one (fun i => w.prob_nonneg b (next i) _) (fun i => w.prob_nonneg b (next i) _) fun i => ?_
    rw [one_mul, mulVec_sub]
    exact ih i _ _
  | call next ih => intro ψ χ; rw [← norm_applyOuter_sub w.normSq_call]; exact ih _ _
  | hash κ next ih => intro ψ χ; rw [← norm_applyOuter_sub (w.normSq_hash κ)]; exact ih _ _

end World

/-- As long as the total cost stays within `n`, the query `O` of cost `ℓ` takes the memory from `V t` to `V (t + ℓ)`, and `Θ` carries it
to `O'` up to the error `ℓ δ`. -/
def Carries (Θ : Matrix T' T ℂ) (V : ℕ → Submodule ℂ (Ket T)) (n : ℕ) (δ : ℝ) (ℓ : ℕ) (O : Op (Q × T)) (O' : Op (Q × T')) : Prop :=
  ∀ t, t + ℓ ≤ n → ∀ ψ, MemoryIn (V t) ψ →
    MemoryIn (V (t + ℓ)) (O *ᵥ ψ) ∧ ‖O' *ᵥ onMemory Θ ψ - onMemory Θ (O *ᵥ ψ)‖₂ ≤ ℓ * δ * ‖ψ‖₂

variable {Θ : Matrix T' T ℂ} {V : ℕ → Submodule ℂ (Ket T)} {n : ℕ} {δ : ℝ}

omit [DecidableEq T] [DecidableEq T'] in
theorem Carries.applyOuter [Fintype W] {ℓ t : ℕ} {O : Op (Q × T)} {O' : Op (Q × T')} (h : Carries Θ V n δ ℓ O O') (hδ : 0 ≤ δ)
    (ht : t + ℓ ≤ n) {ψ : Ket ((Q × W) × T)} (hψ : MemoryIn (V t) ψ) :
    MemoryIn (V (t + ℓ)) (applyOuter O ψ) ∧ ‖applyOuter O' (onMemory Θ ψ) - onMemory Θ (applyOuter O ψ)‖₂ ≤ ℓ * δ * ‖ψ‖₂ := by
  have each (w : W) := h t ht (workSlice w ψ) fun q => hψ (q, w)
  exact ⟨fun x => (each x.2).1 x.1, norm₂_le_of_workSlice (by positivity) fun w => (each w).2⟩

/-- **Lemma 9.12.** The amplitude of an output grows by at most `δ` for each unit of cost. -/
theorem World.hybrid {w : World Q R T} {w' : World Q R T'} {price : Kind → ℕ} (hΘ : ∀ ψ, ‖Θ *ᵥ ψ‖₂ ≤ ‖ψ‖₂) (hδ : 0 ≤ δ)
    (call : Carries Θ V n δ 1 w.call w'.call) (hash : ∀ κ, Carries Θ V n δ (price κ) (w.hash κ) (w'.hash κ))
    (b : Bool) [Fintype W] (D : Distinguisher Q R W) :
    ∀ (t k : ℕ) ψ, D.cost 1 price ≤ k → t + k ≤ n → MemoryIn (V t) ψ →
      √(w'.prob b D (onMemory Θ ψ)) ≤ √(w.prob b D ψ) + k * δ * ‖ψ‖₂ := by
  have query {F W : Type} [Fintype F] [Fintype W] {O : Op (F × T)} {O' : Op (F × T')} {ℓ : ℕ} (h : Carries Θ V n δ ℓ O O')
      (hO : ∀ ψ, normSq (O *ᵥ ψ) = normSq ψ) (D : Distinguisher Q R (F × W))
      (ih : ∀ (t k : ℕ) ψ, D.cost 1 price ≤ k → t + k ≤ n → MemoryIn (V t) ψ →
        √(w'.prob b D (onMemory Θ ψ)) ≤ √(w.prob b D ψ) + k * δ * ‖ψ‖₂)
      (t k : ℕ) (ψ) (cost : ℓ + D.cost 1 price ≤ k) (ht : t + k ≤ n) (hψ : MemoryIn (V t) ψ) :
      √(w'.prob b D (applyOuter O' (onMemory Θ ψ))) ≤ √(w.prob b D (applyOuter O ψ)) + k * δ * ‖ψ‖₂ := by
    obtain ⟨k, rfl⟩ : ∃ k', k = ℓ + k' := ⟨k - ℓ, by omega⟩
    obtain ⟨stays, error⟩ := h.applyOuter hδ (by omega) hψ
    have rest := ih (t + ℓ) k _ (by omega) (by omega) stays
    rw [norm₂_eq_sqrt, normSq_applyOuter hO, ← norm₂_eq_sqrt] at rest
    have := w'.sqrt_prob_le b D (applyOuter O' (onMemory Θ ψ)) (onMemory Θ (applyOuter O ψ))
    push_cast
    linarith
  induction D with
  | output b' =>
    intro t k ψ _ _ _
    refine le_add_of_le_of_nonneg (Real.sqrt_le_sqrt ?_) (by positivity)
    show (if b' = b then _ else _) ≤ if b' = b then _ else _
    split_ifs
    exacts [norm₂_le_norm₂.1 (norm_onMemory_le hΘ ψ), le_rfl]
  | measure M complete next ih =>
    intro t k ψ cost ht hψ
    rw [norm₂_eq_sqrt, ← sum_normSq_kronecker complete]
    refine sqrt_sum_le_add (by positivity) (fun i => w'.prob_nonneg b (next i) _) (fun i => w.prob_nonneg b (next i) _) fun i => ?_
    rw [onMemory_kronecker]
    refine ih i t k _ ((le_sup (f := fun i => (next i).cost 1 price) (mem_univ i)).trans cost) ht fun w' => ?_
    rw [memoryAt_kronecker]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hψ w)
  | call next ih => exact query call w.normSq_call next ih
  | hash κ next ih => exact query (hash κ) (w.normSq_hash κ) next ih

end QuantumSponge
