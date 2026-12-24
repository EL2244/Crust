import QuantumEvenMansour.Basic.Computable
import QuantumEvenMansour.Reductions.Fourier

/-! # States that carry a transcript

Each basis state `i` holds a history, and so determines the set `τ i` of entries that its classical queries have revealed.
Sorting the amplitudes by this set gives the form of state that `ComputableQ1` speaks of. -/

noncomputable section
namespace QuantumEvenMansour.Reduction
open Equiv Matrix Finset Shared.Quantum
open Fintype (card)
variable {n s t : ℕ} {ρ ι κ γ : Type}

/-- The component of `v` with the transcript `σ`. Each entry of `σ` contributes the amplitude 1 / √N. -/
def component (τ : ι → Table (Block n)) (v : Ket ι) (σ : Table (Block n)) : Ket ι :=
  fun i => ((if τ i = σ then (√(card (Block n)) ^ #σ)⁻¹ else 0 : ℝ) : ℂ) * v i

theorem toReal_component (τ : ι → Table (Block n)) (v : Ket ι) (σ : Table (Block n)) (p : ι × Bool) :
    toReal (component τ v σ) p = if τ p.1 = σ then part p.2 (v p.1) / √(card (Block n)) ^ #σ else 0 := by
  rw [toReal, component, part_ofReal_mul, ite_mul, zero_mul, inv_mul_eq_div]

variable [Fintype ι] [Fintype κ] [Fintype γ]

theorem sqLenGiven_component (τ : ι → Table (Block n)) (v : Ket ι) (E : Perm (Block n)) :
    sqLenGiven E (fun σ => toReal (component τ v σ)) = ∑ i, if Extends E⁻¹ (τ i) then ‖v i‖ ^ 2 else 0 := by
  have positive : (0 : ℝ) < card (Block n) := by exact_mod_cast Fintype.card_pos
  rw [sqLenGiven, ← Finset.sum_fiberwise univ τ]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]]
  split_ifs
  · rw [sqLen_toReal, normSq, mul_sum, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [component, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    split_ifs
    · rw [inv_pow, ← pow_mul, mul_comm #σ, pow_mul, Real.sq_sqrt positive.le, mul_inv_cancel_left₀ (pow_pos positive _).ne']
    · ring
  · exact sum_const_zero.symm

theorem computableQ1_mono {ψ : Table (Block n) → (ρ → Perm (Block n)) → ι → ℝ} (h : ComputableQ1 s ψ) (le : s ≤ t) :
    ComputableQ1 t ψ := by
  induction h generalizing t with
  | start _ v short => exact .start t v short
  | map M hM _ ih => exact .map M hM (ih le)
  | query x φ hφ _ ih =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact .query x φ hφ (ih (by omega))
  | classical x _ ih =>
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    exact ComputableQ1.classical x (ih (by omega))

theorem computableQ1_comp {ψ : Table (Block n) → (ρ → Perm (Block n)) → ι → ℝ} (h : ComputableQ1 t ψ) (f : κ → ι)
    (injective : f.Injective) : ComputableQ1 t fun σ P k => ψ σ P (f k) := by
  classical
  have acts (v : ι → ℝ) : (of fun k i => if f k = i then (1 : ℝ) else 0) *ᵥ v = fun k => v (f k) := by
    funext k; simp [mulVec, dotProduct]
  have contraction : IsContraction (of fun k i => if f k = i then (1 : ℝ) else 0) := fun v => by
    simpa only [acts, sqLen, ite_true] using
      sum_select_le (fun _ => True) f (fun _ _ _ _ e => injective e) fun i => sq_nonneg (v i)
  simpa only [acts] using ComputableQ1.map _ (fun _ => contraction) h

/-- `ψ` can be prepared with `t` queries, given that the classical ones are answered as the basis states say. -/
def PreparedQ1 (t : ℕ) (τ : ι → Table (Block n)) (ψ : (ρ → Perm (Block n)) → Ket ι) : Prop :=
  ComputableQ1 t fun σ P => toReal (component τ (ψ P) σ)

namespace PreparedQ1
variable {τ : ι → Table (Block n)} {ψ ψ' : (ρ → Perm (Block n)) → Ket ι}

theorem start {v : Ket ι} (h : IsState v) : PreparedQ1 t (fun _ => ∅) fun _ : ρ → Perm (Block n) => v := by
  have eq (σ : Table (Block n)) : toReal (component (fun _ => ∅) v σ) = if σ = ∅ then toReal v else 0 := by
    funext p
    rw [toReal_component]
    by_cases empty : σ = ∅
    · simp [empty, toReal]
    · rw [ite_eq_right empty, ite_eq_right (Ne.symm empty)]; rfl
  simp only [PreparedQ1, eq]
  exact ComputableQ1.start t _ ((sqLen_toReal v).trans h).le

theorem congr (h : PreparedQ1 t τ ψ) (eq : ∀ P i, ψ P i = ψ' P i) : PreparedQ1 t τ ψ' :=
  (funext fun P => funext (eq P) : ψ = ψ') ▸ h

/-- A contraction that keeps the transcript. -/
theorem map (h : PreparedQ1 t τ ψ) {L : Ket ι → Ket κ} (hL : Contracts L) {τ' : κ → Table (Block n)}
    (keeps : ∀ v σ, component τ' (L v) σ = L (component τ v σ)) : PreparedQ1 t τ' fun P => L (ψ P) := by
  obtain ⟨M, hM, eq⟩ := hL.exists_matrix
  simp only [PreparedQ1, keeps, eq]
  exact ComputableQ1.map (fun _ => M) (fun _ => hM) h

theorem select (h : PreparedQ1 t τ ψ) (p : κ → Prop) [DecidablePred p] (f : κ → ι)
    (once : ∀ k k', p k → p k' → f k = f k' → k = k') (τ' : κ → Table (Block n)) (keeps : ∀ k, p k → τ' k = τ (f k)) :
    PreparedQ1 t τ' fun P k => if p k then ψ P (f k) else 0 :=
  h.map (contracts_select p f once) fun v σ => funext fun k => by
    by_cases hp : p k
    · simp only [component, ite_eq_left hp, keeps k hp]
    · simp only [component, ite_eq_right hp, mul_zero]

omit [Fintype γ] in
theorem _root_.QuantumEvenMansour.Reduction.component_blocks {L : γ → Ket ι → Ket κ} (hL : ∀ g, Contracts (L g))
    (τ : γ → Table (Block n)) (v : Ket (γ × ι)) (σ : Table (Block n)) :
    component (fun p : γ × κ => τ p.1) (fun p => L p.1 (fun i => v (p.1, i)) p.2) σ =
      fun p => L p.1 (fun i => component (fun p => τ p.1) v σ (p.1, i)) p.2 :=
  funext fun p => (congrFun ((hL p.1).map_smul _ fun i => v (p.1, i)) p.2).symm

theorem blocks {τ : γ → Table (Block n)} {ψ : (ρ → Perm (Block n)) → Ket (γ × ι)} (h : PreparedQ1 t (fun p => τ p.1) ψ)
    {L : γ → Ket ι → Ket κ} (hL : ∀ g, Contracts (L g)) :
    PreparedQ1 t (fun p : γ × κ => τ p.1) fun P p => L p.1 (fun i => ψ P (p.1, i)) p.2 :=
  h.map (contracts_blocks hL) (component_blocks hL τ)

theorem phase (h : PreparedQ1 t τ ψ) (x : ι → Point ρ (Block n)) (φ : ι → Block n → ℝ) (hφ : ∀ i y, |φ i y| ≤ 1) :
    PreparedQ1 (t + 1) τ fun P i => φ i (answer P (x i)) * ψ P i := by
  have eq : (fun σ P => toReal (component τ (fun i => φ i (answer P (x i)) * ψ P i) σ)) =
      fun σ => query (fun p => x p.1) (fun p => φ p.1) fun P => toReal (component τ (ψ P) σ) := by
    funext σ P p
    simp only [query, toReal_component, part_ofReal_mul, mul_ite, mul_zero, mul_div_assoc]
  rw [PreparedQ1, eq]
  exact ComputableQ1.query _ _ (fun p => hφ p.1) h

theorem shift {ψ : (ρ → Perm (Block n)) → Ket (ι × Block n)} (h : PreparedQ1 t (fun p => τ p.1) ψ)
    (x : ι → Point ρ (Block n)) (g : ι → Block n → Block n) :
    PreparedQ1 (t + 1) (fun p => τ p.1) fun P => shift (fun i => g i (answer P (x i))) (ψ P) := by
  have transform (_ : ι) := contracts_unitary (isUnitary_walshMatrix (n := n))
  simp only [shift_eq_fourier]
  exact ((h.blocks transform).phase (fun p => x p.1) (fun p y => walsh p.2 (g p.1 y))
    fun _ _ => abs_walsh_le _ _).blocks transform

/-- A classical query at a new point, in the form that `ComputableQ1` has. -/
theorem askNew {τ : ι ⊕ κ → Table (Block n)} {ψ : (ρ → Perm (Block n)) → Ket (ι ⊕ κ)} (h : PreparedQ1 t τ ψ)
    (x : κ → Bool × Block n) :
    PreparedQ1 (t + 1) (Sum.elim (fun i => τ (.inl i)) fun p : κ × Block n => insert (entry (x p.1) p.2) (τ (.inr p.1)))
      fun P => Sum.elim (fun i => ψ P (.inl i)) fun p =>
        if IsMatching (insert (entry (x p.1) p.2) (τ (.inr p.1))) ∧ entry (x p.1) p.2 ∉ τ (.inr p.1) then ψ P (.inr p.1)
        else 0 := by
  have before := computableQ1_comp h _ (Equiv.sumProdDistrib ι κ Bool).symm.injective
  have after := computableQ1_comp (ComputableQ1.classical (fun p : κ × Bool => x p.1) before)
    (fun p : (ι ⊕ κ × Block n) × Bool => p.1.map (fun i => (i, p.2)) fun k => ((k.1, p.2), k.2))
    (by rintro ⟨i | ⟨k, y⟩, b⟩ ⟨i' | ⟨k', y'⟩, b'⟩ same <;> simp_all)
  refine cast (congrArg (ComputableQ1 (t + 1) ·) ?_) after
  funext σ P ⟨i, b⟩
  rw [toReal_component]
  obtain i | ⟨k, y⟩ := i
  · exact toReal_component τ (ψ P) σ (.inl i, b)
  show (if IsMatching σ ∧ entry (x k) y ∈ σ then
    toReal (component τ (ψ P) (σ.erase (entry (x k) y))) (.inr k, b) / √(card (Block n)) else 0) = _
  simp only [toReal_component, Sum.elim_inr]
  generalize entry (x k) y = e, τ (.inr k) = J, √(card (Block n)) = root
  by_cases new : insert e J = σ ∧ e ∉ J
  · obtain ⟨rfl, new⟩ := new
    by_cases matching : IsMatching (insert e J) <;> simp [matching, new, pow_succ, div_div]
  · have : ¬(e ∈ σ ∧ J = σ.erase e) := by rintro ⟨mem, rfl⟩; exact new ⟨insert_erase mem, by simp⟩
    split_ifs <;> first | (simp only [part_zero, zero_div]; done) | rfl | (exfalso; tauto)

end PreparedQ1
end QuantumEvenMansour.Reduction
