import CollisionMemory.Model.QueryStates
import CollisionMemory.Moments.Blocks
import CollisionMemory.Moments.OneQuery

/-! # A computation as a sum over histories, and the growth of its energy -/

noncomputable section
namespace CollisionMemory.Moments
open Finset Function Matrix Shared.Quantum
variable {ι X Y L R : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype L] [DecidableEq L]

section Query
variable (Q : Query X Y L) (Ψ : HistorySum X Y L)

/-- The part of `Ψ` that asks for position `j`. -/
def asking (j : X) : HistorySum X Y L := (Q.P j).mulVecLin.comp Ψ

/-- After a query, the history has one more answer `v` at the position `j` that was asked. -/
def answered : HistorySum X Y L :=
  ∑ j, ∑ v, (Q.O j v).mulVecLin.comp ((asking Q Ψ j).comp (LinearMap.funLeft ℂ ℂ fun h => update h j (v :: h j)))

theorem asking_answered (j : X) (φ : X → Weight Y) (u : Weight Y) :
    asking Q (answered Q Ψ) j (slot φ j u) = reply (Q.O j) ((asking Q Ψ j).comp (slot φ j)) u := by
  have longer (v : Y) : LinearMap.funLeft ℂ ℂ (fun h : X → List Y => update h j (v :: h j)) (slot φ j u) =
      slot φ j fun w => u (v :: w) := funext fun h => by
    change u (update h j (v :: h j) j) * ∏ i ∈ univ.erase j, φ i (update h j (v :: h j) i) = u (v :: h j) * _
    rw [update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
  simp only [asking, answered, reply_apply, LinearMap.comp_apply, mulVecLin_apply, LinearMap.sum_apply, mulVec_sum,
    mulVec_mulVec, Q.commute, ← Matrix.mul_assoc]
  rw [sum_eq_single j]
  · simp only [(Q.isProjection j).mul_self, longer]
  · intro i _ ne
    simp only [Q.orthogonal ne.symm, Matrix.zero_mul, zero_mulVec, sum_const_zero]
  · simp

theorem answered_always (f : X → Y) :
    answered Q Ψ (product fun j => always (f j)) = Q.op f *ᵥ Ψ (product fun j => always (f j)) := by
  rw [← Q.sum_mulVec (answered Q Ψ _), Query.op, Matrix.sum_mulVec]
  refine sum_congr rfl fun j _ => ?_
  have here := product_update (fun j => always (f j)) j (always (f j))
  rw [update_eq_self j fun j => always (f j)] at here
  rw [here, ← mulVec_mulVec]
  exact (asking_answered Q Ψ j _ _).trans (reply_always _ _ _)

omit [DecidableEq X] [Fintype Y] in
theorem sum_energy_asking (Φ : X → Law (Weight Y)) : ∑ j, energy (asking Q Ψ j) Φ = energy Ψ Φ :=
  (Law.ex_sum _ _ _).symm.trans (Law.ex_congr _ fun _ => Q.sum_normSq _)

theorem Grows.energy_le {γ z : ℝ} {Φ : X → Law (Weight Y)} {j : X} {F₀ : Law (Weight Y)} (h : Grows γ z (Φ j) F₀) :
    energy (asking Q (answered Q Ψ) j) Φ ≤ γ * energy (asking Q Ψ j) Φ + z * energy (asking Q Ψ j) (update Φ j F₀) := by
  have resample (Ψ' : HistorySum X Y L) := energy_update Ψ' Φ j (Φ j)
  rw [update_eq_self] at resample
  rw [resample, resample, energy_update, ← Law.ex_const_mul, ← Law.ex_const_mul, ← Law.ex_add]
  simp only [asking_answered]
  exact Law.ex_mono _ fun φ => h L (Q.O j) (Q.isUnitary j) _

end Query

/-- The part of `Ψ` with a given record. -/
def slice (Ψ : HistorySum X Y (L × R)) (record : R) : HistorySum X Y L :=
  (LinearMap.funLeft ℂ ℂ fun m => (m, record)).comp Ψ

variable (A : Computation X Y)

/-- The state after `t` queries, as a sum over histories. -/
def run : (t : ℕ) → HistorySum X Y (A.Memory × (Fin (t + 1) → A.Entry))
  | 0 => (LinearMap.proj fun _ => [] : ((X → List Y) → ℂ) →ₗ[ℂ] ℂ).smulRight fun z => A.start (z.1, z.2 0)
  | t + 1 => LinearMap.pi fun z => (LinearMap.proj (z.1, z.2 (Fin.last _)) : Ket (A.Memory × A.Entry) →ₗ[ℂ] ℂ).comp
      ((A.step t).mulVecLin.comp (answered (A.query t) (slice (run t) (Fin.init z.2))))

theorem run_succ (t : ℕ) (H : (X → List Y) → ℂ) (z : A.Memory × (Fin (t + 2) → A.Entry)) : run A (t + 1) H z =
    (A.step t *ᵥ answered (A.query t) (slice (run A t) (Fin.init z.2)) H) (z.1, z.2 (Fin.last _)) := rfl

/-- The true state adds up the histories in which all answers are right. -/
theorem run_always (t : ℕ) (f : X → Y) : run A t (product fun j => always (f j)) = A.state t f := by
  induction t with
  | zero =>
    ext ⟨m, record⟩
    change (∏ j, always (f j) []) * A.start (m, record 0) = A.start (m, record 0)
    simp [always]
  | succ t ih =>
    ext ⟨m, record⟩
    rw [run_succ, answered_always, mulVec_mulVec]
    simp only [Computation.state, ← ih]
    rfl

omit [DecidableEq X] [Fintype Y] [DecidableEq L] in
theorem sum_energy_slice [Fintype R] (Ψ : HistorySum X Y (L × R)) (Φ : X → Law (Weight Y)) :
    ∑ record, energy (slice Ψ record) Φ = energy Ψ Φ :=
  (Law.ex_sum _ _ _).symm.trans (Law.ex_congr _ fun φ => (normSq_eq_sum_snd (Ψ (product φ))).symm)

theorem energy_run_zero (Φ : X → Law (Weight Y)) : energy (run A 0) Φ = ∏ j, (Φ j).ex fun u => ‖u []‖ ^ 2 := by
  have unit : (normSq fun z : A.Memory × (Fin 1 → A.Entry) => A.start (z.1, z.2 0)) = 1 :=
    (normSq_comp_equiv A.start ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) _))).trans A.start_isState
  rw [← Law.ex_pi_prod Φ fun _ u => ‖u []‖ ^ 2]
  refine Law.ex_congr _ fun φ => ?_
  change normSq ((∏ j, φ j []) • fun z : A.Memory × (Fin 1 → A.Entry) => A.start (z.1, z.2 0)) = _
  rw [normSq_smul, unit, mul_one, norm_prod, prod_pow]

theorem energy_run_succ (t : ℕ) (Φ : X → Law (Weight Y)) :
    energy (run A (t + 1)) Φ = ∑ record, energy (answered (A.query t) (slice (run A t) record)) Φ := by
  refine (Law.ex_congr _ fun φ => ?_).trans (Law.ex_sum _ _ _)
  rw [normSq, A.sum_succ]
  simp only [run_succ, Fin.init_snoc, Fin.snoc_last]
  exact sum_congr rfl fun record _ => (A.step_isIsometry t).normSq_mulVec _

/-- Give the positions of a tuple the registers `F`, which start empty and grow at the rate `z`, and give the other positions
values. Summed over the tuples, the energy after `t` queries is at most `γ^t (zt)^k`, where `k` is the size of the tuples. -/
theorem sum_energy_le {γ z : ℝ} (one_le : 1 ≤ γ) (two_le : 2 ≤ z) (μ : X → Law Y) (F : X → Finset ι → Law (Weight Y))
    (empty : ∀ j B, ((F j B).ex fun u => ‖u []‖ ^ 2) = 0) (grows : ∀ j B, Grows γ z (F j B) ((μ j).map always)) (t : ℕ) :
    ∑ J : ι → X, choices (block J) * energy (run A t) (fun j => if block J j = ∅ then (μ j).map always else F j (block J j)) ≤
      γ ^ t * (z * t) ^ Fintype.card ι := by
  let Φ (B : X → Finset ι) (j : X) := if B j = ∅ then (μ j).map always else F j (B j)
  refine sum_tuples_le (W := fun t B => energy (run A t) (Φ B))
    (share := fun t j B => ∑ record, energy (asking (A.query t) (slice (run A t) record) j) (Φ B))
    (zero_le_one.trans one_le) two_le (fun t j B => sum_nonneg fun _ _ => energy_nonneg _ _) (fun t B => ?_) (fun B => ?_)
    (fun t B => ?_) t
  · rw [sum_comm]
    simp only [sum_energy_asking, sum_energy_slice]
  · refine (energy_run_zero A _).trans (prod_congr rfl fun j _ => ?_)
    by_cases h : B j = ∅
    · simp [Φ, h, always]
    · simp only [Φ, ite_eq_right h, empty]
  · rw [energy_run_succ]
    simp only [← sum_energy_asking (A.query t) (answered _ _)]
    rw [sum_comm, Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases h : B j = ∅
    · have same : Grows 1 0 (Φ B j) ((μ j).map always) := by simpa only [Φ, ite_eq_left h] using grows_always (μ j)
      rw [ite_eq_left h, add_zero, Finset.mul_sum]
      refine sum_le_sum fun record _ => (same.energy_le _ _).trans ?_
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right one_le (energy_nonneg _ _)
    · have more : Grows γ z (Φ B j) ((μ j).map always) := by simpa only [Φ, ite_eq_right h] using grows j (B j)
      have closed : Φ (update B j ∅) = update (Φ B) j ((μ j).map always) := funext fun i => by
        by_cases eq : i = j
        · subst eq
          simp only [Φ, update_self, ite_true]
        · simp only [Φ, update_of_ne eq]
      rw [ite_eq_right h, Finset.mul_sum, ← sum_add_distrib, Finset.mul_sum, closed]
      refine sum_le_sum fun record _ => (more.energy_le _ _).trans ?_
      rw [mul_add]
      exact add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg (zero_le_two.trans two_le) (energy_nonneg _ _)) one_le)

end CollisionMemory.Moments
