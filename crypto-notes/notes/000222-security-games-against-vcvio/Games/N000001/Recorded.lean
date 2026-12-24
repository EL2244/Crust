import Aggregate.Outer.Statement.Oracle
import Games.N000001.Quantum
import Games.Layer.Eager
/-! The quantum programs under the bounds for aggregation, which record their classical calls, are quantum adversaries of `Quantum/Statement/Model`. -/
open Sylvanite Matrix Classical Compressed Aggregate.Iop.Oracle
namespace Games.N000001
variable {C V W : Type} {K : ℕ} [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V]

abbrev cells (C V W : Type) (K : ℕ) [Fintype C] [Fintype V] [Fintype W] [AddCommGroup V] : _root_.Quantum.Regs := { X := C, V := V, W := W, K := K }

/-- The tree returns the record. -/
noncomputable def recorded : Prog C V W K → DB C V → _root_.Quantum.Tree (cells C V W K) C (fun _ => V) (DB C V)
  | .stop, D => .ret D
  | .call c k, D => .ask c fun v => recorded (k v) (D.put c v)
  | .layer l k, D => .layer l Common.call (recorded k D)
  | .act 0 .., D => .ret D
  | .act (m + 1) op k, D => .act m op fun o => recorded (k o) D

/-- It keeps the counts, with one call a slot. -/
theorem recorded_caps (P : Prog C V W K) (D) {q d n} (h : P.Caps q d n) :
    (recorded P D).Caps (fun _ => true) (_root_.Quantum.Once (fun _ => true) fun _ v => v) q d n := by
  induction P generalizing D q d n with
  | stop => trivial
  | call c k ih => exact ⟨h.1, fun v => ih v _ (h.2 v)⟩
  | layer l k ih => exact ⟨fun x => ⟨x, rfl, rfl⟩, h.1, h.2.1, ih _ h.2.2⟩
  | act m op k ih =>
    cases m
    · trivial
    · exact ⟨by convert h.1, fun o => ih o _ (h.2 o)⟩

theorem score_eq (h : C → V) (E : DB C V → Prop) (P : Prog C V W K) {q d n} (caps : P.Caps q d n) (ψ D) :
    P.score h (fun D => if E D then 1 else 0) (fun _ _ => 0) ψ D =
      mass ψ * (((up ((recorded P D).shadow ψ)).eval h).map (fun D => decide (E D)) true).toReal := by
  induction P generalizing ψ D q d n with
  | stop => by_cases e : E D <;> simp [Prog.score, recorded, _root_.Quantum.Tree.shadow, up, Comp.eval, PMF.pure_map, e]
  | call c k ih => simp [Prog.score, recorded, _root_.Quantum.Tree.shadow, up, Comp.eval, ih _ (caps.2 _)]
  | layer l k ih =>
    have every : (up (_root_.Quantum.every (S := cells C V W K) (Common.call (R := fun _ => V)))).eval h = PMF.pure h := by
      rw [eval_eq_run, _root_.Quantum.every, up_map, run_bind, run_each _ _ (fun n => h ((Fintype.equivFin _).symm n)) fun n => by simp [up_call, Comp.run]]
      simp [Comp.run, PMF.pure_map]
    rw [Prog.score, ih caps.2.2, recorded, _root_.Quantum.Tree.shadow, up_bind, eval_bind, every, PMF.pure_bind]
    congr 1
    exact Fintype.sum_equiv (ι := Reg C V W K) (κ := Reg C V W K) ⟨fun z => (z.1, fun i => if i ∈ l then z.2.1 i - h (z.1 i) else z.2.1 i, z.2.2),
      fun z => (z.1, fun i => if i ∈ l then z.2.1 i + h (z.1 i) else z.2.1 i, z.2.2),
      fun z => by ext i <;> simp; split_ifs <;> simp, fun z => by ext i <;> simp; split_ifs <;> simp⟩ _ _ fun _ => rfl
  | act m op k ih =>
    have sum : ∑ o, mass (op o *ᵥ ψ) = mass ψ := (Quantum.Instr.mk m op (by convert caps.1)).sum_sq ψ
    have pos (φ : Reg C V W K → ℂ) : 0 ≤ mass φ := by unfold mass; positivity
    simp only [Prog.score, fun o => ih o (caps.2 o)]
    by_cases e : mass ψ = 0
    · rw [e, zero_mul]
      exact Finset.sum_eq_zero fun o _ => by rw [(Finset.sum_eq_zero_iff_of_nonneg fun o _ => pos _).1 (sum.trans e) o (Finset.mem_univ _), zero_mul]
    cases m with
    | zero => exact (e sum.symm).elim
    | succ m =>
      have one : ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => div_nonneg (pos _) (pos _), ← Finset.sum_div, sum, div_self e, ENNReal.ofReal_one]
      simp only [recorded, _root_.Quantum.Tree.shadow, up, Comp.eval, PMF.map_bind, _root_.Quantum.born]
      erw [dif_pos one]
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [ENNReal.toReal_mul, PMF.ofFintype_apply]
      erw [ ENNReal.toReal_ofReal (div_nonneg (pos _) (pos _))]
      rw [← mul_assoc]; erw [mul_div_cancel₀ _ e]

/-- `prob` is the chance of the event for the shadow under the lazy oracle. -/
theorem prob_eq (P : Prog C V W K) {q d n} (caps : P.Caps q d n) (ψ) (hψ : mass ψ = 1) (E : DB C V → Prop) :
    P.prob ψ E = ((rom (unif fun _ => V) (up ((recorded P fun _ => none).shadow ψ))).map (fun D => decide (E D)) true).toReal := by
  rw [rom_eager, PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), Prog.prob, Prog.mean, Finset.sum_div]
  refine Finset.sum_congr (by congr!) fun h _ => ?_
  rw [score_eq h E P caps, hψ, one_mul, ENNReal.toReal_mul, div_eq_inv_mul]
  simp

end Games.N000001
