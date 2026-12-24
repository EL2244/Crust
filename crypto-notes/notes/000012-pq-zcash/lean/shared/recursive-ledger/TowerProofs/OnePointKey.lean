import TowerProofs.IopToolkit
/-! One point a key: if G(m) is read from E_m at one fixed block, a party that asks the cipher E both ways is a party that asks G, call for call. -/
open Classical Equiv
namespace TowerProofs
variable {M W O R β : Type} [Fintype M] [Fintype W] [Fintype O] [Fintype R] (p : W) (φ : W ≃ O × R)
def cq (E : M → Perm W) (q : M × (W ⊕ W)) : W := q.2.elim (E q.1) (E q.1).symm
noncomputable def sim (σ : M → Perm W) (r : M → R) : OP (M × (W ⊕ W)) W β → OP M O β
  | .ret a => .ret a
  | .ask q k => .ask q.1 fun y => sim σ r (k (cq (fun m => swap (φ.symm (y, r m)) (σ m p) * σ m) q))
theorem sim_calls (σ : M → Perm W) (r G) (A : OP _ _ β) : ((sim p φ σ r A).calls G).map (·.1) = (A.calls (cq fun m => swap (φ.symm (G m, r m)) (σ m p) * σ m)).map (·.1.1) := by
  induction A with
  | ret => rfl
  | ask q k ih => exact congrArg _ (ih _)
/-- Bad reads G and the keys asked, in order -/
theorem one_point {Bad : (M → O) → List M → Prop} {Q : ℕ} {b : ℝ} (b0 : 0 ≤ b) (h : ∀ A : OP M O β, (∀ G, (A.calls G).length ≤ Q) → (pr fun G => Bad G ((A.calls G).map (·.1))) ≤ b)
    (A : OP (M × (W ⊕ W)) W β) (a : ∀ E, (A.calls (cq E)).length ≤ Q) : (pr fun E : M → Perm W => Bad (fun m => (φ (E m p)).1) ((A.calls (cq E)).map (·.1.1))) ≤ b := by
  have i : Function.Involutive fun x : (M → Perm W) × (M → W) => (fun m => swap (x.2 m) (x.1 m p) * x.1 m, fun m => x.1 m p) := fun x => Prod.ext (funext fun m => by simp [swap_comm (x.2 m), ← mul_assoc]) (funext fun m => by simp)
  have f : ∀ P : (M → Perm W) → Prop, pr P = pr fun x : (M → Perm W) × (M → W) => P x.1 := fun P => by
    have : (0 : ℝ) < Fintype.card (M → W) := Nat.cast_pos.mpr (Fintype.card_pos_iff.2 ⟨fun _ => p⟩)
    rw [pr, pr, Fintype.card_prod, Nat.cast_mul, ← mul_div_mul_right _ _ this.ne', ← Nat.cast_mul, ← Finset.card_univ (α := M → W), ← Finset.card_product]; congr 3; ext; simp
  rw [f, ← pr_equiv i.toPerm]
  refine pr_prod b0 fun σ => ?_
  rw [← pr_equiv (((prodComm _ _).trans (arrowProdEquivProdArrow _ _ _).symm).trans (piCongrRight fun _ => φ.symm) : (M → R) × (M → O) ≃ (M → W))]
  refine pr_prod b0 fun r => le_trans (pr_mono fun G x => ?_) (h (sim p φ σ r A) fun G => by rw [← List.length_map (·.1), sim_calls, List.length_map]; exact a _)
  rw [sim_calls]; convert x using 1; swap; rfl
  funext m; simp [arrowProdEquivProdArrow]
#print axioms one_point
end TowerProofs
