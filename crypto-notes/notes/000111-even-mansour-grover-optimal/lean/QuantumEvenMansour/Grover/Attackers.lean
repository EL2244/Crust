import QuantumEvenMansour.Grover.AskFirst
import QuantumEvenMansour.Hierarchy

/-! # In each model, an attacker can ask for one value of the cipher and then query the rounds

We build the attacker in the Q1 model, which is the weakest. -/

namespace QuantumEvenMansour.Grover
open Equiv Matrix Shared.Quantum
variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] {n r q c : ℕ}

theorem outcomeProb_ket_tensor (b : Q) (v : Ket W) (E : W → Prop) :
    outcomeProb (tensor (ket b) v) (fun p => E p.2) = outcomeProb v E := by
  simpa using outcomeProb_tensor (ket b) v (fun _ => True) E

theorem controlled_ket_tensor (U : Q → Op W) (b : Q) (v : Ket W) :
    controlled U *ᵥ tensor (ket b) v = tensor (ket b) (U b *ᵥ v) := by
  funext ⟨a, w⟩
  by_cases same : a = b <;> simp [controlled_mulVec, ket_apply, same, ← Pi.zero_def]

variable [DecidableEq W] {U : Block n → (Fin r → Perm (Block n)) → Op W} {φ : Ket W}

/-- The attacker asks for the value `y` of the cipher at `x`, applies `U y` to `φ`, and returns what it measures. -/
theorem exists_attacker (h : ∀ y, QueryImplements oracle (U y) c) (state : IsState φ) (hr : 1 ≤ r) (few : c + 1 ≤ q)
    (model : Model) (x : Bool × Block n) :
    ∃ A : Attacker n r q Unit W model, ∀ P E w, A.prob P E () w = ‖(U (bothWays E x) P *ᵥ φ) w‖ ^ 2 := by
  have := state.nonempty
  -- A register keeps the answer `y` and controls the rest, so that the unitaries between the queries do not depend on it.
  obtain ⟨size, run⟩ := QuerySteps.exists_run
    (QueryImplements.controlled h ((Fin r → Perm (Block n)) × Block n) Prod.fst fun p => tensor (ket p.2) φ)
  let padded (y : Block n) (v : Ket W) : Ket (QueryRegister n r × Fin (size + 1) × Block n × W) :=
    tensor (ket ((⟨0, hr⟩, x), 0)) (tensor (ket 0) (tensor (ket y) v))
  have inner (y y' v v') : braket (padded y v) (padded y' v') = braket (tensor (ket y) v) (tensor (ket y') v') := by
    simp only [padded, braket_tensor, (isState_ket _).braket_self, one_mul]
  obtain ⟨V, step, hV, hstep, reaches⟩ := run (Fin (size + 1) × Block n × W)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact size.le_succ.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos))
    (fun p => padded p.2 φ) (fun p => padded p.2 (U p.2 p.1 *ᵥ φ)) (funext₂ fun _ _ => inner ..)
    (funext₂ fun _ _ => by simp only [Shared.Quantum.gram, inner, controlled_ket_tensor])
  obtain ⟨A, M, queries, prob⟩ := exists_askFirst x (fun y => V *ᵥ padded y φ)
    (fun _ => hV.isState_mulVec ((isState_ket _).tensor ((isState_ket _).tensor ((isState_ket _).tensor state))))
    step hstep c (·.2.2.2)
  obtain ⟨B, same⟩ := q1_le hr model (.q1 A (queries.trans_le few) M)
  refine ⟨B, fun P E w => ?_⟩
  rw [same]
  refine (prob (oracle P) (bothWays E) w).trans ?_
  rw [reaches (P, bothWays E x), ← outcomeProb_single]
  exact (outcomeProb_ket_tensor _ _ fun p : Fin (size + 1) × Block n × W => p.2.2 = w).trans
    ((outcomeProb_ket_tensor _ _ fun p : Block n × W => p.2 = w).trans (outcomeProb_ket_tensor _ _ (· = w)))

end QuantumEvenMansour.Grover
