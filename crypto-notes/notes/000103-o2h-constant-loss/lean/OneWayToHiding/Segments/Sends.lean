import OneWayToHiding.Circuits.Programs

/-! # Programs that stop only to output an element of S

For such a program it is enough to follow the state: whatever is lost from it has been found. -/

noncomputable section
namespace OneWayToHiding.Segments
open Matrix Shared.Quantum
variable {a b : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] {A : Attacker a b}

theorem outputs_sub_le (O side : Oracle a b) (S goal : Set (Bits a)) (P : Program a b Q) (Ψ Φ : Ket (Q → Bool)) :
    P.outputs O side S goal (Ψ - Φ) ≤ 2 * (P.outputs O side S goal Ψ + P.outputs O side S goal Φ) := by
  induction P generalizing Ψ Φ with
  | nil => simp
  | cons i P ih =>
    have : i.outputs goal (Ψ - Φ) ≤ 2 * (i.outputs goal Ψ + i.outputs goal Φ) := by
      cases i with
      | outputIf q r =>
        simp only [Instruction.outputs, outcomeProb_eq_normSq, mulVec_sub]
        generalize proj _ *ᵥ Ψ = x
        generalize proj _ *ᵥ Φ = y
        linarith [normSq_sub x y, normSq_add x y, normSq_nonneg (x + y)]
      | _ => simp [Instruction.outputs]
    simp only [Program.outputs_cons, mulVec_sub]
    linarith [ih (i.op O side S *ᵥ Ψ) (i.op O side S *ᵥ Φ)]

theorem outputs_univ (O side : Oracle a b) (S : Set (Bits a)) {P : Program a b Q} (h : ∀ q, .giveUpIf q ∉ P) (Ψ : Ket (Q → Bool)) :
    P.outputs O side S Set.univ Ψ = normSq Ψ - normSq (P.op O side S *ᵥ Ψ) := by
  induction P generalizing Ψ with
  | nil => simp
  | cons i P ih =>
    have : i.outputs Set.univ Ψ + normSq (i.op O side S *ᵥ Ψ) = normSq Ψ := by
      cases i <;> simp only [Instruction.outputs, Instruction.op, zero_add, ← outcomeProb_eq_normSq]
      case apply o => exact IsIsometry.normSq_mulVec (o.isUnitary_op O side) Ψ
      case test w =>
        rw [onWires_xorOracle_eq]; exact (isIsometry_basisMap (answer_involutive w _).injective).normSq_mulVec Ψ
      case outputIf q r => simpa using outcomeProb_add_not Ψ (· q = true)
      case giveUpIf q => exact (h q (.head _)).elim
    rw [Program.outputs_cons, ih fun q hq => h q (.tail _ hq), Program.op_cons, ← mulVec_mulVec]; linarith

/-- From the state `Ψ`, the program either outputs an element of S or reaches its end in the state `Ψ'`. -/
structure Sends (e : Environment A) (P : Program a b Q) (Ψ Ψ' : Ket (Q → Bool)) : Prop where
  op_eq : P.op e.O e.side e.S *ᵥ Ψ = Ψ'
  sound : P.outputs e.O e.side e.S e.Sᶜ Ψ = 0
  persists : ∀ q, .giveUpIf q ∉ P

namespace Sends
variable {e : Environment A} {P P' : Program a b Q} {Ψ Ψ' Φ Φ' : Ket (Q → Bool)}

theorem nil : Sends e [] Ψ Ψ := ⟨one_mulVec Ψ, rfl, by simp⟩

theorem operation {o : Operation a b Q} (h : (Instruction.apply o).op e.O e.side e.S *ᵥ Ψ = Ψ') : Sends e [.apply o] Ψ Ψ' :=
  ⟨by rwa [Program.op_cons, Program.op_nil, one_mul], rfl, by simp⟩

theorem append (h : Sends e P Ψ Φ) (h' : Sends e P' Φ Ψ') : Sends e (P ++ P') Ψ Ψ' :=
  ⟨by rw [Program.op_append, ← mulVec_mulVec, h.op_eq, h'.op_eq],
    by rw [Program.outputs_append, h.sound, h.op_eq, h'.sound, add_zero], by simp [h.persists, h'.persists]⟩

theorem congr (h : Sends e P Φ Φ') (before : Ψ = Φ) (after : Ψ' = Φ') : Sends e P Ψ Ψ' := before ▸ after ▸ h

theorem sub (h : Sends e P Ψ Ψ') (h' : Sends e P Φ Φ') : Sends e P (Ψ - Φ) (Ψ' - Φ') :=
  ⟨by rw [mulVec_sub, h.op_eq, h'.op_eq],
    le_antisymm ((outputs_sub_le ..).trans (by simp [h.sound, h'.sound])) (Program.outputs_nonneg ..), h.persists⟩

theorem add (h : Sends e P Ψ Ψ') (h' : Sends e P Φ Φ') : Sends e P (Ψ + Φ) (Ψ' + Φ') :=
  (h.sub ((h'.sub h').sub h')).congr (by simp) (by simp)

theorem outputs_eq (h : Sends e P Ψ Ψ') {goal : Set (Bits a)} (sub : e.S ⊆ goal) :
    P.outputs e.O e.side e.S goal Ψ = normSq Ψ - normSq Ψ' := by
  rw [← h.op_eq, ← outputs_univ _ _ _ h.persists]
  refine le_antisymm (Program.outputs_mono _ _ _ (Set.subset_univ _) ..) ?_
  rw [← Set.union_compl_self e.S, Program.outputs_union _ _ _ disjoint_compl_right, h.sound, add_zero]
  exact Program.outputs_mono _ _ _ sub ..

end Sends
end OneWayToHiding.Segments
