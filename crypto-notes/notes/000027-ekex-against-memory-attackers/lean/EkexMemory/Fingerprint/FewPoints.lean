import EkexMemory.Fingerprint.Permutations

/-! # The order of very few points

A search among a handful of possibilities overshoots, because its steps are too large. Asking also for a useless permutation of `n` more points
makes the steps small. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion EKEX
open Equiv (Perm)
variable [Model] {β : Type} [Register β] {v s : ℕ} {a : ℝ} {ρ : Perm (Fin v) →* Perm β}

theorem HasStateInverter.padded (few : v ≤ 256) (acts : Acts a ρ) (pos : 0 < s) (w : ℕ) {I n : ℕ} (some : n ≤ 256)
    (index : I = v.factorial * n.factorial) :
    HasStateInverter ρ s (s * w) 0 (trials I * (s * a + testCost s w (len β) + 65 * largeCost)) (√(4 / I) + trials I * testError s w) := by
  obtain ⟨test, testCost_le, tests⟩ := swap_test_guess ρ pos w
  have both : Computes largeCost fun x : Perm (Fin n) × Bool => x.2 && decide (x.1 = 1) :=
    computes_of (s := 2 ^ 40) (by circuit) (by unfold largeCost; circuit)
  obtain ⟨check, checkCost, checks⟩ : ∃ p : Program ((Perm (Fin v) × Perm (Fin n)) × (Fin s → β) × (Fin (s * w) → β)) Bool,
      p.cost ≤ s * a + testCost s w (len β) + largeCost ∧ ∀ H φ g g' z, IsFree ρ φ → p.Sends H (testError s w)
        ((value g' ⊠ value z) ⊠ copies s (state (moved (ρ g) φ)) ⊠ copies (s * w) (state φ)) (value (decide (g' = g) && decide (z = 1))) := by
    apply Program.exists_of
    · intro H φ g g' z free
      steps [acts.sends_undo (H := H) s g' (moved_moved ρ g'⁻¹ g φ), tests H φ g g' free,
        both.sends₂ (H := H) (f := fun (z : Perm (Fin n)) b => b && decide (z = 1)) z (decide (g' = g))]
      simp
    · count_gates
      change s * a + _ ≤ _
      linarith
  obtain ⟨find, findCost, finds⟩ := search (I := I) (element := fun _ : Unit => 1) (groupOps_pair (c := v) (v := n) (by omega) (by omega))
    (computes_of (Circuit.fst.congr fun _ => mul_one _) (by unfold largeCost; circuit)) (by simp [index, Fintype.card_perm])
    (Nat.one_le_cast.2 (index ▸ Nat.mul_pos v.factorial_pos n.factorial_pos)) (Program.keep .second) check
  refine ⟨_, _, .wire .refl, ((Program.wire (IsWiring.comm.trans (IsWiring.withUnit.trans .comm))).andThen find).andThen .fst, le_rfl, ?_, fun H φ free =>
    ⟨_, isState_product fun _ => free.isState, by rw [state_product]; exact Program.sends_wire _ fun _ _ => rfl, fun g => ?_⟩⟩
  · count_gates
    rw [zero_add, add_zero]
    exact findCost.trans (mul_le_mul_of_nonneg_left (by count_gates; linarith) (by unfold trials; positivity))
  have unit : IsState (moved (ρ g) φ) := (normSq_comp_equiv φ _).trans free.isState
  have found := finds H (g, 1) (ket ()) _ (fun _ => 0) (testError s w) (isState_ket _)
    ((isState_product fun _ : Fin s => unit).tensor (isState_product fun _ : Fin (s * w) => free.isState))
    (fun _ => by rw [state_ket]; exact .keep Split.takes_second) fun ⟨g', z⟩ => by
      simpa only [state_tensor, state_product, value_pair, Prod.mk.injEq, Bool.decide_and] using checks H φ g g' z free
  rw [state_tensor, state_product, value_pair] at found
  refine (((Program.sends_wire _ fun x y => ?_).andThen found).andThen (Program.sends_fst _ _)).weaken (by simp)
  change (state (ket ())).op () () * _ = _
  rw [show (state (ket ())).op () () = 1 by simp [state, ketbra_apply], one_mul]
  exact mul_comm _ _

end EkexMemory
