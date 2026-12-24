import LogDepthKeys.Classes.Statements
import LogDepthKeys.Classes.BranchingPrograms
import LogDepthKeys.Classes.ParityPrograms

/-!
# Classes that are closed under affine majority reductions (Theorem 6.2)

`L/poly` and `⊕L/poly` have their own files. What remains are circuits of logarithmic depth, with the gates of `NC¹` or
of `AC¹`. Both evaluate formulas, and depths add when circuits are composed.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Real

/-- Circuits whose depth is at most the logarithm of the bound on their size. -/
def HasLogDepthCircuit (gates : GateSet) : Model := fun _ f s => HasCircuit f s (logb 2 s) gates

variable {gates : GateSet} {ℓ d : ℕ} {f : Str ℓ → F2}

theorem hasLogDepthCircuit_two_pow :
    HasLogDepthCircuit gates f (2 ^ d) ↔ ∃ n, ℓ + n ≤ 2 ^ d ∧ InSizeDepth gates (onBool f) n d := by
  rw [HasLogDepthCircuit, hasCircuit_iff, Nat.cast_pow, Nat.cast_ofNat, logb_two_two_pow, Nat.floor_natCast,
    Fintype.card_fin]

/-- Any gates will do that can stand in for the gates with two arguments. -/
theorem isRobust_hasLogDepthCircuit (simulate : ∀ g, GateSet.binary g → InSizeDepth gates g.fn 5 2) :
    IsRobust (HasLogDepthCircuit gates) where
  mono h hs := HasCircuit.mono h hs (logb_natCast_le_logb_natCast one_le_two hs)
  formula {ℓ d f} hd hℓ hf := by
    obtain ⟨n, size, circuit⟩ := hasCircuit_iff.1 hf.hasCircuit
    rw [Nat.floor_natCast] at circuit
    refine hasLogDepthCircuit_two_pow.2 ⟨n * 5, (Nat.le_add_right _ 2).trans (add_le_two_pow_eight hd hℓ ?_),
      (circuit.change_gates simulate).mono le_rfl (by omega)⟩
    exact le_trans (by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos (by omega : d + 3 ≤ 6 * d))
  comp {ℓ m d f g} hd hℓ hf hg := by
    obtain ⟨n, size, outer⟩ := hasLogDepthCircuit_two_pow.1 hf
    have inner (i) : InSizeDepth gates (onBool (g · i)) (2 ^ d) d :=
      (hasLogDepthCircuit_two_pow.1 (hg i)).elim fun _ h => h.2.mono (by omega) le_rfl
    have both := outer.comp (.pi (F := fun x i => onBool (g · i) x) inner)
    refine hasLogDepthCircuit_two_pow.2 ⟨m * 2 ^ d + n, (Nat.le_add_right _ 2).trans (add_le_two_pow_eight hd hℓ ?_),
      (both.mono (by simp) (by omega)).congr fun x => by simp [onBool]⟩
    calc m * 2 ^ d + n ≤ (m + n) * 2 ^ d := by
          rw [add_mul]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right n (Nat.two_pow_pos d)) _
      _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ size
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)

/-- A gate with two arguments is an OR of at most four ANDs. -/
theorem inSizeDepth_andOr_of_binary (g : Gate) (binary : GateSet.binary g) : InSizeDepth .andOr g.fn 5 2 := by
  classical
  have rows : Fintype.card {a // g.fn a = true} ≤ 2 ^ 2 :=
    (Fintype.card_subtype_le _).trans (by simpa using Nat.pow_le_pow_right two_pos binary)
  refine ((InSizeDepth.any fun a : {a // g.fn a = true} => inSizeDepth_forall a.1 false).mono (by omega) le_rfl).congr
    fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [← funext_iff]

theorem closed_NC1 : ClosedUnderReductions (Family.NC 1) := by
  have same : Family.NC 1 = polynomialSize (HasLogDepthCircuit .binary) := by
    simp only [Family.NC, polynomialSize, HasLogDepthCircuit, Nat.cast_pow, logb_pow, rpow_one]
  exact same ▸ (isRobust_hasLogDepthCircuit fun _ h => (InSizeDepth.gate h).mono (by omega) (by omega)).closed

theorem Family.AC1_eq : Family.AC1 = polynomialSize (HasLogDepthCircuit .andOr) := by
  simp only [Family.AC1, polynomialSize, HasLogDepthCircuit, Nat.cast_pow, logb_pow]

theorem closed_AC1 : ClosedUnderReductions Family.AC1 :=
  Family.AC1_eq ▸ (isRobust_hasLogDepthCircuit inSizeDepth_andOr_of_binary).closed

theorem closed_classes : ClosedClasses := by
  simp only [ClosedClasses, List.forall_mem_cons]
  exact ⟨closed_NC1, isRobust_hasBranchingProgram.closed, isRobust_hasParityProgram.closed, closed_AC1, nofun⟩

end LogDepthKeys
