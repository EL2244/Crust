import LossyFunctions.OneShot.Circuits.Gates
import Shared.Quantum.Circuits.Phases
import Shared.Probability.Fourier.Binary

/-!
# The Hadamard transform of a register
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix Shared.Quantum

variable {q m o : ℕ} {z : ℕ → F2}

/-- Hadamard gates on `m` qubits, from the offset `o`. -/
def hadamards (o m : ℕ) : QuantumCode := (List.range m).map fun j => (3, [o + j])

/-- The amplitude `1 / √2`. -/
def invSqrtTwo : ℂ := ((√2)⁻¹ : ℝ)

theorem hadamardOn_ket (t : Fin q) (x : Fin q → Bool) (b : Bool) : hadamardOn t *ᵥ ket (update x t b) =
    invSqrtTwo • (ket (update x t false) + (if b then -1 else 1 : ℂ) • ket (update x t true)) := by
  funext y
  have same (c : Bool) : (∀ j, j ≠ t → update y t c j = x j) ↔ ∀ j, j ≠ t → y j = x j :=
    forall_congr' fun j => forall_congr' fun h => by rw [update_of_ne h]
  simp only [hadamardOn_mulVec, Pi.smul_apply, Pi.add_apply, ket_apply, eq_update_iff, update_self, same, invSqrtTwo,
    smul_eq_mul]
  congr 1
  cases b <;> cases y t <;> simp

theorem act_hadamard {t : ℕ} (ht : t < q) (blank : z t = 0) (b : F2) :
    act q [(3, [t])] *ᵥ basis q (z + Pi.single t b) =
      invSqrtTwo • ∑ c : F2, (bitSign (b * c) : ℂ) • basis q (z + Pi.single t c) := by
  have : act q [(3, [t])] = hadamardOn ⟨t, ht⟩ := act_single 3 (wire₁ ⟨t, ht⟩) rfl
  rw [this, F2.sum_univ]
  simp only [basis_add_single z ⟨t, ht⟩, hadamardOn_ket, blank]
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp

theorem act_hadamards (room : o + m ≤ q) (blank : ∀ j, o ≤ j → j < o + m → z j = 0) (x : Str m) :
    act q (hadamards o m) *ᵥ basis q (z + place o x) =
      invSqrtTwo ^ m • ∑ v : Str m, (bitSign (x ⬝ᵥ v) : ℂ) • basis q (z + place o v) := by
  induction m generalizing z with
  | zero => simp [hadamards, codeOp]
  | succ m ih =>
    obtain ⟨x, b, rfl⟩ : ∃ (x' : Str m) (b : F2), x = Fin.snoc x' b := ⟨_, _, (Fin.snoc_init_self x).symm⟩
    have first := ih (z := z + Pi.single (o + m) b) (by omega)
      (fun j lo hi => by rw [Pi.add_apply, blank j lo (by omega), Pi.single_eq_of_ne (by omega), add_zero]) x
    have last (v : Str m) := act_hadamard (q := q) (z := z + place o v) (t := o + m) (by omega)
      (by rw [Pi.add_apply, blank _ (by omega) (by omega), place_outside _ (by omega), add_zero]) b
    have split (φ : Str (m + 1) → Ket (Fin q → Bool)) : ∑ v, φ v = ∑ v : Str m, ∑ c : F2, φ (Fin.snoc v c) := by
      rw [← (Fin.snocEquiv fun _ => F2).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have dot (v : Str m) (c : F2) : (Fin.snoc x b : Str (m + 1)) ⬝ᵥ Fin.snoc v c = x ⬝ᵥ v + b * c := by
      simp [dotProduct, Fin.sum_univ_castSucc]
    simp only [add_right_comm z (Pi.single _ _)] at first
    rw [show hadamards o (m + 1) = hadamards o m ++ [(3, [o + m])] by simp [hadamards, List.range_succ], act_append,
      place_snoc, ← add_assoc, first, split]
    simp only [mulVec_smul, mulVec_sum, last, Finset.smul_sum, smul_smul, place_snoc, dot, bitSign_add, ← add_assoc z]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun c _ => ?_
    rw [pow_succ, Complex.ofReal_mul, mul_mul_mul_comm]

theorem sum_bitSign (v : Str m) : ∑ J : Str m, (bitSign (v ⬝ᵥ J) : ℂ) = if v = 0 then 2 ^ m else 0 := by
  rw [← Complex.ofReal_sum, Cube.sum_bitSign_dotProduct]
  split_ifs <;> simp

end LossyFunctions.OneShot
