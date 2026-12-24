import BlockCiphers.SchemeSecurity.Background.Translation.SumsOfArithmeticCircuits
import ThreeXors.Background.Circuits.UniversalTopology
import Foundations.PolyTime.Bridge.Formulas

/-! The universal formula of fan-in two (`universal`) is a polynomial in the description of a formula and its
variables, and it has a small arithmetic circuit. So circuits that compute sums of small arithmetic circuits also
compute the parity of the number of satisfying assignments of a formula (`exists_circuit_parity`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Notions Pke.Unif

variable {v : ℕ}

/-- Evaluates at `x` the formula of the given depth coded by an initial segment of `w`. -/
def universal (x : Fin v → F2) : ℕ → (ℕ → F2) → F2
  | 0, w => w 0 + ∑ j : Fin v, w (j + 1) * x j
  | d + 1, w =>
    let a := universal x d fun i => w (i + 4)
    let b := universal x d fun i => w (codeLength v 2 d + i + 4)
    w 0 + w 1 * (a + b) + (w 1 + w 2) * (a * b)

theorem universal_code {d : ℕ} (φ : Threshold (Fin v) 2 d) (x : Fin v → F2) (rest : List F2) :
    universal x d ((φ.code ++ rest).getD · 0) = φ.val x := by
  induction φ generalizing rest with
  | leaf i c =>
    rw [universal, Threshold.val, add_comm]
    cases i <;> simp [Threshold.code, List.getElem?_append_left]
  | @gate d θ g ih =>
    have gate : ∀ (θ : Fin 4) (y : Fin 2 → F2), (if θ = 0 then 1 else 0) + (if θ = 1 then 1 else 0) * (y 0 + y 1) +
        ((if θ = 1 then 1 else 0) + if θ = 2 then 1 else 0) * (y 0 * y 1) =
          if θ.val ≤ (Finset.univ.filter fun j => y j = 1).card then (1 : F2) else 0 := by decide
    have left := ih 0 ((g 1).code ++ rest)
    have right := ih 1 rest
    rw [Threshold.val, ← gate θ fun j => (g j).val x, ← left, ← right]
    simp [universal, Threshold.code, ← length_code (g 0), List.getElem?_append_right]

theorem hasArith_universal {α : Type} [Bits α] {x : α → Fin v → F2} (hx : IsProj x) (d : ℕ) {w : α → ℕ → F2}
    (hw : ∀ i, IsProj (w · i)) :
    HasArith (fun p => universal (x p) d (w p)) (8 ^ d * (2 * v + 2)) (8 ^ d * (2 * v + 2)) := by
  induction d generalizing w with
  | zero =>
    have := ((hw 0).hasArith.mono le_rfl one_le_two).add (HasArith.sum Finset.univ fun (j : Fin v) _ =>
      (hw (j + 1)).hasArith.mul ((IsProj.apply j).comp hx).hasArith)
    exact this.mono (by simp; omega) (by omega)
  | succ d ih =>
    have a := ih fun i => hw (i + 4)
    have b := ih fun i => hw (codeLength v 2 d + i + 4)
    have : 1 * 2 ≤ 8 ^ d * (2 * v + 2) := Nat.mul_le_mul (Nat.pow_pos (by omega)) (by omega)
    rw [pow_succ', mul_assoc]
    generalize 8 ^ d * (2 * v + 2) = s at *
    have := (((hw 0).hasArith.mono le_rfl (by omega)).add (((hw 1).hasArith.mul (a.add b)).mono le_rfl (by omega))).add
      (((hw 1).hasArith.add (hw 2).hasArith).mul (a.mul b))
    exact this.mono (by simp only [len_F2]; omega) (by omega)

/-- Given circuits for sums of small arithmetic circuits, the parity of the number of satisfying assignments
is computed from the code of the formula. -/
theorem exists_circuit_parity_of_sums {d S : ℕ} (sums : ∀ k < 8 ^ d * (2 * v + 2), ∀ f : V k × V v → F2,
      HasArith f (8 ^ d * (2 * v + 2)) (8 ^ d * (2 * v + 2)) → HasCirc (fun y => ∑ x, f (y, x)) S) :
    ∃ (L : ℕ) (A : Notions.Bits (Fin L) → Notions.Bits Unit), HasCircuit A S ∧
      ∀ φ : Threshold (Fin v) 2 d, A (φ.code.getD · 0) () = ∑ x, φ.val x := by
  have length : codeLength v 2 d < 8 ^ d * (2 * v + 2) :=
    (codeLength_lt ..).trans_le ((mul_comm ..).trans_le (by gcongr <;> omega))
  have arith := hasArith_universal (x := fun p : V (codeLength v 2 d) × V v => p.2) (by fun_prop) d
    (w := fun p => Bits.nth p.1) fun i => by fun_prop
  refine ⟨_, _, hasCircuit_unit_iff.2 (sums _ length _ arith), fun φ => Finset.sum_congr rfl fun x _ => ?_⟩
  rw [← universal_code φ x [], List.append_nil]
  refine congrArg _ (funext fun i => ?_)
  unfold Bits.nth
  split_ifs with h
  exacts [rfl, (List.getD_eq_default _ _ ((length_code φ).le.trans (not_lt.1 h))).symm]

theorem exists_circuit_parity {d B S : ℕ} (easy : SumsEasy v B (· ≤ B) S) (hB : 8 ^ d * (4 * v + 4) ≤ B) :
    ∃ (L : ℕ) (A : Notions.Bits (Fin L) → Notions.Bits Unit), HasCircuit A S ∧
      ∀ φ : Threshold (Fin v) 2 d, A (φ.code.getD · 0) () = ∑ x, φ.val x := by
  have half : 8 ^ d * (4 * v + 4) = 2 * (8 ^ d * (2 * v + 2)) := by ring
  exact exists_circuit_parity_of_sums fun k hk f arith =>
    Kdm.hasCirc_sum_of_sumsEasy easy (arith.mono le_rfl (by omega)) fun T hT => by omega

end Pke.IndependentFactors
