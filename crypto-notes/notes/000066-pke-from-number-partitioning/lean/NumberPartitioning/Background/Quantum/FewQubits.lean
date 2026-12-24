import NumberPartitioning.Background.Quantum.Amplification
import Shared.Quantum.Circuits.Control

/-!
# With arbitrary gates, everything on few qubits can be done exactly

A table of phases is applied one basis state at a time. A number in the unit disc is the mean of two phases, and an isometry
is made from its entries. The sizes are polynomial in the dimension.
-/

noncomputable section
namespace NumberPartitioning
open Matrix Shared.Quantum
open Complexity (HasCirc IsProj)
open Fintype (card)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem blockEncoded_phases {φ : (ι → Bool) → ℂ} (h : ∀ x, ‖φ x‖ = 1) :
    BlockEncoded (gatesOn 3) (diagonal φ) (2 ^ card ι * (34 * card ι + 4)) := by
  have one (x₀ : ι → Bool) : BlockEncoded (gatesOn 3) (diagonal fun x => if x = x₀ then φ x₀ else 1) (34 * card ι + 4) := by
    have gate : Implementable (gatesOn 3) (diagonal fun b : Fin 1 → Bool => if b 0 then φ x₀ else 1) 1 0 1 :=
      implementable_gatesOn (isUnitary_diagonal fun b => by split_ifs <;> simp [h]) (by simp)
    have test : HasCirc (fun x (_ : Fin 1) => decide (x = x₀)) (2 * card ι) :=
      (HasCirc.pi_const fun _ => HasCirc.decideEq (s := 0) (t := 0) IsProj.id.hasCirc (IsProj.const x₀).hasCirc).mono
        (by simp)
    exact ((BlockEncoded.of_implementable (gate.diagonal_comp Sufficient.contains test)).mono (by simp; omega)).congr
      (by simp)
  suffices all : ∀ T : Finset (ι → Bool),
      BlockEncoded (gatesOn 3) (diagonal fun x => if x ∈ T then φ x else 1) (T.card * (34 * card ι + 4)) by
    simpa using all Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact BlockEncoded.one.congr (by simp)
  | insert x₀ T new ih =>
    rw [Finset.card_insert_of_notMem new, Nat.succ_mul]
    refine (ih.mul (one x₀)).congr ((diagonal_mul_diagonal _ _).trans (congrArg diagonal (funext fun x => ?_)))
    by_cases eq : x = x₀ <;> simp [eq, new]

theorem exists_mean_of_phases {c : ℂ} (h : ‖c‖ ≤ 1) : ∃ u : Bool → ℂ, (∀ b, ‖u b‖ = 1) ∧ (u false + u true) / 2 = c := by
  obtain ⟨w, unit, polar⟩ := Complex.exists_norm_mul_eq_self c
  obtain ⟨θ, angle⟩ : ∃ θ, Real.cos θ = ‖c‖ := ⟨_, Real.cos_arccos (by linarith [norm_nonneg c]) h⟩
  refine ⟨fun b => w * Complex.exp ((if b then -θ else θ : ℝ) * Complex.I), fun b => by simp [unit], Eq.trans ?_ polar⟩
  simp [← angle, Complex.cos, ← mul_add, mul_div_assoc]

theorem blockEncoded_diagonal {φ : (ι → Bool) → ℂ} (h : ∀ x, ‖φ x‖ ≤ 1) :
    BlockEncoded (gatesOn 3) (diagonal φ) (79 * (2 ^ card ι) ^ 2) := by
  choose u unit mean using fun x => exists_mean_of_phases (h x)
  have phases := blockEncoded_phases fun z : ι ⊕ Fin 1 → Bool => unit (z ∘ .inl) (z (.inr 0))
  refine (phases.average_diagonal.mono ?_).congr (by simp [sum_oneQubit, mean])
  have lt : card ι < 2 ^ card ι := Nat.lt_two_pow_self
  rw [Fintype.card_sum, Fintype.card_fin, pow_succ]
  generalize 2 ^ card ι = D at lt ⊢
  calc D * 2 * (34 * (card ι + 1) + 4) + 3 * 1 ≤ D * 2 * (38 * D) + 3 * D ^ 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
    _ = 79 * D ^ 2 := by ring

theorem blockEncoded_isometry {V : Op (ι → Bool)} (hV : IsPartialIsometry V) :
    BlockEncoded (gatesOn 3) V (2 ^ 14 * (2 ^ card ι) ^ 11) := by
  let M : Op (ι → Bool) := ((2 ^ card ι * faint (card ι) : ℝ) : ℂ) • V
  have entries (y x : ι → Bool) : ‖M y x‖ ≤ 1 := by
    refine (norm_apply_le_opNorm M y x).trans ?_
    rw [opNorm_smul, Complex.norm_real]
    exact mul_le_one₀ (abs_faint_le _) (opNorm_nonneg _) hV.opNorm_le_one
  obtain ⟨B, hB, near⟩ := BlockEncoded.of_entries (M := M) (ε := 0) (blockEncoded_diagonal fun _ => entries _ _)
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))) hV (by rw [sub_self, opNorm_zero])
  refine (hB.mono ?_).congr (sub_eq_zero.1 (opNorm_eq_zero.1 (le_antisymm (near.trans (mul_zero _).le) (opNorm_nonneg _))))
  have lt : card ι < (2 ^ card ι) ^ 4 := Nat.lt_two_pow_self.trans_le (Nat.le_self_pow (by decide) _)
  rw [Fintype.card_sum, pow_add 2, pow_succ 128, show 128 ^ card ι = (2 ^ card ι) ^ 7 from pow_right_comm 2 7 _]
  generalize 2 ^ card ι = D at lt ⊢
  calc D ^ 7 * 128 * (79 * (D * D) ^ 2 + 13 * card ι) ≤ D ^ 7 * 128 * (79 * (D * D) ^ 2 + 49 * D ^ 4) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 ^ 14 * D ^ 11 := by ring

end NumberPartitioning
