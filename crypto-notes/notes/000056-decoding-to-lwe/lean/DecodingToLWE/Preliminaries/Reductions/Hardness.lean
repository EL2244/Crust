import DecodingToLWE.Preliminaries.LargeNumbers
import DecodingToLWE.Preliminaries.Programs.Gates
import DecodingToLWE.Preliminaries.Reductions.SeveralProblems

/-! # Hardness against programs

Inside the proof an attacker is a program that may call some subroutines. This file defines hardness against such programs and
shows that it passes along a reduction. Sizes are then measured by powers of one number `K`, and the tactic `poly`
compares them. -/

noncomputable section
namespace DecodingToLWE

/-- Further operations, with their costs, that the attackers may call. The reductions never look inside an attacker, so the
whole proof goes through for any choice of them. For the quantum theorem they are the quantum circuits. -/
class Subroutines where
  ops : Prims

variable [Subroutines] {ι X Y X' Y' : Type} [Layout X] [Layout Y] [Layout X'] [Layout Y'] {L L₀ L' k c : ℕ}

/-- What an attacker may use: the gates and the subroutines. -/
def attackOps (L : ℕ) : Prims := fun X Y _ _ f c => gates L X Y f c ∨ Subroutines.ops X Y f c

/-- The problem is **`L`-hard** for programs: no attack of cost `L` has advantage more than `1 / L`. -/
def ProgramHard (adv : (X → Law Y) → ℝ) (L : ℕ) : Prop := ∀ D, Prog (attackOps L) D L → adv D ≤ (L : ℝ)⁻¹

theorem attackOps_mono (h : L₀ ≤ L) : Within (attackOps L₀) (attackOps L) :=
  .of_prims fun _ _ _ _ _ _ => Or.imp_left (Gates.larger h)

/-- An attacker in the black box of a reduction is again an attacker. -/
theorem Calls.attack {W : (X → Law Y) → X' → Law Y'} {D : X → Law Y} (h : Calls (gates L₀) W k c)
    (attacker : Prog (attackOps L') D L') (tables : L₀ ≤ L) (smaller : L' ≤ L) (size : k * L' + c ≤ L) :
    Prog (attackOps L) (W D) L :=
  have within : Within (gates L₀) (attackOps L) := .of_prims fun _ _ _ _ _ _ gate => .inl (Gates.larger tables gate)
  ((h.lift (i := within)).prog ((attackOps_mono smaller).lift attacker)).le size

namespace ProgramHard
variable {Q : (X → Law Y) → ℝ} {O : (X' → Law Y') → ℝ} {P : ι → Premise}

theorem mono (h : ProgramHard Q L) (pos : 0 < L') (le : L' ≤ L) : ProgramHard Q L' := fun D attacker =>
  (h D (((attackOps_mono le).lift attacker).le le)).trans (inv_le_inv_nat pos le)

/-- **Hardness passes along a reduction.** -/
theorem reduces {loss : ℝ → ℝ} (h : ProgramHard O L) (r : Reduces (gates L₀) O Q k c loss) (tables : L₀ ≤ L) (smaller : L' ≤ L)
    (size : k * L' + c ≤ L) (advantage : loss (L : ℝ)⁻¹ ≤ (L' : ℝ)⁻¹) : ProgramHard Q L' := fun D attacker =>
  (r D _ fun _ hW => h _ (hW.attack attacker tables smaller size)).trans advantage

theorem tight (h : ProgramHard O L) (r : Tight (gates L) O Q c) (pos : 0 < L') (size : L' + c ≤ L) : ProgramHard Q L' :=
  h.reduces r le_rfl (by omega) (by omega) (inv_le_inv_nat pos (by omega))

/-- **Hardness passes along a hybrid argument.** -/
theorem ofFrom {loss : (ι → ℝ) → ℝ} (r : ReducesFrom (gates L₀) P Q c loss) (h : ∀ i, ProgramHard (P i).adv L) (tables : L₀ ≤ L)
    (size : L' + c ≤ L) (advantage : loss (fun _ => (L : ℝ)⁻¹) ≤ (L' : ℝ)⁻¹) : ProgramHard Q L' := fun D attacker =>
  (r D _ fun i _ hW => h i _ (hW.attack attacker tables (by omega) (by omega))).trans advantage

theorem both {P P' : Premise} (h : ProgramHard P.adv L) (h' : ProgramHard P'.adv L) :
    ∀ b, ProgramHard (twoProblems P P' b).adv L
  | true => h
  | false => h'

/-- **Random advice.** A reduction may depend in any way on a random value `ω`, since the best one can be wired in. -/
theorem of_advice {Ω : Type} {P : Decision X} {Q : Decision Y} (h : ProgramHard P.adv L) (ρ : Law Ω) (f : Ω → X → Y)
    (efficient : ∀ ω, Fn (gates L) (f ω) c) (real : ∀ F, (ρ.ex fun ω => P.real.ex fun x => F (f ω x)) = Q.real.ex F)
    (random : ∀ F, (ρ.ex fun ω => P.random.ex fun x => F (f ω x)) = Q.random.ex F) (pos : 0 < L') (size : L' + c ≤ L) :
    ProgramHard Q.adv L' := fun D attacker => by
  rw [Decision.adv_eq, ← real, ← random]
  exact ρ.abs_ex_sub_le_const fun ω =>
    h.tight (Reduces.of_maps (Q := ⟨f ω <$> P.real, f ω <$> P.random⟩) (efficient ω) rfl rfl) pos size D attacker

protected theorem symm {μ ν : Law X} (h : ProgramHard (Decision.mk μ ν).adv L) : ProgramHard (Decision.mk ν μ).adv L :=
  fun D attacker => (Decision.adv_symm ν μ D).trans_le (h D attacker)

/-- The triangle inequality. -/
protected theorem trans {μ ν ρ : Law X} (h : ProgramHard (Decision.mk μ ν).adv L) (h' : ProgramHard (Decision.mk ν ρ).adv L)
    (pos : 0 < L') (le : 2 * L' ≤ L) : ProgramHard (Decision.mk μ ρ).adv L' := fun D attacker => by
  have larger := ((attackOps_mono (L := L) (by omega)).lift attacker).le (d := L) (by omega)
  have twice := mul_inv_le_inv pos le
  push_cast at twice
  linarith [Decision.adv_triangle μ ν ρ D, h D larger, h' D larger]

end ProgramHard

/-- Bounds the cost of a program by a power of `K`, if the hypotheses bound the sizes of its types. -/
macro "sized" : tactic => `(tactic| (
  try simp only [cells_atom, cells_prod, cells_array, cells_matrix, Finset.card_univ, Nat.card_eq_fintype_card]
  poly))

end DecodingToLWE
