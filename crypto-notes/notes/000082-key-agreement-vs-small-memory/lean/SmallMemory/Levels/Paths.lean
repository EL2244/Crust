import SmallMemory.Levels.Definitions
import SmallMemory.Polynomials.Rate

/-!
# The paths of an interval: their norm and their degree (Sections 6.3 and 6.4)
-/

noncomputable section
namespace SmallMemory
open Matrix Finset Shared.Quantum

namespace During
variable {W Junk Row : Type} {T a b : ℕ} {A B : (Fin T → Junk) → Op W} {U : Finset Row → (Fin T → Junk) → Op W}

protected theorem sub (hA : During a b A) (hB : During a b B) : During a b (A - B) := fun e e' h => by
  rw [Pi.sub_apply, Pi.sub_apply, hA h, hB h]

protected theorem touching (hU : ∀ B, During a b (U B)) (A : Finset Row) : During a b (touching U A) := fun e e' h => by
  simp only [touching, Finset.sum_apply, Pi.smul_apply, hU _ h]

protected theorem truncate [Fintype Row] (hU : ∀ B, During a b (U B)) (s : ℕ) : During a b (truncate s U) := fun e e' h => by
  simp only [truncate, Finset.sum_apply, During.touching hU _ h]

end During

theorem hasDegree_weight {ι Ω W : Type} [Fintype Ω] [Nonempty Ω] [Fintype W] {d : ℕ} {A : (ι → Bool) → Ω → Op W}
    (h : HasDegree d A) (ψ : Ket W) : HasDegree (2 * d) fun β => weight (A β) ψ :=
  DegreeIn.ex _ fun e _ => DegreeIn.sum fun w _ => (((h.apply e).map (· *ᵥ ψ) fun _ _ => add_mulVec _ _ _).apply w).norm_sq

variable {X Y Work Row : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
  [Fintype Work] [DecidableEq Work] [DecidableEq Row]

namespace Program
variable (P : Program X Y Work) (L : Layout X Y Row) (J : X → Option Y) (a q : ℕ)

/-- The polynomial method: if each value of the oracle depends on one bit, then `q` queries have degree `q`. -/
theorem hasDegree_run {ι : Type} {O : (ι → Bool) → X → Option Y}
    (h : ∀ x, ∃ S : Finset ι, #S ≤ 1 ∧ ReadsOnly (fun β : ι → Bool => β) S (O · x)) : HasDegree q fun β => P.run (O β) a q := by
  have one : HasDegree 1 fun β => query (Work := Work) (O β) := DegreeIn.matrix fun r w => by
    obtain ⟨S, small, reads⟩ := h w.1.1
    exact .reads S small fun β β' same => by simp only [query, of_apply, show O β _ = O β' _ from reads β β' same]
  induction q with
  | zero => exact DegreeIn.const 1
  | succ q ih =>
    have step : HasDegree 1 fun β => P.step (O β) (a + q) := DegreeIn.pi fun e => one.map (· * _) fun _ _ => add_mul _ _ _
    exact (step.mul ih).mono (by omega)

/-- A path depends only on the contents of the rows that it touches. -/
theorem touching_paths_congr {f f' : Row → Y} {A : Finset Row} (same : ∀ ρ ∈ A, f ρ = f' ρ) :
    touching (P.paths L J f a q) A = touching (P.paths L J f' a q) A :=
  touching_congr fun B hB => by
    have : L.oracle J f B = L.oracle J f' B := funext fun x => by
      simp +contextual only [Layout.oracle, fun ρ (h : ρ ∈ B) => same ρ (hB h)]
    rw [paths, paths, this]

/-- So the paths that touch at most `s` rows have degree `s` in the contents, however many queries they make. -/
theorem hasDegree_truncate [Fintype Row] (f : Row → Bool → Y) (s : ℕ) :
    HasDegree s fun β : Row → Bool => truncate s (P.paths L J (fun ρ => f ρ (β ρ)) a q) :=
  DegreeIn.sum fun A hA => .reads A (mem_filter.1 hA).2 fun _ _ same =>
    P.touching_paths_congr L J a q fun ρ hρ => congrArg (f ρ) (same ρ hρ)

/-- `X` of (7.1): the sum of the paths that touch exactly the rows in `A`, scaled so that its norm is at most `1 / 2`. -/
def amplitude (f : Row → Y) (A : Finset Row) : P.Operator := ((2 : ℝ) ^ (#A + 1))⁻¹ • touching (P.paths L J f a q) A

theorem gain_smul_touching_le {U : Finset Row → P.Operator} {A : Finset Row} {c : ℝ} (h : ∀ B ⊆ A, gain (U B) ≤ c) :
    gain (((2 : ℝ) ^ (#A + 1))⁻¹ • touching U A) ≤ c / 2 := by
  have pos := pow_pos (two_pos (α := ℝ)) (#A + 1)
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_pos.2 pos).le, inv_mul_le_iff₀ pos]
  exact (touching_le gain.toAddGroupSeminorm h).trans_eq (by ring)

theorem gain_amplitude_le (f : Row → Y) (A : Finset Row) : gain (P.amplitude L J a q f A) ≤ 1 / 2 :=
  P.gain_smul_touching_le fun _ _ => P.gain_run_le _ a q

end Program
end SmallMemory
