import OneWayToHiding.Walk.Reflections
import OneWayToHiding.Walk.TimeAverage

/-! # The walk, averaged over its stopping time

The state after `t` steps is (XR)ᵗ b. The sum a = ∑ λᵗ (XR)ᵗ b solves the least-squares problem of the reflection R. -/

noncomputable section
namespace OneWayToHiding.Walk
open Matrix Shared.Quantum
variable {ι : Type} [Fintype ι] [DecidableEq ι] (s : BlockSetting ι) (n : ℕ) [NeZero n] (M : Module.End ℝ (History ι n))

/-- The vector (XR)ᵗ b, for the mirror `M`. -/
def orbit (t : ℕ) : History ι n := (problem s n).orbit (reflect s n M) t

/-- The vector a. -/
def steady : History ι n := (problem s n).steady (reflect s n M)

/-- The solution f of the least-squares problem. -/
def solution : History ι n := (problem s n).solution (reflect s n M)

/-- Its minimum ρ. -/
def minimum : ℝ := (problem s n).minimum (reflect s n M)

theorem orbit_zero : orbit s n M 0 = initial s n := rfl

theorem orbit_succ (t : ℕ) : orbit s n M (t + 1) = advance s n (reflect s n M (orbit s n M t)) := Problem.orbit_succ ..

theorem solution_eq : solution s n M = (1 / 2 : ℝ) • (steady s n M + reflect s n M (steady s n M)) := rfl

variable {M}

/-- The orbit is the walk of Definition 10.1. -/
theorem walk_eq_orbit {mirror : Op (Bool × Bool)} (hM : ∀ (Ψ : History ι n) c, onQubits mirror (Ψ c) = M Ψ c)
    (commute : ∀ Ψ, crucialPart s n (M Ψ) = M (crucialPart s n Ψ)) (t : ℕ) :
    ∀ c : Clock, c.block < n → s.walk n mirror t c = orbit s n M t c := by
  induction t with
  | zero => exact fun c _ => funext fun x => by rcases c with (_ | i) | i <;> rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  | succ t ih =>
    have partOne (c : Clock) (hc : c.block < n) :
        s.crossQueries n mirror (s.walk n mirror t) c = reflect s n M (orbit s n M t) c := by
      funext ⟨z, f⟩
      rw [reflect_eq s n _ (isOracle s), map_sub, ← commute]
      rcases c with (_ | i) | i
      · simp [BlockSetting.crossQueries, ih _ hc, onQubits_reflection, crucialAt]
      · have hi : i + 1 < n := hc
        cases z <;> simp [BlockSetting.crossQueries, BlockSetting.atQuery, ih _ hc, ih (.endOf i) (Nat.lt_of_succ_lt hi),
          hM, crucialAt, hi, sub_mulVec, mulVec_neg, (isOracle s).commute, sub_mul] <;> abel
      · by_cases hi : i + 1 < n
        · cases z <;> simp [BlockSetting.crossQueries, BlockSetting.atQuery, ih _ hc, ih (.startOf (i + 1)) hi, hM, crucialAt,
            hi, sub_mulVec, mulVec_neg, (isOracle s).commute_inverse, sub_mul] <;> abel
        · cases z <;> simp [BlockSetting.crossQueries, ih _ hc, crucialAt, hi, verdict]
    rintro (i | i) hc <;> funext ⟨z, f⟩ <;> cases z <;>
      simp [BlockSetting.walk, BlockSetting.crossBlocks, orbit_succ, partOne (.startOf i) hc, partOne (.endOf i) hc]

namespace IsMirror
variable {s n} (hM : IsMirror s n M)
include hM

theorem norm_orbit (t : ℕ) : ‖orbit s n M t‖ = 1 := (problem s n).norm_orbit hM.isReflection_reflect t

theorem hasSum_steady : HasSum (fun t => (n / (n + 1) : ℝ) ^ t • orbit s n M t) (steady s n M) :=
  (problem s n).hasSum_steady hM.isReflection_reflect

theorem steady_eq : steady s n M = initial s n + (n / (n + 1) : ℝ) • advance s n (reflect s n M (steady s n M)) :=
  (problem s n).steady_eq hM.isReflection_reflect

theorem solution_fixed : reflect s n M (solution s n M) = solution s n M := (problem s n).solution_fixed hM.isReflection_reflect

theorem minimum_le {f : History ι n} (fixed : reflect s n M f = f) : minimum s n M ≤ (problem s n).cost f :=
  (problem s n).minimum_le hM.isReflection_reflect fixed

end IsMirror
end OneWayToHiding.Walk
