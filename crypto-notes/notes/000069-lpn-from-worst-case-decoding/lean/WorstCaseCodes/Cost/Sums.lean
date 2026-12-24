import Shared.Complexity.PolyTime.Calculus.Strings
import Shared.Cryptography.Noise.Sampling
import WorstCaseCodes.Decoder

/-!
# The parameters and the sums take polynomial time

The numbers of Section 3.1 are computed in unary, so in particular they are polynomial in `n`, `m`, `T` and `b`. This is
where the top level `h` has to be a constant. All noise rates are dyadic, so the sums of Section 3.3 are drawn exactly from
fair coins, where the paper allows a small statistical distance.
-/

noncomputable section
namespace WorstCaseCodes
open Complexity Cryptography Matrix

variable {h : ℕ} {α : Type} {e : α → Tree}

instance : Coded (Params h) :=
  .comap (fun P : Params h => (⟨P.n, P.k, P.m, P.T, P.rate, P.b, P.G, P.pad⟩ :
      Σ n k, ℕ × ℕ × ℕ × ℕ × Matrix (Fin k) (Fin n) F2 × Matrix (Fin k) (Fin k) F2))
    fun ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ same => by cases same; rfl

/-! ## Sums of independent samples -/

section
variable {X : α → Type} [∀ a, Coded (X a)] [∀ a, AddCommMonoid (X a)] {μ ν : ∀ a, Law (X a)} {t : α → ℕ}

@[ptime] theorem psample_add (hX : PAdd e X) (hμ : PSample e μ) (hν : PSample e ν) : PSample e fun a => μ a + ν a := by
  simp only [add_def]
  polytime

@[ptime] theorem psample_nsmul (hX : PAdd e X) (ht : PTime e t) (hμ : PSample e μ) : PSample e fun a => t a • μ a := by
  simp only [nsmul_eq_iid]
  polytime

@[ptime] theorem psample_zero : PSample e fun _ => (0 : Law F2) := .pure (.const 0)

end

/-! ## The parameters -/

@[ptime] theorem ptime_grid {n m T : α → ℕ} (hn : PTime e n) (hm : PTime e m) (hT : PTime e T) :
    PTime e fun a => grid (n a) (m a) (T a) := by
  have rounded (x : ℕ) : 2 ^ Nat.clog 2 x ≤ 2 * x + 1 := by
    rcases le_or_gt x 1 with small | large
    · simp [Nat.clog_of_right_le_one small]
    · have half := Nat.pow_pred_clog_lt_self one_lt_two large
      rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two large), Nat.pow_succ]
      omega
  exact .powNat (.const 2) (by polytime) (.of_le (n := fun a => 2 * (8 * m a * T a * n a ^ 2) + 1) (by polytime)
    fun _ => rounded _)

/-- A power whose exponent is a level. -/
theorem ptime_pow_level {N : α → ℕ} {l : α → Fin (h + 1)} (hN : PTime e N) (hl : PTime e l) :
    PTime e fun a => N a ^ (l a).val :=
  PTime.constCases (f := fun (l : Fin (h + 1)) a => N a ^ l.val) (fun l => hN.powConst l) hl

namespace Params
variable {P : α → Params h} (hP : PTime e P) {l : α → Fin (h + 1)} {trust : ∀ a, (P a).Trust} {ζ : ∀ a, (P a).Extra}
  {x v : ∀ a, Str (P a).n}
include hP

@[ptime] theorem ptime_N : PTime e fun a => (P a).N := by polytime

@[ptime] theorem ptime_A : PTime e fun a => (P a).A := by polytime

@[ptime] theorem ptime_J : PTime e fun a => (P a).J := by polytime

@[ptime] theorem ptime_layers (hl : PTime e l) : PTime e fun a => (P a).layers (l a) := by
  have power := ptime_pow_level (ptime_N hP) hl
  polytime

@[ptime] theorem ptime_rounds : PTime e fun a => (P a).rounds := by polytime

@[ptime] theorem ptime_samples : PTime e fun a => (P a).samples := by polytime

/-! ## Noise and sums -/

@[ptime] theorem psample_rateOf {ζ : α → ℕ} (hζ : PTime e ζ) : PSample e fun a => bernoulliBit ((P a).rateOf (ζ a)) := by
  simp only [rateOf, grid, Nat.cast_pow, Nat.cast_ofNat]
  exact psample_dyadic hζ.btime (by polytime)

@[ptime] theorem psample_η : PSample e fun a => bernoulliBit (P a).η := psample_rateOf hP (by polytime)

@[ptime] theorem psample_noise : PSample e fun a => (P a).noise := by polytime

@[ptime] theorem psample_coordinate {omitted : α → ℕ} (hl : PTime e l) (homitted : PTime e omitted) :
    PSample e fun a => (P a).coordinate (l a) (omitted a) := by polytime

@[ptime] theorem ptime_sumOf (hx : PTime e x) (hv : PTime e v) : PTime e fun a => (P a).sumOf (x a) (v a) := by polytime

@[ptime] theorem psample_filler (hζ : PTime e ζ) : PSample e fun a => (P a).filler (ζ a) := by polytime

@[ptime] theorem psample_equation (hx : PTime e x) (htrust : PTime e trust) (hζ : PTime e ζ) :
    PSample e fun a => (P a).equation (x a) (trust a) (ζ a) := by polytime

end Params
end WorstCaseCodes
