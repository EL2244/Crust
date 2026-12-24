import WalkingOut.Oracle.Construction.Efficient
import WalkingOut.Oracle.WalkExists.AllCircuits
import Shared.LinearAlgebra.Growth

/-!
# The walk exists (Theorem 10.3(a))

Under the hypotheses of the theorem, the strings have polynomial length and the security `S` grows faster than every
polynomial. So the bounds at each length, with the Borel–Cantelli lemma, give a computational walk almost surely.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Filter

theorem WalkMaps.Hides.mono {a s c R T S S' : ℕ} {W : WalkMaps a s c} {O : GateSet} {ε ε' : ℝ}
    (hides : W.Hides O R T S ε) (smaller : S' ≤ S) (weaker : ε ≤ ε') : W.Hides O R T S' ε' where
  remask j t first last alive := (hides.remask j t first last alive).mono smaller weaker
  remaskMoved j t first last above alive := (hides.remaskMoved j t first last above alive).mono smaller weaker
  step j t first last above alive := (hides.step j t first last above alive).mono smaller weaker
  top j first last := (hides.top j first last).mono smaller weaker

/-- If `f = ω(log ℓ)`, then `2^f` exceeds every polynomial. -/
theorem SuperLog.eventually_le_two_pow {f p : ℕ → ℕ} (fast : SuperLog f) (poly : PolyBounded p) :
    ∀ᶠ ℓ in atTop, p ℓ ≤ 2 ^ f ℓ := by
  obtain ⟨c, below⟩ := Shared.polyBounded_iff_eventually.1 poly
  filter_upwards [below, (fast.const_mul_left c).bound (Real.log_pos one_lt_two), eventually_gt_atTop 0]
    with ℓ below logarithms pos
  have power : (ℓ : ℝ) ^ c ≤ 2 ^ f ℓ := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, mul_comm (f ℓ : ℝ)]
    exact (le_abs_self _).trans (logarithms.trans_eq (by simp))
  exact below.trans (mod_cast power)

namespace Oracle

/-- The hypotheses on the number `R` of steps, the length `α` of a move and the length `κ` of the coins. -/
structure Admissible (R α κ : ℕ → ℕ) : Prop where
  pos : ∀ ℓ, 0 < R ℓ ∧ 0 < α ℓ ∧ 0 < κ ℓ
  steps : PolyBounded R
  coins : PolyBounded κ
  moves : PolyBounded fun ℓ => 2 ^ α ℓ
  longCoins : SuperLog κ
  deep : SuperLog fun ℓ => α ℓ * (R ℓ - 1)

/-- The shapes of the forests. A string has more bits than all the coins on a path together. -/
def forests (R α κ : ℕ → ℕ) : Forests where
  shape ℓ := ⟨R ℓ * ℓ, R ℓ, α ℓ, κ ℓ, (κ ℓ + 3) * (R ℓ * ℓ + 2) + R ℓ + α ℓ + 2 + ℓ, Nat.le_add_right _ _⟩
  long _ := Nat.le_add_left _ _

/-- `S = ⌊min(2^κ, 2^(α (R - 1)))^(1/8)⌋`. -/
def security (R α κ : ℕ → ℕ) (ℓ : ℕ) : ℕ := Nat.nthRoot 8 (min (2 ^ κ ℓ) (2 ^ (α ℓ * (R ℓ - 1))))

variable {R α κ p : ℕ → ℕ}

theorem le_security_iff {S ℓ : ℕ} : S ≤ security R α κ ℓ ↔ S ^ 8 ≤ min (2 ^ κ ℓ) (2 ^ (α ℓ * (R ℓ - 1))) :=
  Nat.le_nthRoot_iff (by norm_num)

namespace Admissible
variable (h : Admissible R α κ) (H : BitList → F2)
include h

/-- `S` exceeds every polynomial. -/
theorem eventually_le_security (poly : PolyBounded p) : ∀ᶠ ℓ in atTop, p ℓ ≤ security R α κ ℓ := by
  simpa only [le_security_iff, le_min_iff] using
    (h.longCoins.eventually_le_two_pow (poly.pow 8)).and (h.deep.eventually_le_two_pow (poly.pow 8))

/-- The strings have polynomial length. -/
theorem short : PolyBounded fun ℓ => ((forests R α κ).shape ℓ).s := by
  have steps := h.steps
  have coins := h.coins
  have moves : PolyBounded α := h.moves.mono fun _ => Nat.lt_two_pow_self.le
  simp only [forests, Shape.s]
  fun_prop

/-- Almost surely, the forest of every large length has no collision and defeats all circuits of size `S`. -/
theorem ae_defeatsAll : ∀ᵐ x ∂(forests R α κ).measure, ∀ᶠ ℓ in atTop,
    Shape.DefeatsAll (security R α κ ℓ) ((forests R α κ).onStrings x H) (x ℓ) := by
  have above_length := h.eventually_le_security .id
  have unbounded : Tendsto (security R α κ) atTop atTop := tendsto_atTop_mono' _ above_length tendsto_id
  refine ae_eventually_of_le_inv_sq ?_
  filter_upwards [unbounded.eventually ((forests R α κ).all_circuits_fail H), above_length,
    h.eventually_le_security (.mul (.const 3) h.short), eventually_gt_atTop 0] with ℓ rare above_length short pos
  obtain ⟨coins, deep⟩ := le_min_iff.1 (le_security_iff.1 (le_refl (security R α κ ℓ)))
  exact (rare ℓ ⟨coins, deep, short⟩).trans (by gcongr)

/-- Then the walk on the forests is a computational walk. -/
theorem isComputationalWalk {x : (forests R α κ).Config}
    (defeats : ∀ᶠ ℓ in atTop, Shape.DefeatsAll (security R α κ ℓ) ((forests R α κ).onStrings x H) (x ℓ)) :
    IsComputationalWalk ((forests R α κ).oracle x H).gates R (fun ℓ => 2 ^ α ℓ) fun ℓ => Shape.walk (x ℓ) where
  pos ℓ := ⟨(h.pos ℓ).1, Nat.two_pow_pos _⟩
  poly := ⟨h.steps, h.moves⟩
  sized := ⟨_, .mul (.const 5) (h.short.pow 2), (forests R α κ).efficient x H⟩
  ends c := by
    filter_upwards [defeats, eventually_gt_atTop 0] with ℓ ⟨distinct, _⟩ pos
    obtain ⟨steps, moves, -⟩ := h.pos ℓ
    obtain ⟨bottom, top⟩ := Shape.walk_ends distinct moves steps (Nat.mul_pos steps pos)
    exact ⟨bottom.trans (by positivity), top.trans (by positivity)⟩
  hides c := by
    filter_upwards [defeats, h.eventually_le_security (.pow .id c), eventually_gt_atTop 0] with ℓ defeats le pos
    exact defeats.hides.mono le (one_div_le_one_div_of_le (by positivity) (mod_cast by omega))

/-- **Theorem 10.3(a) holds almost surely,** whatever the helper function `H` is. The walk on the forests is a
computational walk, and at each size `S` up to the security its advantages are below `1 / S`. -/
theorem ae_walk : ∀ᵐ x ∂(forests R α κ).measure,
    IsComputationalWalk ((forests R α κ).oracle x H).gates R (fun ℓ => 2 ^ α ℓ) (fun ℓ => Shape.walk (x ℓ)) ∧
    ∀ᶠ ℓ in atTop, ∀ S : ℕ, 1 ≤ S → S ^ 8 ≤ min (2 ^ κ ℓ) (2 ^ (α ℓ * (R ℓ - 1))) →
      ∃ ε < 1 / (S : ℝ), (Shape.walk (x ℓ)).Hides ((forests R α κ).oracle x H).gates (R ℓ) (R ℓ * ℓ) S ε := by
  filter_upwards [h.ae_defeatsAll H] with x defeats
  refine ⟨h.isComputationalWalk H defeats, defeats.mono fun ℓ defeats S pos small => ?_⟩
  have le := le_security_iff.2 small
  have lt : (S : ℝ) < 2 * security R α κ ℓ := mod_cast by omega
  exact ⟨_, one_div_lt_one_div_of_lt (by positivity) lt, defeats.hides.mono le le_rfl⟩

end Admissible
end Oracle
end WalkingOut
