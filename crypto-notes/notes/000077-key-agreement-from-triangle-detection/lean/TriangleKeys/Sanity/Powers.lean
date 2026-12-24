import TriangleKeys.Protocol.Withstanding
import TriangleKeys.Triangles.Values

/-!
# Sides that are powers of two

The paper takes a power of two for the side of the matrices, and `triangleProtocol` rounds any other side up. Security in terms of
all sides gives security in terms of the powers of two.
-/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 2048

variable {m : Model} {sizes : Sizes} {β β' : ℝ}

private theorem Sizes.Satisfy.powers_of_two {ξ : ℝ} (gain : ℕ → ℝ) (pos : 0 < ξ)
    (h : sizes.Satisfy fun s => gain (2 ^ Nat.clog 2 s) < (s : ℝ) ^ (-ξ)) :
    sizes.Satisfy fun k => gain (2 ^ k) < (2 ^ k : ℝ) ^ (-(ξ / 2)) := by
  let Secure (k : ℕ) := gain (2 ^ k) < (2 ^ k : ℝ) ^ (-(ξ / 2))
  have often : sizes.Satisfy fun s => Secure (Nat.clog 2 s) := by
    refine h.mp ?_
    filter_upwards [eventually_ge_atTop 2] with s large bound
    have rounded : (2 : ℝ) ^ Nat.clog 2 s ≤ (s : ℝ) ^ (2 : ℝ) := by
      have := Nat.pow_clog_lt_mul one_lt_two (show 0 < s by omega)
      exact_mod_cast (by nlinarith : 2 ^ Nat.clog 2 s ≤ s ^ 2)
    refine bound.trans_le (le_of_eq_of_le ?_ (Real.rpow_le_rpow_of_nonpos (by positivity) rounded (by linarith)))
    rw [← Real.rpow_mul s.cast_nonneg]
    congr 1
    ring
  cases sizes with
  | infinitelyMany => exact large_side.tendsto_bits.frequently often
  | allLarge =>
    have powers := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually often
    exact powers.mono fun k secure => (Nat.clog_pow 2 k one_lt_two ▸ secure : Secure k)

theorem Withstands.powers_of_two (h : Withstands m sizes triangleProtocol β') (two : 2 ≤ β) (lt : β < β') :
    ∃ ξ > (0 : ℝ), ∀ eve : ∀ s, Transcript (Matrices (Nat.clog 2 s)) (Nat.clog 2 s) → Law F2, HasCost m (· ^ β) eve →
      sizes.Satisfy fun k => |(triangleProtocol (2 ^ k)).advantage (eve (2 ^ k))| < (2 ^ k : ℝ) ^ (-ξ) := by
  have same (ℓ : ℕ → ℕ) (eq : ℓ = Nat.clog 2) : Withstands m sizes
      (fun s => merkle fun (M : Matrices (ℓ s)) (i : Str (ℓ s)) => (M.1 * M.2.1 * M.2.2) i i) β' := by
    subst eq
    exact h
  obtain ⟨ξ, pos, secure⟩ : Withstands m sizes (fun s => triangleProtocol (2 ^ Nat.clog 2 s)) β' :=
    same _ (funext fun s => Nat.clog_pow 2 _ one_lt_two)
  refine ⟨ξ / 2, half_pos pos, fun eve cost => ?_⟩
  have transcripts : Sized (fun s => Transcript (Matrices (Nat.clog 2 s)) (Nat.clog 2 s)) β := .mono inferInstance (by exponents)
  have resized := cost.hasExponent.resize transcripts ((Sized.const F2).mono transcripts.nonneg) Width.clog_size.count
    large_side.tendsto
  exact Sizes.Satisfy.powers_of_two (fun s => |(triangleProtocol s).advantage (eve s)|) pos
    (secure _ (resized.hasCost (by linarith)))

theorem OneWay.powers_of_two (h : OneWay m sizes triangleSum β') (two : 2 ≤ β) (lt : β < β') :
    ∃ ξ > (0 : ℝ), ∀ inverter : ∀ s, Instance (Matrices (Nat.clog 2 s)) (Nat.clog 2 s) × 𝕂 (Nat.clog 2 s) → Law (Str (Nat.clog 2 s)),
      HasCost m (· ^ β) inverter →
        sizes.Satisfy fun k => inversion (triangleSum (2 ^ k)) (inverter (2 ^ k)) < (2 ^ k : ℝ) ^ (-ξ) := by
  have same (ℓ : ℕ → ℕ) (eq : ℓ = Nat.clog 2) :
      OneWay m sizes (fun s (M : Matrices (ℓ s)) (i : Str (ℓ s)) => (M.1 * M.2.1 * M.2.2) i i) β' := by
    subst eq
    exact h
  obtain ⟨ξ, pos, secure⟩ : OneWay m sizes (fun s => triangleSum (2 ^ Nat.clog 2 s)) β' :=
    same _ (funext fun s => Nat.clog_pow 2 _ one_lt_two)
  refine ⟨ξ / 2, half_pos pos, fun inverter cost => ?_⟩
  have challenges : Sized (fun s => Instance (Matrices (Nat.clog 2 s)) (Nat.clog 2 s) × 𝕂 (Nat.clog 2 s)) β :=
    .mono inferInstance (by exponents)
  have resized := cost.hasExponent.resize challenges (.mono inferInstance (by exponents)) Width.clog_size.count large_side.tendsto
  exact Sizes.Satisfy.powers_of_two (fun s => inversion (triangleSum s) (inverter s)) pos
    (secure _ (resized.hasCost (by linarith)))

end TriangleKeys
