import Shared.Cryptography.Noise.UniformMatrices
import RandomShortening.LPN.Reduction

/-!
# One attempt at decoding with hints

The decoder uses the hints to eliminate all but `k` unknowns, samples `M` of the remaining equations, and hands them to the
LPN solver. This file bounds the size of that circuit, and its chance of success in terms of the solver's.
-/

noncomputable section

namespace RandomShortening.LPN

open Complexity Cryptography Matrix
open Cryptography.Noise (generalizedInverse hasCirc_generalizedInverse isProj_entry isProj_matrix law_additive)

variable {b k k₀ L M : ℕ}

/-- The random choices of an attempt. -/
structure Choices (k k₀ L M : ℕ) where
  /-- Vectors whose projections will be the basis of the kernel. -/
  vectors : Matrix (Fin k₀) (Fin k) F2
  /-- The equations to hand over. -/
  sample : Fin M → Fin L
  /-- A shift that makes the secret uniform. -/
  shift : Str k
  /-- Noise that raises the rate to the one that the solver expects. -/
  noise : Str M

/-- The choices are uniform, except that the noise is drawn from `extra`. -/
def choices [NeZero L] (extra : Law (Str M)) : Law (Choices k k₀ L M) :=
  (unif _).bind fun Z => (unif _).bind fun J => (unif _).bind fun z => extra.map fun e => ⟨Z, J, z, e⟩

variable (solve : Matrix (Fin M) (Fin k) F2 × Str M → Str k)

/-- An attempt to solve the noisy system `A x = y`, given that `R x = w` exactly. It writes `x = x₀ + C z`, where `x₀`
agrees with the hints and `R C = 0`, and asks the solver for `z`. -/
def attempt (c : Choices k k₀ L M) (A : Matrix (Fin L) (Fin k₀) F2) (y : Str L) (R : Matrix (Fin b) (Fin k₀) F2)
    (w : Str b) : Str k₀ :=
  let C := projection R * c.vectors
  let x₀ := generalizedInverse R *ᵥ w - C *ᵥ c.shift
  let rows := A.submatrix c.sample id
  x₀ + C *ᵥ solve (rows * C, y ∘ c.sample - rows *ᵥ x₀ + c.noise)

/-- An attempt costs one call of the solver and some linear algebra. -/
theorem hasCirc_attempt {X : Type} [Bits X] {S T : ℕ} (size : HasCirc solve T) (pos : 0 < S) (hb : b ≤ S) (hk : k ≤ S)
    (hk₀ : k₀ ≤ S) (hM : M ≤ S) (c : Choices k k₀ L M) {A : X → Matrix (Fin L) (Fin k₀) F2} {y : X → Str L}
    {R : X → Matrix (Fin b) (Fin k₀) F2} {w : X → Str b} (hA : IsProj A) (hy : IsProj y) (hR : HasCirc R (2 * S ^ 3))
    (hw : IsProj w) : HasCirc (fun a => attempt solve c (A a) (y a) (R a) (w a)) (T + 200 * S ^ 5) := by
  have ring := ringCirc_F2
  have le {m : ℕ} (h : m ≤ S) : Fintype.card (Fin m) ≤ S := by rwa [Fintype.card_fin]
  have invert : HasCirc (fun x : F2 => x⁻¹) 1 := IsProj.op (fun x _ => x⁻¹) IsProj.id IsProj.id
  have inverse := (hasCirc_generalizedInverse ring invert (le hb) (le hk₀)).comp hR
  have project := ring.matrixSub (le hk₀) (le hk₀) ((IsProj.const 1).hasCirc (s := 0))
    (ring.matrixMul (le hk₀) (le hb) (le hk₀) inverse hR)
  have C := ring.matrixMul (le hk₀) (le hk₀) (le hk) project ((IsProj.const c.vectors).hasCirc (s := 0))
  have x₀ := ring.subVec (ring.mulVec inverse (hw.hasCirc (s := 0)))
    (ring.mulVec C ((IsProj.const c.shift).hasCirc (s := 0)))
  have rows : HasCirc (fun a => (A a).submatrix c.sample id) 0 :=
    (isProj_matrix fun i j => isProj_entry hA (c.sample i) j).hasCirc
  have sides : HasCirc (fun a => y a ∘ c.sample) 0 := (IsProj.pi fun i => (IsProj.apply (c.sample i)).comp hy).hasCirc
  have z := size.comp ((ring.matrixMul (le hM) (le hk₀) (le hk) rows C).prodMk
    (ring.addVec (ring.subVec sides (ring.mulVec rows x₀)) ((IsProj.const c.noise).hasCirc (s := 0))))
  refine (ring.addVec x₀ (ring.mulVec C z)).mono ?_
  simp only [Fintype.card_fin]
  have power (i : ℕ) (h : i ≤ 5) : S ^ i ≤ S ^ 5 := Nat.pow_le_pow_right pos h
  linarith [power 1 (by decide), power 2 (by decide), power 3 (by decide), Nat.mul_le_mul hk₀ hb, Nat.mul_le_mul hk₀ hk,
    Nat.mul_le_mul hM hk₀]

/-- The solver's chance on equations with given rows and errors, for a uniform secret and with `extra` noise added. -/
def success (extra : Law (Str M)) (equations : Fin M → Str k × F2) : ℝ :=
  let B := of fun j => (equations j).1
  (unif (Str k)).ex fun z => extra.pr fun e => solve (B, B *ᵥ z + (fun j => (equations j).2) + e) = z

variable {extra : Law (Str M)}

theorem success_nonneg (equations : Fin M → Str k × F2) : 0 ≤ success solve extra equations :=
  Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

theorem success_le_one (equations : Fin M → Str k × F2) : success solve extra equations ≤ 1 :=
  Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- If the extra noise raises the rate from `t` to `μ`, equations of LPN at the rate `t` are what the solver expects. -/
theorem ex_success_lpn {t μ : ℝ}
    (raises : bernoulliBits (Fin M) μ = extra.bind fun e' => (bernoulliBits (Fin M) t).map (· + e')) :
    ((lpnEquation k t).iid (Fin M)).ex (success solve extra) =
      (lpn k M μ).planted.pr fun (sample, secret) => solve sample = secret := by
  rw [lpnEquation_iid, Law.ex_bind]
  simp only [Law.ex_map, NoisyEquations.planted, lpn, Law.pr_bind, Law.pr_map]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun B => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun z => ?_)
  simp only [raises, add_assoc]
  exact Law.ex_comm _ _ _

variable [NeZero L]

/-- An attempt succeeds if its vectors project to a basis, which has probability `1/4`, and the solver succeeds on the
equations reduced by that basis. -/
theorem le_pr_attempt {R : Matrix (Fin b) (Fin k₀) F2} (independent : LinearIndependent F2 R.row) (sizes : b + k = k₀)
    (A : Matrix (Fin L) (Fin k₀) F2) (x : Str k₀) (e : Str L) :
    1 / 4 * (uniformBasis k R).ex (fun C => ((reducedEquation A e C).iid (Fin M)).ex (success solve extra)) ≤
      (choices extra).pr fun c => attempt solve c A (A *ᵥ x + e) R (R *ᵥ x) = x := by
  classical
  obtain ⟨C, basis⟩ := exists_isKernelBasis independent sizes
  obtain ⟨D, project, inverse⟩ := basis.exists_coordinates
  have coordinates : (law fun Z : Matrix (Fin k₀) (Fin k) F2 => D * Z) = unif _ :=
    law_additive (Matrix.mul_add D) fun Q => ⟨C * Q, by simp only [← Matrix.mul_assoc, inverse, Matrix.one_mul]⟩
  refine (mul_le_mul_of_nonneg_right (quarter_lt_pr_isUnit (n := Fin k) (K := F2)).le
    (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ (success_nonneg solve))).trans ?_
  rw [basis.uniformBasis_eq, Law.ex_map, invertible, Law.pr_mul_ex_cond, ← coordinates, ex_law, choices, Law.pr_bind]
  refine Law.ex_mono _ fun Z => ?_
  split_ifs with unit
  swap
  · exact Law.pr_nonneg _ _
  obtain ⟨z₁, hz₁⟩ := ((basis.mul_unit unit).spans (projection R *ᵥ x)).1
    (by rw [mulVec_mulVec, mul_projection, zero_mulVec])
  rw [← Matrix.mul_assoc, project] at hz₁ ⊢
  have hinted : generalizedInverse R *ᵥ R *ᵥ x = x - (projection R * Z) *ᵥ z₁ := by
    rw [hz₁, projection, sub_mulVec, one_mulVec, sub_sub_cancel, mulVec_mulVec]
  simp only [reducedEquation, Law.iid, ← law_pi_eq_pi, ex_law, Law.pr_bind, Law.pr_map, attempt, success, hinted]
  generalize projection R * Z = C
  refine Law.ex_mono _ fun J => ?_
  -- The secret of the instance is `z₁ + z`.
  rw [← ex_unif_comp (law_add_left z₁)]
  refine Law.ex_mono _ fun z => Law.pr_mono _ fun e' found => ?_
  have sides : (A *ᵥ x + e) ∘ J - A.submatrix J id *ᵥ (x - C *ᵥ z₁ - C *ᵥ z) =
      (A.submatrix J id * C) *ᵥ (z₁ + z) + e ∘ J := by
    rw [show (A *ᵥ x + e) ∘ J = A.submatrix J id *ᵥ x + e ∘ J from rfl]
    simp only [← mulVec_mulVec, mulVec_sub, mulVec_add]
    abel
  rw [sides, show solve (A.submatrix J id * C, (A.submatrix J id * C) *ᵥ (z₁ + z) + e ∘ J + e') = z₁ + z from found,
    mulVec_add]
  abel

end RandomShortening.LPN
