import Shared.Quantum.Algorithms.Implementation

/-! # Making one oracle from another with one query

One query to a standard oracle gives its inverse, its controlled form, a restriction or a reprogrammed form of it, and a phase.
For a string of bits, the standard oracle and the phase oracle are equivalent. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped Kronecker
variable {K X X' Y Z ι : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y]
  [AddCommGroup Y] [Fintype Z] [DecidableEq Z] [AddCommGroup Z] [Fintype ι] [DecidableEq ι] {q r : ℕ}

omit [Fintype X] [Fintype Y] in
theorem standardOracle_eq_controlled_add (H : X → Y) : standardOracle H = controlled fun x => basisMap (· + H x) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  by_cases h : x = x' <;> simp [standardOracle, basisMap_apply, controlled_apply, h]

omit [Fintype X] [Fintype Y] in
theorem standardOracle_conjTranspose (H : X → Y) : (standardOracle H)ᴴ = standardOracle fun x => -H x :=
  conjTranspose_basisMap (ι := X × Y)
    ⟨fun p => (p.1, p.2 + H p.1), fun p => (p.1, p.2 + -H p.1), fun p => by simp, fun p => by simp⟩

omit [Fintype X] in
theorem phaseOracle_eq_controlled_sign (x : X → Bool) :
    phaseOracle x = controlled fun i => diagonal fun b => if b && x i then -1 else 1 := by
  ext ⟨i, b⟩ ⟨j, c⟩
  by_cases h : i = j <;> simp [phaseOracle, diagonal_apply, controlled_apply, h]

omit [Fintype X] in
theorem phaseOracle_conjTranspose (x : X → Bool) : (phaseOracle x)ᴴ = phaseOracle x := by
  rw [phaseOracle, diagonal_conjTranspose]
  refine congrArg diagonal (funext fun p => ?_)
  rw [Pi.star_apply]; split_ifs <;> simp

namespace QueryImplements

/-- Phase kickback, in general: one query applies any unitary representation of `Y` at the value `H x`. -/
theorem representation (H : K → X → Y) (x : X) {ρ : Y → Op ι} (hρ : ∀ y, IsUnitary (ρ y)) (add : ∀ a b, ρ (a + b) = ρ a * ρ b) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => ρ (H k x)) 1 := by
  -- The answer register holds a uniform `y`, and the target has been moved back by `ρ y`.
  let s : Ket (X × Y) := tensor (ket x) (uniformKet Y)
  have hs : IsState s := (isState_ket x).tensor isState_uniformKet
  let spread (φ : Ket ι) : Ket ((X × Y) × ι) := Quantum.controlled (fun p : X × Y => ρ (-p.2)) *ᵥ tensor s φ
  have entry (φ : Ket ι) (z) : spread φ z = s z.1 * (ρ (-z.1.2) *ᵥ φ) z.2 :=
    (controlled_mulVec _ _ _).trans (congrFun (mulVec_smul (ρ (-z.1.2)) (s z.1) φ) z.2)
  have kept (φ ψ : Ket ι) : braket (spread φ) (spread ψ) = braket φ ψ := by
    rw [(isIsometry_controlled fun p : X × Y => hρ (-p.2)).braket_mulVec, braket_tensor, hs.braket_self, one_mul]
  have key (G : X → Y) (φ : Ket ι) : standardOracle G ⊗ₖ (1 : Op ι) *ᵥ spread φ = spread (ρ (G x) *ᵥ φ) := by
    ext ⟨⟨x', y⟩, i⟩
    rw [kronecker_one_mulVec, standardOracle_mulVec, entry, entry, mulVec_mulVec, ← add]
    by_cases h : x' = x
    · subst h; simp only [neg_sub', sub_neg_eq_add]; rfl
    · simp [s, ket_of_ne h]
  exact fun J f φ => ((oracle fun k => standardOracle (H k)).kronecker_one ι J f fun j => spread (φ j)).congr
    (fun _ _ => (kept _ _).symm) fun _ _ => by simp only [key, kept]

/-- One query gives the oracle `x ↦ g x (H (a x)) + b x`, if each `g x` is additive. -/
theorem affine (H : K → X → Y) (a : X' → X) (g : X' → Y → Z) (hg : ∀ x y z, g x (y + z) = g x y + g x z) (b : X' → Z) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => standardOracle fun x => g x (H k (a x)) + b x) 1 := by
  have each (x : X') := representation H (a x) (ρ := fun y => basisMap (· + g x y))
    (fun _ => isIsometry_basisMap (add_left_injective _)) fun y z => by
      rw [basisMap_mul_basisMap]
      exact congrArg basisMap (funext fun w => by simp only [hg, Function.comp_apply]; abel)
  refine ((controlled (V := fun k x => basisMap (· + g x (H k (a x)))) each).const_mul (isUnitary_standardOracle b)).congr
    fun k => ?_
  rw [← standardOracle_eq_controlled_add fun x => g x (H k (a x)), standardOracle_mul]; rfl

/-- The domain may be restricted or renamed. -/
theorem restrict (H : K → X → Y) (a : X' → X) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => standardOracle fun x => H k (a x)) 1 := by
  simpa using affine H a (fun _ y => y) (fun _ _ _ => rfl) fun _ => 0

/-- The oracle may be given the known values `b` on a known set `S`. -/
theorem reprogram (H : K → X → Y) (S : X → Prop) [DecidablePred S] (b : X → Y) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => standardOracle fun x => if S x then b x else H k x) 1 :=
  (affine H id (fun x y => if S x then 0 else y) (fun _ _ _ => by split_ifs <;> simp) fun x => if S x then b x else 0).congr
    fun k => congrArg standardOracle (funext fun x => by split_ifs <;> simp)

theorem standardOracle_inverse (H : K → X → Y) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => (standardOracle (H k))ᴴ) 1 := by
  simpa [standardOracle_conjTranspose] using affine H id (fun _ y => -y) (fun _ _ _ => neg_add _ _) fun _ => 0

theorem phaseOracle_inverse (x : K → X → Bool) :
    QueryImplements (fun k => phaseOracle (x k)) (fun k => (phaseOracle (x k))ᴴ) 1 :=
  (oracle _).congr fun _ => (phaseOracle_conjTranspose _).symm

omit [DecidableEq ι] in
/-- A query to a standard oracle can be wasted. -/
theorem mono [Nonempty X] {κ : Type} [Fintype κ] {H : K → X → Y} {V : K → Matrix κ ι ℂ}
    (h : QueryImplements (fun k => standardOracle (H k)) V q) (hqr : q ≤ r) : QueryImplements (fun k => standardOracle (H k)) V r :=
  h.mono_of_idle isState_uniformKet (fun _ => funext fun _ => standardOracle_mulVec _ _ _) hqr

/-- With a standard oracle, control is free. -/
theorem either_one [Nonempty X] {H : K → X → Y} {U : K → Op ι} (h : QueryImplements (fun k => standardOracle (H k)) U q)
    (κ : Type) [Fintype κ] [DecidableEq κ] :
    QueryImplements (fun k => standardOracle (H k)) (fun k => Quantum.either (1 : Op κ) (U k)) q :=
  ((const isUnitary_one).mono q.zero_le).either h

/-- With a standard oracle, the inverse of a unitary takes as many queries. -/
theorem inverse {H : K → X → Y} {U : K → Op ι} (h : QueryImplements (fun k => standardOracle (H k)) U q) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => (U k)ᴴ) q :=
  ((h.conjTranspose (fun _ => isUnitary_standardOracle _) fun _ => h.isIsometry (isUnitary_standardOracle _)).substitute
    (standardOracle_inverse H)).cast (one_mul q)

/-- One phase query changes the sign of each basis vector `i` for which `c i` holds and bit `a i` is set. -/
theorem signs (x : K → X → Bool) (a : ι → X) (c : ι → Bool) :
    QueryImplements (fun k => phaseOracle (x k)) (fun k => diagonal fun i => if c i && x k (a i) then (-1 : ℂ) else 1) 1 := by
  have act (y : X → Bool) (p : X × Bool) : phaseOracle y *ᵥ ket p = (if p.2 && y p.1 then (-1 : ℂ) else 1) • ket p := by
    ext z
    rw [phaseOracle, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : z = p
    · rw [h]
    · rw [ket_of_ne h, mul_zero, mul_zero]
  refine fun J f φ => Converts.of_parts (fun i => (Converts.query _ fun _ => ket (a i, c i)).smul fun j => φ j i)
    (fun _ _ => sum_congr rfl fun i _ => ?_) fun _ _ => sum_congr rfl fun i _ => ?_
  · rw [braket_smul_left, braket_smul_right, (isState_ket _).braket_self, mul_one, Pi.star_apply]
  · simp only [act, braket_smul_left, braket_smul_right, (isState_ket _).braket_self, Pi.star_apply, mulVec_diagonal, star_mul']
    ring

theorem phase_of_standard (H : K → X → ZMod 2) :
    QueryImplements (fun k => standardOracle (H k)) (fun k => phaseOracle fun x => H k x = 1) 1 := by
  have bit : ∀ y z : ZMod 2, decide (y + z = 1) = xor (decide (y = 1)) (decide (z = 1)) := by decide
  have each (x : X) := representation H x (ρ := fun y => diagonal fun b : Bool => if b && y = 1 then (-1 : ℂ) else 1)
    (fun _ => isUnitary_diagonal fun _ => by split_ifs <;> simp) fun y z => by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun b => ?_)
      rw [bit]
      cases b <;> cases decide (y = 1) <;> cases decide (z = 1) <;> simp
  exact (controlled (V := fun k x => diagonal fun b : Bool => if b && H k x = 1 then (-1 : ℂ) else 1) each).congr
    fun _ => (phaseOracle_eq_controlled_sign _).symm

theorem standard_of_phase (x : K → X → Bool) :
    QueryImplements (fun k => phaseOracle (x k)) (fun k => standardOracle fun i => if x k i then (1 : ZMod 2) else 0) 1 := by
  have bit : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have two : (1 + 1 : ZMod 2) = 0 := by decide
  obtain ⟨s, real, sq⟩ : ∃ s : ℂ, (starRingEnd ℂ) s = s ∧ s * s = 2⁻¹ :=
    ⟨(√2⁻¹ : ℝ), Complex.conj_ofReal _, by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp⟩
  -- The Hadamard transform on the answer turns the one oracle into the other.
  let F : Matrix Bool (ZMod 2) ℂ := of fun b y => if b && y = 1 then -s else s
  have hF : IsIsometry F := by
    refine Matrix.ext fun y z => ?_
    rcases bit y with rfl | rfl <;> rcases bit z with rfl | rfl <;> simp [F, mul_apply, one_apply, real, sq] <;> norm_num
  have all := isIsometry_controlled fun _ : X => hF
  refine (oracle _).of_ancillas all all fun k => ?_
  rw [phaseOracle_eq_controlled_sign, standardOracle_eq_controlled_add, controlled_mul, controlled_mul]
  refine congrArg Quantum.controlled (funext fun i => Matrix.ext fun b y => ?_)
  rw [mul_basisMap, diagonal_mul]
  cases b <;> cases x k i <;> rcases bit y with rfl | rfl <;> simp [F, two]

end QueryImplements

end Shared.Quantum
