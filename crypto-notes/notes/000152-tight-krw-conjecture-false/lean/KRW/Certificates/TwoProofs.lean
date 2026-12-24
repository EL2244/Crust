import KRW.Certificates.ProofCost
import KRW.Inversion.Basic
import KRW.Formulas.Indistinguishable

/-!
# Witness-indistinguishable proofs without a trusted setup

The prover chooses an instance `τ` of inversion and gives two proofs, under the reference strings `(τ, 0)` and `(τ, 1)`. The
string with the right answer to `τ` hides and the other binds. So the pair is always sound, and to learn which witness was used
one has to invert.

In the paper `τ` shares its matrix with the puzzle. Here it is chosen afresh, so that witness indistinguishability is a theorem
by itself.
-/

noncomputable section

namespace KRW

open Complexity Matrix

variable {α : Type} [Bits α] {l : ℕ} {M : Measure} {b d η : ℝ}

/-- The matrix `U` with the row `b` added. -/
def refMatrix (τ : Triple l) : Matrix (Option (Fin l)) (Fin l) F2 := of fun c a => c.elim (τ.2.1 a) (τ.1.1 · a)

/-- The vector `y` with the entry `β` added. -/
def refVector (τ : Triple l) (β : F2) : Option (Fin l) → F2 := fun c => c.elim β τ.2.2

theorem isProj_refMatrix {τ : α → Triple l} (h : IsProj τ) : IsProj fun x => refMatrix (τ x) := isProj_matrix fun
  | none, a => (IsProj.apply a).comp h.snd.fst
  | some i, a => isProj_entry (isProj_val h.fst) i a

theorem isProj_refVector {τ : α → Triple l} (h : IsProj τ) (β : F2) : IsProj fun x => refVector (τ x) β :=
  .pi fun c => .elim c (.const β) h.snd.snd

/-- With the right answer, the reference string hides. -/
theorem refVector_invert (τ : Triple l) : refVector τ (invert τ) = refMatrix τ *ᵥ (τ.1.1⁻¹ *ᵥ τ.2.2) := funext fun
  | none => rfl
  | some i => show τ.2.2 i = (τ.1.1 *ᵥ (τ.1.1⁻¹ *ᵥ τ.2.2)) i by rw [mulVec_mulVec, UT.mul_inv, one_mulVec]

/-- With the wrong answer, it binds. -/
theorem exists_extractor (τ : Triple l) : ∃ θ, θ ᵥ* refMatrix τ = 0 ∧ θ ⬝ᵥ refVector τ (invert τ + 1) = 1 := by
  refine ⟨fun c => c.elim 1 (τ.2.1 ᵥ* τ.1.1⁻¹), funext fun a => ?_, ?_⟩
  · rw [vecMul, dotProduct, Fintype.sum_option]
    change 1 * τ.2.1 a + (τ.2.1 ᵥ* τ.1.1⁻¹ ᵥ* τ.1.1) a = 0
    rw [vecMul_vecMul, UT.inv_mul, vecMul_one, one_mul, LinearBits.add_self]
  · rw [dotProduct, Fintype.sum_option]
    change 1 * (invert τ + 1) + τ.2.1 ᵥ* τ.1.1⁻¹ ⬝ᵥ τ.2.2 = 1
    rw [← dotProduct_mulVec, one_mul]
    exact LinearBits.add_add_cancel_middle _ _

namespace QuadraticSystem

variable (Q : QuadraticSystem α)

/-- An instance of inversion, and a proof for each of its two possible answers. -/
abbrev Proofs (l : ℕ) : Type := Triple l × (F2 → GrothSahai.Proof (Option (Fin l)) (Fin l) Q.Unknown Q.Equation)

/-- The coins for the two proofs. -/
abbrev Coins (l : ℕ) : Type := F2 → GrothSahai.Coins (Fin l) Q.Unknown Q.Equation

def Accepts (x : α) (π : Q.Proofs l) : Prop :=
  ∀ β, GrothSahai.Accepts (refMatrix π.1) (refVector π.1 β) Q.unit (Q.coeff x) (π.2 β)

/-- The two proofs, the one for the answer `β` being made from the witness `z β`. -/
def prove (x : α) (z : F2 → Q.Unknown → F2) (τ : Triple l) (r : Q.Coins l) : Q.Proofs l :=
  (τ, fun β => GrothSahai.prove (refMatrix τ) (refVector τ β) Q.unit (Q.coeff x) (z β) (r β))

/-- The honest prover uses the same witness twice. -/
def proofLaw (l : ℕ) (x : α) (z : Q.Unknown → F2) : Law (Q.Proofs l) :=
  (unif (Triple l)).bind fun τ => law (Q.prove x (fun _ => z) τ)

variable {Q} {x : α}

theorem complete {z : Q.Unknown → F2} (hz : Q.IsSolution x z) (τ : Triple l) (r : Q.Coins l) :
    Q.Accepts x (Q.prove x (fun _ => z) τ r) := fun β => GrothSahai.complete _ _ hz (r β)

theorem sound {π : Q.Proofs l} (h : Q.Accepts x π) : ∃ z, Q.IsSolution x z :=
  let ⟨_, hA, hv⟩ := exists_extractor π.1
  ⟨_, GrothSahai.sound hA hv (h _)⟩

/-- Only the witness of the binding proof matters. -/
theorem law_prove_eq {z z' : F2 → Q.Unknown → F2} (hz : ∀ β, Q.IsSolution x (z β)) (hz' : ∀ β, Q.IsSolution x (z' β))
    (τ : Triple l) (same : z (invert τ + 1) = z' (invert τ + 1)) : law (Q.prove x z τ) = law (Q.prove x z' τ) := by
  have split (z : F2 → Q.Unknown → F2) : law (Q.prove x z τ) =
      (Law.pi fun β => law (GrothSahai.prove (refMatrix τ) (refVector τ β) Q.unit (Q.coeff x) (z β))).map (τ, ·) := by
    rw [← law_pi_eq_pi]
    rfl
  rw [split, split]
  refine congrArg (fun μ => (Law.pi μ).map (τ, ·)) (funext fun β => ?_)
  by_cases h : β = invert τ
  · rw [h, refVector_invert, GrothSahai.law_prove _ _ (hz _), GrothSahai.law_prove _ _ (hz' _)]
  · rw [← F2.add_one_eq_of_ne h, same]

variable (hQ : lg Q.size ≤ b) (hl : lg (l + 1) ≤ b)
include hQ hl

theorem computes_prove (z : F2 → Q.Unknown → F2) (r : Q.Coins l) :
    M.Computes (8 * b + 16) fun y : α × Triple l => Q.prove y.1 z y.2 r := by
  have b0 := (lg_nonneg _).trans hl
  exact .prod ((Measure.Computes.proj IsProj.id.snd).mono (by linarith)) (.pi (by linarith) fun β =>
    GrothSahai.computes_prove ((lg_mono (by simp)).trans hl) (Q.lg_unknown_le.trans hQ) (.proj (isProj_refMatrix IsProj.id.snd))
      (.proj (isProj_refVector IsProj.id.snd β)) (Q.computes_coeff.comp_proj fun y : α × Triple l => y.1).of_depth _ _ _)

theorem decides_accepts : M.Decides (11 * b + 21) fun y : α × Q.Proofs l => Q.Accepts y.1 y.2 := by
  have b0 := (lg_nonneg _).trans hl
  have each (β : F2) := GrothSahai.decides_accepts (M := M) (α := α × Q.Proofs l) (by simpa using hl)
    ((lg_mono (by simp)).trans hl) (Q.lg_unknown_le.trans hQ) (Q.lg_equation_le.trans hQ)
    (.proj (isProj_refMatrix IsProj.id.snd.fst)) (.proj (isProj_refVector IsProj.id.snd.fst β))
    (Q.computes_coeff.comp_proj Prod.fst IsProj.id.fst).of_depth (π := fun y => y.2.2 β)
    ((IsProj.apply β).comp IsProj.id.snd.snd) Q.unit
  exact (Measure.Decides.all (b := 1) (by linarith) (by simp) each).mono (by linarith)

/-- **Witness indistinguishability.** Given `τ` and a claimed answer, use `z` in the proof for that answer and `z'` in the other.
If the claim is right the result is a proof from `z'`, and if it is wrong, a proof from `z`. -/
theorem witness_indist {z z' : Q.Unknown → F2} (hz : Q.IsSolution x z) (hz' : Q.IsSolution x z')
    (hard : M.Indist d η (law fun τ : Triple l => (τ, invert τ)) (law fun τ : Triple l => (τ, invert τ + 1))) :
    M.Indist (d - (8 * b + 16 + 2)) η (Q.proofLaw l x z') (Q.proofLaw l x z) := by
  let mixed (claim β : F2) := if β = claim then z else z'
  have solves (claim β : F2) : Q.IsSolution x (mixed claim β) := by unfold mixed; split_ifs <;> assumption
  have cheap (r : Q.Coins l) : M.Computes (8 * b + 16 + 2) fun y : Triple l × F2 => Q.prove x (mixed y.2) y.1 r := by
    have fixed (claim : F2) := (computes_prove (M := M) hQ hl (mixed claim) r).comp_proj fun y : Triple l × F2 => (x, y.1)
    refine (Measure.Computes.ite ((Measure.Computes.proj IsProj.id.snd).eq_one.mono (fixed 0).nonneg) (fixed 1) (fixed 0)).congr
      fun y => ?_
    rcases F2.eq_zero_or_one y.2 with h | h <;> simp [h]
  have right (τ : Triple l) : law (Q.prove x (fun _ => z') τ) = law (Q.prove x (mixed (invert τ)) τ) :=
    law_prove_eq (fun _ => hz') (solves _) τ (by simp [mixed])
  have wrong (τ : Triple l) : law (Q.prove x (fun _ => z) τ) = law (Q.prove x (mixed (invert τ + 1)) τ) :=
    law_prove_eq (fun _ => hz) (solves _) τ (by simp [mixed])
  simp only [proofLaw, right, wrong]
  exact hard.randomMap (unif (Q.Coins l)) cheap

end QuadraticSystem

end KRW
