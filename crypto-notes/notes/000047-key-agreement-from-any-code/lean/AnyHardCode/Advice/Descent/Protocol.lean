import AnyHardCode.Advice.Derivation.Chain
import AnyHardCode.Advice.Descent.Setting
import AnyHardCode.Advice.Descent.Strings
import AnyHardCode.Advice.Descent.Tests
import AnyHardCode.Protocol.Cancellation

/-! # A false label gives a protocol

Suppose that the label `t` moves the orbit of some copy of `x` under the solvable group `R`. Then the claim of the coset `t R`
is false at that copy, and the transporter can read its alphabet. Since this claim follows from the premises, we have a
refutation, and the parties run it as in Part II. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv Finset PermGroups
open scoped Pointwise

/-- The advice: labels for a subgroup `H`, one of which is false at the copy `g • x`. -/
structure FalseLabel (S : Setting) where
  (H R M : Subgroup (Perm S.V))
  Λ : Finset (Perm S.V)
  (t g : Perm S.V)
  le : H ≤ S.G
  labels : AreLabels S.scale H R M Λ
  solvable : Group.IsSolvable R
  label : t ∈ Λ
  mem : g ∈ H
  moves : ∀ r ∈ R, t • g • S.x ≠ r • g • S.x

instance (S : Setting) : Coded (FalseLabel S) :=
  .comap (fun w => (w.H, w.R, w.M, w.Λ, w.t, w.g)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)

namespace FalseLabel
variable {S : Setting} (w : FalseLabel S)

/-- The copy at which the label is false. -/
abbrev copy : S.X := w.g • S.x

/-- The transporter finds a mask in `R` that takes the copy to `y`. -/
def Reaches (y : S.X) : Prop := S.transport w.R w.copy y ∈ w.R ∧ S.transport w.R w.copy y • w.copy = y

/-- The transporter recognizes the first letter of the label's alphabet. -/
theorem reaches_first {r : Perm S.V} (mask : r ∈ w.R) : w.Reaches (r • w.copy) :=
  S.transports w.R (w.labels.kernel_le.trans w.le) w.solvable w.g (w.le w.mem) r mask

/-- It never accepts the second letter, since the label is false. -/
theorem not_reaches_second {r z : Perm S.V} (mask : r ∈ w.R) (mem : z ∈ w.t • (w.R : Set (Perm S.V))) :
    ¬w.Reaches (r • z⁻¹ • w.copy) := by
  rintro ⟨found, reaches⟩
  generalize S.transport _ _ _ = r' at found reaches
  have normal := w.labels.normal (w.labels.mem _ w.label)
  refine w.moves _ ((normal _).1 (mul_mem (mul_mem (w.R.inv_mem found) mask) (w.R.inv_mem (mem_smul_iff.1 mem)))) ?_
  simpa [mul_smul, eq_inv_smul_iff] using reaches

theorem premise_inside {E : Set (Perm S.V)} (mem : E ∈ premises S.scale w.H w.M) : E.Nonempty ∧ pick E ∈ w.H := by
  obtain ⟨K, le, -, coset⟩ := exists_of_mem_premises w.labels mem
  obtain ⟨h, inside, rfl⟩ := mem_cosets.1 coset
  have nonempty : (h • (K : Set (Perm S.V))).Nonempty := by simp
  exact ⟨nonempty, (mul_mem_cancel_left (w.H.inv_mem inside)).1 (le (mem_smul_iff.1 (pick_mem nonempty)))⟩

/-- The parties derive the claim of the label, and Bob reads it. -/
def refutation (maroti : Maroti) : firstLine w.copy (premises S.scale w.H w.M) ⊢ .clear F2 :=
  have nonempty : (w.t • (w.R : Set (Perm S.V))).Nonempty := by simp
  (deriveLabel maroti S.scale w.copy w.H w.R w.M w.Λ w.labels w.t w.label).cast
    (firstLine_eq fun _ mem => (w.premise_inside mem).1).symm (by rw [claim_eq _ nonempty, groupOf_smul, groupOf_coe]) ≫
  readLiteral F2 w.R w.copy ((pick (w.t • (w.R : Set (Perm S.V))))⁻¹ • w.copy) w.Reaches (fun _ => w.reaches_first)
    fun _ mask => w.not_reaches_second mask (pick_mem nonempty)

end FalseLabel

variable {I : Type} [Coded I] {S : I → Setting}

/-- The common input of the parties: a setting, a false label, and a number `k` for the error `2⁻ᵏ`. -/
abbrev Input (S : I → Setting) : Type := Σ i, FalseLabel (S i) × ℕ

/-- **The protocol of a false label.** For each coset `E` of the first line there are two tests, which simulate a session around
a given object, and see only its orbit under the group of `E`. An eavesdropper makes one of them tell two copies apart. -/
theorem exists_protocol (maroti : Maroti) (hS : Setting.Efficient enc S) :
    ∃ (P : Input S → BitAgreement) (test : ∀ z : Input S, Set (Perm (S z.1).V) × F2 × (S z.1).X → Law (List Word × F2))
      (loss : Input S → ℕ), IsUniform P ∧ (∀ z, (P z).error ≤ 1 / 2 ^ z.2.2) ∧ PTime enc loss ∧
      PApprox (ext enc fun z : Input S => Set (Perm (S z.1).V) × F2 × (S z.1).X) (fun p => test p.1 p.2) ∧
      (∀ z E v y, ∀ k ∈ groupOf E, test z (E, v, k • y) = test z (E, v, y)) ∧
      ∀ z (eve : Eve) (ε : ℝ), 0 ≤ ε → 1 / 2 ^ z.2.2 + loss z * ε < eve.advantage (P z) →
        ∃ E ∈ premises (S z.1).scale z.2.1.H z.2.1.M, ∃ v, ∃ g ∈ z.2.1.H, ∃ h ∈ z.2.1.H,
          ε ≤ eve.success (test z (E, v, g • (S z.1).x)) - eve.success (test z (E, v, h • (S z.1).x)) := by
  have setting : Setting.Efficient enc fun z : Input S => S z.1 := hS.pull Sigma.fst (PTime.sigmaFst .self)
  have listed := ptime_premises setting.scale (by polytime) (by polytime) fun z => z.2.1.labels
  have refutation : Derivation.Efficient enc fun z : Input S => z.2.1.refutation maroti := by by_parts
  obtain ⟨W, hW, work⟩ := refutation.pbound_work.exists_ptime
  obtain ⟨P, simulate, loss, uniform, -, error, simulation, hloss, reads⟩ :=
    exists_protocol_of_refutation (.const F2) refutation (t := fun z => z.2.2) work hW (by by_parts)
  refine ⟨P, fun z j => plant z.2.1.copy (premises (S z.1).scale z.2.1.H z.2.1.M) (simulate z) j.1 j.2.1 j.2.2,
    fun z => loss z * (2 * #(premises (S z.1).scale z.2.1.H z.2.1.M)), uniform, error,
    by by_parts, by by_parts, fun z E v y k mask => plant_smul mask v y, fun z eve ε nonneg advantage => ?_⟩
  -- Eve reads the first line, so she reads one of its alphabets.
  have gap := lt_of_add_lt_add_left (advantage.trans_le (reads z eve))
  rw [Nat.cast_mul, mul_assoc, Nat.cast_mul, Nat.cast_ofNat] at gap
  obtain ⟨E, mem, v, g, hg, h, hh, apart⟩ :=
    exists_gap (fun _ mem => (z.2.1.premise_inside mem).2) nonneg (lt_of_mul_lt_mul_left gap (Nat.cast_nonneg _))
  exact ⟨E, mem, v, _, mul_mem hg z.2.1.mem, _, mul_mem hh z.2.1.mem, by simpa only [mul_smul] using apart⟩

end AnyHardCode.Advice
