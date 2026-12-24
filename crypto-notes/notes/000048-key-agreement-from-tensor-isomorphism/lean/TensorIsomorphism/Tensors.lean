import TensorIsomorphism.Statements.Headline
import TensorIsomorphism.Statements.PartTwo
import TensorIsomorphism.Tensors.Feasible
import TensorIsomorphism.Time.Cubic

/-!
# Key agreement from tensor isomorphism (Theorems 8.2 and 1.1), and the converse (Proposition 9.1)

Tensors form a ladder whose levels have exactly the formats of the assumption. Everything else comes from the theorems
on ladders.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter Ladder

/-! ## The ladder -/

theorem tensors_form_a_ladder : TensorsFormALadder := by
  have hF : PTime enc fun p : GF × ℕ => p.1 := PTime.self.fst
  have efficient := tensorLadder_efficient hF PTime.self.snd
  obtain ⟨size, small, sampling⟩ := (tensorLadder_moves hF PTime.self.snd).all_levels efficient.length
  obtain ⟨c, le⟩ := exists_le_pow small
  refine ⟨efficient, c, fun F n three => ⟨?_, tensorLadder_children (by omega), tensorLadder_formats (by omega)⟩⟩
  exact tensorLadder_valid three fun j lt =>
    (sampling (F, n) j lt).mono (F.inv_pow_anti (Schedule.format_mem F (by omega) j).1) (le F n)

theorem tensorLadder_cubic : IsCubic tensorLadder 3 := by
  obtain ⟨efficient, c, ladder⟩ := tensors_form_a_ladder
  refine ⟨efficient, ⟨c, fun F n three => (ladder F n three).1⟩, 6, fun F n three => ?_⟩
  have length := tensorLadder_length (F := F) (n := n) (by omega)
  have cube : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have two := F.two_le
  refine ⟨by omega, ?_⟩
  calc (tensorLadder F n).D
    _ ≤ 2 * F.q * (3 * n ^ 3) := (tensorLadder_children (by omega)).trans_le (Nat.mul_le_mul (by omega) (by omega))
    _ = 6 * n ^ 3 * F.q := by ring

theorem tensorLadder_polynomial (F : GF) : IsPolynomial (tensorLadder F) :=
  tensorLadder_cubic.isPolynomial F (tensorLadder_efficient (.const F) .self)

variable {𝒜 : Adversaries} {F : GF}

/-- On this ladder, the hypothesis of Theorem 7.4 is decisional tensor isomorphism at all the formats. -/
theorem tensorLadder_hides_iff {n S : ℕ} {ε : ℝ} (two : 2 ≤ n) :
    Hides 𝒜 (tensorLadder F n) S ε ↔ ∀ f ∈ formats n, DTI 𝒜 F f S ε := by
  rw [← tensorLadder_formats (F := F) two, Set.forall_mem_image]
  rfl

/-- The hypothesis of Theorem 1.1 says the same asymptotically. -/
theorem tensorAssumption_iff : TensorAssumption 𝒜 F ↔ Polynomially fun n => Hides 𝒜 (tensorLadder F n) := by
  refine ⟨fun assumption => ?_, fun hide f mem => hide.imp ((eventually_ge_atTop 2).mono fun n two _ _ hide => ?_)⟩
  · have all := polynomially_all_formats (formats := fun n => {f | 1 ≤ n → f ∈ formats n}) (P := DTI 𝒜 F)
      (fun n => ⟨_, fun pos => Schedule.format_mem F pos 0⟩) (fun _ => monotonic_cannotTell) assumption
    exact all.imp ((eventually_ge_atTop 2).mono fun n two _ _ all => (tensorLadder_hides_iff two).2 fun f mem =>
      all f fun _ => mem)
  · exact (tensorLadder_hides_iff two).1 hide _ (mem n (by omega))

/-! ## Key agreement -/

theorem tensor_theorem : TensorTheorem := by
  obtain ⟨c, walk⟩ := tensorLadder_cubic.walk
  refine ⟨tensorLadder_cubic.efficient.runsInPolyTime, c, fun F n lam three _ => ?_⟩
  obtain ⟨messages, objects, error, secure⟩ := walk F n lam three
  exact ⟨messages, objects, error, fun 𝒜 S ε hard => secure 𝒜 S ε ((tensorLadder_hides_iff (by omega)).2 hard)⟩

theorem tensorLadder_messages_le (F : GF) : ∀ n, 2 * (tensorLadder F n).L + 1 ≤ 3 * n ^ 3 + 3
  | 0 => le_rfl
  | 1 => show 5 ≤ 6 by omega
  | n + 2 => by
    have length := tensorLadder_length (F := F) (n := n + 2) (by omega)
    have : (n + 2) ^ 2 * 2 ≤ (n + 2) ^ 3 := Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)
    omega

/-- **Theorem 1.1.** The protocol is the walk on the ladder of tensors, with `λ = n`. -/
theorem keys_from_tensors : KeysFromTensors := fun _ F assumption =>
  ((tensorLadder_polynomial F).keyAgreement (tensorAssumption_iff.1 assumption)).mono (tensorLadder_messages_le F)

/-! ## Every format is needed -/

theorem every_format_is_needed : EveryFormatIsNeeded := by
  intro F n lam three 𝓛 i u T distinguisher η pos tells
  obtain ⟨c, valid⟩ := tensorLadder_cubic.valid
  have gap : η + 2 * (1 / F.q ^ n) + 1 / F.q ^ n ≤ 𝓛.gap (i + 1) distinguisher := le_of_eq_of_le (by ring) tells
  exact ⟨(valid F n three).oneCall_succeeds i u gap, (valid F n three).manyCalls_succeeds i u pos.le gap lam⟩

theorem security_implies_assumption : SecurityImpliesAssumption := by
  obtain ⟨efficient, ⟨_, valid⟩, -⟩ := tensorLadder_cubic
  obtain ⟨W, small, hide⟩ := efficient.masksHide
  obtain ⟨c, le⟩ := (((measures_field.prod measures_nat).prod measures_nat).le_pow small).exists
  refine ⟨c, fun 𝒜 F n lam S ε three pos secure => (tensorLadder_hides_iff (by omega)).1 fun j mem => ?_⟩
  have size := Nat.add_le_add_left (le ((F, n), lam) (n + F.q + lam) (by omega) (by dsimp only; omega)) S
  exact (hide (F, n) lam (valid F n three) pos size secure j mem).mono le_rfl (le_of_eq (by ring))

theorem secure_iff_assumption : SecureIffAssumption := fun _ F =>
  ⟨fun secure => tensorAssumption_iff.2 ((tensorLadder_polynomial F).hides secure),
    fun assumption => (tensorLadder_polynomial F).secure (tensorAssumption_iff.1 assumption)⟩

end TensorIsomorphism
