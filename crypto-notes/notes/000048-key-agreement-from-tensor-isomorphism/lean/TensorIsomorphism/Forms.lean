import TensorIsomorphism.Forms.Feasible
import TensorIsomorphism.Statements.Headline
import TensorIsomorphism.Statements.PartTwo
import TensorIsomorphism.Time.Cubic

/-! # Key agreement from spaces of forms (Theorem 8.3) -/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography Filter Ladder

theorem forms_form_a_ladder : FormsFormALadder := by
  intro τ
  have hF : PTime enc fun p : GF × ℕ => p.1 := PTime.self.fst
  have efficient := formLadder_efficient τ hF PTime.self.snd
  obtain ⟨size, small, sampling⟩ := (formLadder_moves τ hF PTime.self.snd).all_levels efficient.length
  obtain ⟨c, le⟩ := exists_le_pow small
  refine ⟨efficient, c, fun F n five => ⟨formLadder_valid five fun j lt => ?_, formFormat_mem F τ (by omega)⟩⟩
  have enough : n ≤ (formFormat F τ n j).1 := (formFormat_mem F τ (by omega) j).elim (·.1.ge) (·.2.2.1)
  exact (sampling (F, n) j lt).mono (F.inv_pow_anti enough) (le F n)

theorem formLadder_cubic (τ : FormType) : IsCubic (formLadder · τ) 5 := by
  obtain ⟨efficient, c, ladder⟩ := forms_form_a_ladder τ
  refine ⟨efficient, ⟨c, fun F n five => (ladder F n five).1⟩, 17, fun F n five => ?_⟩
  have length := formLadder_length_le (F := F) (τ := τ) (n := n) (by omega)
  have two := F.two_le
  refine ⟨by omega, ?_⟩
  calc (formLadder F τ n).D
    _ ≤ (F.q + 1) * (formLadder F τ n).L + (2 * n + 1) * n := formLadder_children_le (by omega)
    _ ≤ 2 * F.q * (7 * n ^ 3) + 3 * n * (n * (n * F.q)) := Nat.add_le_add (Nat.mul_le_mul (by omega) length)
      (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right n (Nat.mul_pos (by omega) (by omega))))
    _ = 17 * n ^ 3 * F.q := by ring

theorem form_theorem : FormTheorem := by
  intro τ
  obtain ⟨c, walk⟩ := (formLadder_cubic τ).walk
  refine ⟨(formLadder_cubic τ).efficient.runsInPolyTime, c, fun F n lam five _ => ?_⟩
  obtain ⟨messages, objects, error, secure⟩ := walk F n lam five
  exact ⟨messages, objects, error, fun 𝒜 S ε hard => secure 𝒜 S ε fun j _ => hard _ _ (formFormat_mem F τ (by omega) j)⟩

theorem keys_from_forms : KeysFromForms := by
  intro 𝒜 F τ assumption
  have all := polynomially_all_formats (formats := formFormats) (P := fun f => DFI 𝒜 F τ f.1 f.2)
    (fun n => ⟨(n, n), .inl ⟨rfl, rfl⟩⟩) (fun _ => monotonic_cannotTell) fun f mem =>
      assumption (f · |>.1) (f · |>.2) mem
  have hide : Polynomially fun n => Hides 𝒜 (formLadder F τ n) :=
    all.imp ((eventually_ge_atTop 1).mono fun n pos _ _ all j _ => all _ (formFormat_mem F τ pos j))
  have polynomial := (formLadder_cubic τ).isPolynomial F (formLadder_efficient τ (.const F) .self)
  refine ⟨14, (polynomial.keyAgreement hide).mono ?_⟩
  rintro (_ | n)
  · exact show 2 * (0 * _) + 1 ≤ _ by omega
  · have := formLadder_length_le (F := F) (τ := τ) (n := n + 1) (by omega)
    omega

end TensorIsomorphism
