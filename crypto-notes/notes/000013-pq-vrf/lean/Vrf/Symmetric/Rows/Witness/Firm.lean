import Vrf.Symmetric.Rows.Witness.Table
/-! # The premises of the figures for hits and late inputs -/
noncomputable section
namespace Vrf.Symmetric.Rows.Witness
open Classical Vrf.Core Vole Fintype AsconVrf Qrom
open Common hiding beside right

/-- The premises of Fair hold for a target of one output, and for two uniform inputs. -/
theorem fair_met : (∀ y, mass (unif Cipher.Dg) {y} ≤ 1 / 2 ^ 128) ∧ ∀ x, mass (unif (Fin 2 → In)) {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 200 := by
  have c : card In = 2 ^ 256 := by simp
  refine ⟨fun y => ?_, fun x => ?_⟩
  · rw [mass_unif_eq, show card Cipher.Dg = 2 ^ 256 from c, Nat.card_unique]; norm_num
  · have n : Nat.card {xs : Fin 2 → In | ∃ i, xs i = x} ≤ Nat.card (Fin 2 × In) := Nat.card_le_card_of_surjective
      (fun p : Fin 2 × In => (⟨Function.update (fun _ => p.2) p.1 x, p.1, Function.update_self ..⟩ : {xs : Fin 2 → In | ∃ i, xs i = x})) (by
        rintro ⟨xs, i, rfl⟩
        refine ⟨(i, xs (i + 1)), Subtype.ext (funext fun j => ?_)⟩
        fin_cases i <;> fin_cases j <;> rfl)
    rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := In), c] at n
    have n' : (Nat.card {xs : Fin 2 → In | ∃ i, xs i = x} : ℝ) ≤ 2 * 2 ^ 256 := by exact_mod_cast n
    rw [mass_unif_eq, card_fun, c, card_fin, div_le_iff₀ (by positivity)]
    exact n'.trans (by norm_num)
end Vrf.Symmetric.Rows.Witness
