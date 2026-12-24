import RefutingSat.Forger.Cipher
import RefutingSat.Statements.PartTwo

/-!
# A key that nobody can generate (Sections 2 and 8)

`Forger.Minimax` finds the forger, `Forger.Retransmission` and `Forger.Cipher` turn his formulas into a cipher.
It is stretched along a chain for the Three XORs scheme (`Encryption.Chain`), and along a tree for the other uses
(`Forger.Tree`). Here is the minimax lemma in the words of the paper.
-/

namespace RefutingSat
open Complexity Cryptography

theorem forger_exists : ForgerExists := by
  refine ⟨4 ^ (1 + 7 + 2 + 1), fun k n m S _ pos => ?_⟩
  rw [← budget_eq]
  have short : len (Formula k n m) ≤ S + k * n * m + k * n * m :=
    (len_formula_le k n m).trans (by nlinarith [Nat.mul_le_mul_left (k * m) (NeZero.pos n)])
  have general (μ : Law (Formula k n m)) (Good : Formula k n m → Prop)
      (hard : ∀ A : Formula k n m → F2, HasCirc A (budget (S + k * n * m) (1 + 7 + 2)) →
        ¬(1 / 2 ≤ μ.pr (A · = 1) ∧ ∀ Φ, A Φ = 1 → ¬Good Φ)) :
      ∃ forged : Law (Formula k n m), 1 / 2 ≤ forged.pr Good ∧ forged ≈[S, 1 / S] μ := by
    obtain ⟨forged, often, looks⟩ := exists_forger μ Good (p := 1 / 2) short (by omega)
      (by norm_num) (by norm_num) fun A easy sound => not_le.1 fun half =>
        hard _ ((easy.decide id).mono (budget_le_budget (add_le_budget (le_budget (by omega)) (le_budget (by omega))) 7))
          ⟨by simpa using half, fun Φ accepted sat => sound Φ sat (truth_eq_one.1 accepted)⟩
    exact ⟨forged, by linarith, looks.mono (by omega) (by gcongr; omega)⟩
  exact ⟨general _ _, fun _ => general _ _⟩

end RefutingSat
