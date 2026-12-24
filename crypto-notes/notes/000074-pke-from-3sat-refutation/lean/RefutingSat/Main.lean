import RefutingSat.Dense
import RefutingSat.Encryption
import ThreeXors.Paper.Translation.GateLists

/-!
# Public-key encryption if random 3-SAT is hard to refute (Theorem 1.1)

The proof follows Figure 2 of the paper.

                        ┌─→ forged formulas ─→ a cipher of low degree ────┐
    refutation is hard ─┤                                                 ├─→ the Three XORs scheme is secure
                        └─→ walks and votes ─→ the hint problem is hard ──┘

The upper road runs through `Forger.Minimax`, `Forger.Cipher` and `Encryption.Chain`. The lower one is `Dense`, and
`Encryption` joins them. Theorem 1.2 is in `Sparse`.
-/

namespace RefutingSat

theorem dense_eq : dense = (· ^ (1 + 0.499 : ℝ)) := funext fun n => congrArg (n ^ ·) (by norm_num)

/-- **Theorem 1.1, first part.** -/
theorem encryption_from_dense_formulas : EncryptionFromDenseFormulas := fun model hard =>
  have hints := (hints_from_dense_formulas model).1 hard
  (encryption_from_refutation_and_hints 3 0.499 (by norm_num)).1 (fun c => dense_eq ▸ (hard c).inSomeModel) hints

/-- **Theorem 7.2, second part.** -/
theorem subexponential_from_dense_formulas : SubexponentialFromDenseFormulas := fun model δ pos hard =>
  have hints := (hints_from_dense_formulas model).2 δ pos hard
  ((encryption_from_refutation_and_hints 3 0.499 (by norm_num)).2 δ pos (dense_eq ▸ hard.inSomeModel)).1 hints

open ThreeXors.Paper in
/-- **Theorem 1.1, second part.** The obfuscator is also correct in the usual sense. -/
theorem obfuscation_from_dense_formulas : ObfuscationFromDenseFormulas := fun model δ pos hard =>
  (subexponential_from_dense_formulas model δ pos hard).imp_left
    (Attackers.GateListObfuscatorExists.obfuscationExists (V := circuits))

end RefutingSat
