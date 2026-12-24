import NearLinearGoldreich.Scheme.AllLevels
import NearLinearGoldreich.Scheme.Size
import Bridges.ThreeXors.Conclusions

/-! # The scheme on wider sets of coordinates (Section 12)

This is the scheme of Three XORs on a tree whose segments grow by a fixed power (`Scheme/Tree`), so that every node has
a wide family (`Scheme/Pads`). It is put together in `Scheme/AllLevels`.

Key generation draws the scheme's public strings and tests those that can be tested. The formal theorems of Three XORs do
this in polynomial time, so the scheme that we get needs no advice. -/

namespace NearLinearGoldreich
open Filter Complexity Cryptography

/-- **Theorem 6.8,** for all levels at once. For every c there are an exponent g and a polynomial-time scheme of size t that
is secure if the three conditions hold. -/
theorem general_construction (c : ℕ) : ∃ g, 12 ≤ g ∧
    ∃ (p s l : ℕ → ℕ) (E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (l t))),
      Encryption.IsEfficient E ∧ (∀ᶠ t in atTop, (E t).HasSize t) ∧
      (AtAllLevels (Split c g) → AtAllLevels (Shallow g) → AtAllLevels Hint → Secure E) := by
  obtain ⟨g, hg, E, ⟨key, encrypt, decrypt⟩, secure⟩ := Scheme.on_strings c
  obtain ⟨root, fast, size, same⟩ := exists_hasSize (Bridges.isEfficient_toEncryption key encrypt decrypt .self)
  refine ⟨g, hg, _, _, _, _, fast, size, fun split shallow hint => same fun A => ?_⟩
  -- Reading the oracle's answers as strings triples the size of an attacker, which one more factor log t pays for.
  filter_upwards [secure split shallow hint (A + 1), eventually_ge_atTop (2 ^ 3)] with t cca large
  have three : 3 ≤ Nat.log 2 t := Nat.le_log_of_pow_le one_lt_two large
  have level : Nat.log 2 t ^ A + 2 ≤ t.log2 ^ (A + 1) := by
    rw [Nat.log2_eq_log_two, pow_succ]
    nlinarith [Nat.one_le_pow A (Nat.log 2 t) (by omega)]
  exact Bridges.secure_of_cca cca (Nat.two_pow_pos _) (le_trans (by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos level))

end NearLinearGoldreich
