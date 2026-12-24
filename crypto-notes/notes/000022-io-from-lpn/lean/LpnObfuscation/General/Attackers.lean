import LpnObfuscation.General.Assembly
import LpnObfuscation.Quantum.ChoosingGates
import LpnObfuscation.Quantum.FixingAnswers
import LpnObfuscation.ThreeXors.Theorems
import ThreeXors.Quantum.ExtraGates.ComparisonWithOrdinaryCircuits

/-! # Extra gates stand in for the attackers (Section 12)

All our reductions, and those of Three XORs, hold against circuits with any extra gates (Step 1). For classical attackers no extra
gates are needed. For quantum attackers we choose gates against which LPN stays hard (Steps 2 and 3), and from which security
carries back (Step 4). -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

theorem covers_classical : Covers noGates .classical 3 where
  indist _ _ _ h := indistWith_noGates.1 (h.mono (two_pow_le (by omega)) (inv_two_pow_le (by omega)))
  cca {E L} pos secure _ := by
    have ordinary : E.CCA (2 ^ (3 * L)) :=
      ⟨secure.1, fun σ M A hM hA => secure.2 σ M A (ExtraGates.oracle_of_plain _ hM) (ExtraGates.oracle_of_plain _ hA)⟩
    have room : 3 * 2 ^ L ≤ 2 ^ (3 * L) := le_trans (by rw [pow_add]; omega) (two_pow_le (a := L + 2) (by omega))
    exact Attackers.CCA.mono (V := .classical) (Bridges.cca_of_cca ordinary room) le_rfl
      (by push_cast; exact inv_two_pow_le (by omega))

/-- The absolute constant that fixes the shape of the construction. -/
def κ : ℕ := Quoted.construction.choose

/-- For each kind of attackers there is a set of extra gates that is weak enough for LPN to stay hard, and strong enough for
the construction to resist the attackers. -/
theorem Attackers.exists_gates (V : Attackers) (rates : ℕ → Set ℝ) :
    ∃ G c₀ loss c, Construction V G κ c₀ loss ∧ ∀ x q L,
      (∃ μ ∈ rates x, V.LpnHard (2 ^ x) (2 ^ q) μ (c * (x + q + L + 1))) →
        ∃ μ ∈ rates x, LpnHardWith G (2 ^ x) (2 ^ q) μ L := by
  obtain ⟨G, c, c', covers, stays⟩ : ∃ G c c', Covers G V c' ∧ ∀ x q L,
      (∃ μ ∈ rates x, V.LpnHard (2 ^ x) (2 ^ q) μ (c * (x + q + L + 1))) →
        ∃ μ ∈ rates x, LpnHardWith G (2 ^ x) (2 ^ q) μ L := by
    cases V with
    | classical =>
      exact ⟨noGates, 1, 3, covers_classical, fun x q L ⟨μ, allowed, hard⟩ =>
        ⟨μ, allowed, indistWith_noGates.2 (hard.mono (L' := L) le_rfl (by omega))⟩⟩
    | quantum gates finite advice =>
      obtain ⟨G, c, simulates, stays⟩ := exists_gates_for_quantum finite advice rates
      obtain ⟨c', covers⟩ := covers_of_simulates finite simulates
      exact ⟨G, c, c', covers, stays⟩
  obtain ⟨c₀, large, general⟩ := Quoted.construction.choose_spec G
  obtain ⟨loss, construction⟩ := covers.construction large general
  exact ⟨G, c₀, loss, c, construction, stays⟩

end LpnObfuscation
