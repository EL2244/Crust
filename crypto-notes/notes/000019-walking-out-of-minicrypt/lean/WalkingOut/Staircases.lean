import WalkingOut.Statements
import WalkingOut.Staircases.Hiding

/-!
# Walks on other staircases (Sections 9.1 and 9.2)

The walk on codes uses masks, a list of moves and a test for the bottom, and nothing else about codes. We remove the
codes in two layers.

1. *Signed cancellation* mentions no group. If every relay looks like a stop, the sum over the levels telescopes
   (`Behavior.telescoping`), and Eve is left with the difference between `a = 1` and `a = 0` at the top.
2. The walk on a hiding staircase meets its four conditions (`Staircases/Conditions` and `Staircases/Hiding`).
-/

namespace WalkingOut
open Complexity Cryptography
open scoped RightActions

/-- **Lemma 9.2 (signed cancellation).** This is the case of `Behavior.Cancels` in which Read never errs when `a = 1`,
and a relay is then exactly a stop. -/
theorem signed_cancellation : Statements.SignedCancellation := by
  intro V _ B L lam S δ ε₀ ε₁ steps reads read_one read_zero half sinks rises top
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' steps
  have conditions : B.Cancels noGates m S δ ε₀ ε₁ 0 :=
    { reads
      reliable := by simpa [Behavior.misread, read_one] using read_zero
      sinks := fun j => .of_eq (sinks (j + 1) (by omega) (by omega))
      rises := fun j => indistWith_noGates.2 (rises (j + 1) (by omega) (by omega))
      top := indistWith_noGates.2 top }
  exact ⟨B.error_le (conditions.reliable.trans half) m lam, by simpa using conditions.secure lam⟩

/-- The four conditions hold for a hiding staircase, with `ε₀ = L D ε` and `ε₁ = ε`. -/
theorem Staircase.Valid.cancels {G X : Type} [Group G] [Finite G] [MulAction Gᵐᵒᵖ X] [Bits X] {D m S T action : ℕ}
    {W : Staircase G X D (m + 1)} {ε : ℝ} (valid : W.Valid) (hides : W.Hiding T ε)
    (acting : ∀ g : G, HasCirc (fun y : X => y <• g) action) (room : S + (D + 1) * action ≤ T) :
    W.recipe.behavior.Cancels noGates m S W.δ ((m + 1 : ℕ) * (D * ε)) ε 0 where
  reads := W.recipe.readPlaysStop
  reliable := (W.read_is_reliable valid).le
  sinks j := .of_eq (W.relay_is_stop j)
  rises := relay_looks_like_stop hides acting (by linarith [(D * action).zero_le])
  top := top_hides_the_bit hides acting room

/-- **Theorem 9.3 (staircase).** -/
theorem staircase_theorem : Statements.StaircaseTheorem := by
  intro G X _ _ _ _ D L lam W steps valid
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' steps
  refine ⟨?traffic, ?error, fun S action test ε acting testing hides => ?advantage⟩
  case traffic =>
    simp only [bitsSent, len_fun, len_prod, len_unit, len_bool, Fintype.card_fin]
    ring
  case error =>
    rw [W.walk_eq]
    exact Behavior.error_le _ ((W.read_is_reliable valid).trans_le valid.rare) m lam
  case advantage =>
    set L := ((m + 1 : ℕ) : ℝ) with steps
    have secure : Secure (W.walk lam) S (4 * lam * totalWeight (m + 1) * ((L * D + 2 * L - 2) * ε + W.δ)) := by
      rw [W.walk_eq, ← secureWith_noGates, steps]
      exact ((valid.cancels (S := S) hides acting (by omega)).secure lam).mono le_rfl (le_of_eq (by push_cast; ring))
    refine ⟨secure, fun preserved => secure.mono le_rfl ?_⟩
    -- If masks preserve the test, then `δ ≤ ε`, and the bound simplifies.
    have rare : W.δ ≤ ε := Staircase.bottom_is_rare hides valid.rare testing (by omega) preserved
    have weight : totalWeight (m + 1) ≤ 4 * L := steps ▸ mod_cast Nat.sub_le (4 * (m + 1)) 3
    have nonneg : 0 ≤ ε := Indist.nonneg hides
    calc 4 * lam * totalWeight (m + 1) * ((L * D + 2 * L - 2) * ε + W.δ)
      _ ≤ 4 * lam * totalWeight (m + 1) * (L * (D + 2) * ε) := by gcongr; linarith
      _ ≤ 4 * lam * (4 * L) * (L * (D + 2) * ε) := by gcongr
      _ = 16 * lam * L ^ 2 * (D + 2) * ε := by ring

end WalkingOut
