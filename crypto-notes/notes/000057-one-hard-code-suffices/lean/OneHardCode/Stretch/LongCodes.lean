import OneHardCode.Stretch.Links
import OneHardCode.Stretch.Chain
import Shared.LinearAlgebra.GrowthTactic

/-!
# Long codes with few errors: the parameters of the chain

With `L = log s`, the chain has `O(L³)` links, and each adds `γ = s / L³` index bits. (The paper has `L²` in both places.) A link
has `2 ^ (γ log² L / L)` errors, roughly, so the whole chain has `2 ^ O(s log² L / L)`. Its length is `2 ^ O(s)`.
-/

noncomputable section
namespace OneHardCode.Stretch
open Complexity Cryptography Fintype Filter

local notation "lg" => Nat.log 2

/-- The number of index bits that a link adds. -/
def linkBits (s : ℕ) : ℕ := s / lg s ^ 3

/-- The number of index bits of the first secret matrix, which is not hidden by any link. -/
def startBits (s : ℕ) : ℕ := 3 * linkBits s * lg (3 * linkBits s) ^ 2

/-- The chain reaches `As` index bits, and all its links are in the range of `link_pads`. -/
theorem chain_sizes (A : ℕ) : ∀ᶠ s : ℕ in atTop, 3 ≤ linkBits s ∧ 3 * linkBits s ≤ startBits s ∧
    s ≤ 2 * (lg s ^ 3 * linkBits s) ∧ 2 * startBits s + 3 * (A * lg s ^ 3) ≤ s ∧
    (A + 1) * s ≤ 3 * linkBits s * lg (3 * linkBits s) ^ 4 := by
  unfold startBits linkBits; growth

/-- The errors of the first matrix and of all the links are few. -/
theorem chain_errors (A : ℕ) : ∀ᶠ s : ℕ in atTop,
    startBits s + startBits s + A * lg s ^ 3 * (errorBits (3 * linkBits s) + 1 + 2) ≤ s / (lg s).sqrt := by
  unfold startBits linkBits errorBits; growth

/-- The security of a link outweighs the loss along the chain. -/
theorem chain_security (A A' c : ℕ) : ∀ᶠ s : ℕ in atTop,
    (A' * s + 1) * 20 * (A * lg s ^ 3) + c * s + 1 ≤ 3 * linkBits s * lg (3 * linkBits s) ^ 7 := by
  unfold linkBits; growth

theorem linkBits_grows : Tendsto linkBits atTop atTop := by unfold linkBits; growth

/-- The removal of the noise fails too rarely to matter. -/
theorem failure_rare : ∀ᶠ γ : ℕ in atTop, 3 * γ * lg (3 * γ) ^ 7 ≤ 2 ^ γ := by growth

/-- **Long codes with few errors** (Lemma 16.9), for any polynomial number of checks. -/
theorem RankPads.longCodes {C : ℕ} (pads : RankPads) (code : MaskFamily C) : LongCodes := by
  obtain ⟨K, pads⟩ := link_pads code pads
  intro A
  obtain ⟨A', total⟩ : ∃ A', A' = 3 * K * A + A + 1 := ⟨_, rfl⟩
  refine ⟨A', .of_forall fun c => ?_⟩
  have grows : Tendsto (fun s : ℕ => 3 * linkBits s) atTop atTop := by unfold linkBits; growth
  filter_upwards [grows.eventually pads, chain_sizes A, chain_errors A, chain_security A A' c,
    linkBits_grows.eventually failure_rare] with s pads ⟨three, first, enough, start, range⟩ errors loss rare
  have notMore : A * (lg s ^ 3 * linkBits s) ≤ A * s := Nat.mul_le_mul_left A (Nat.mul_div_le s _)
  have side : startBits s + A * lg s ^ 3 * linkBits s + linkBits s ≤ (A + 1) * s := by
    rw [mul_assoc, add_mul]; omega
  have length : startBits s + startBits s + A * lg s ^ 3 * (K * (3 * linkBits s) + 1 + 2) ≤ A' * s := by
    rw [total]; linarith only [Nat.mul_le_mul_left K notMore, start, (A * s).zero_le]
  have chain := SparseCode.chain (b := .ofBits (A' * s) ((A' * s + 1) * 20 * (A * lg s ^ 3) + c * s)) three first
    ((add_le_add (one_div_pow_le_one_div_pow_of_le one_le_two (loss.trans rare))
      (one_div_pow_le_one_div_pow_of_le one_le_two loss)).trans_eq (by
        rw [Budget.ofBits, pow_succ (2 : ℝ), ← div_div, add_halves])) (A * lg s ^ 3)
    (fun l lower upper => pads l lower (by omega))
    (Budget.pow_le (side.trans (Nat.mul_le_mul_right s (by omega)))) (Budget.pow_le length)
  have checks : dim (Str (2 ^ (A * s))) ≤ dim (Square (startBits s + A * lg s ^ 3 * linkBits s)) := by
    simp only [dim_fun, dim_F2, dim_matrix, card_fin, mul_one, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by linarith only [Nat.mul_le_mul_left A enough, (startBits s).zero_le])
  have long : SparseCode (Str (2 ^ (A * s))) (2 ^ (A' * s)) (few s) _ :=
    chain.weaken checks (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos length) (Nat.pow_le_pow_right two_pos errors)
  refine Hides.mono (Hides.map long id (fun G => (G, 0)) fun x G sum => ?_) (Budget.after_le le_rfl)
  simpa only [zero_add, SumOf, id] using sum

end OneHardCode.Stretch
