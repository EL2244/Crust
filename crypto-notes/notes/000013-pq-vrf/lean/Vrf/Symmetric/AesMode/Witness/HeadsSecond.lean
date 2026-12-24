import Vrf.Symmetric.AesMode.Witness.Controls
/-! # Both bounds, read at numbers -/
noncomputable section
namespace Vrf.Symmetric.AesMode.Witness
open Classical Common Vrf.Core Setting
set_option exponentiation.threshold 400

/-- At the page's sizes, 2^120 steps win with chance at most 1/100, and the bound with free parameters is at most 1/5 at 2^123 calls
of the ciphers, 2^123 guesses and listed keys, and 2^100 hashes and requests. -/
theorem bounds_read (C : Setting) (hX : Fintype.card C.X = 2 ^ 128) (hA : Fintype.card C.A = 2 ^ 192) (A : C.Sys.Player (List C.X)) :
    (∀ u h n g m, C.Budget A u h n g m → u + h + n + g + m ≤ 2 ^ 120 → C.Sys.chance C.world C.lists A ≤ 1 / 100) ∧
    (C.Budget A (2 ^ 123) (2 ^ 100) (2 ^ 100) (2 ^ 123) (2 ^ 123) → C.Sys.chance C.world C.lists A ≤ 1 / 5) := by
  refine ⟨fun u h n g m b s => (listing192 C A u h n g m _ b hX hA s le_rfl).trans (by norm_num), fun b => ?_⟩
  have := listing C A _ _ _ _ _ b (by rw [hX]; norm_num)
  rw [hX, hA] at this
  exact this.trans (by norm_num)
end Vrf.Symmetric.AesMode.Witness
