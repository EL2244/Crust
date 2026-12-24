import Vrf.Hash.Secrecy.Guess
/-! # Pins: the bounds on guesses, read from the theorem at any number of owners -/
noncomputable section
namespace Vrf.Hash.Secrecy.Witness
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
/-- For n ≤ 2^40 owners of 2^20 slots, with corruption or without: g guesses, and one guess at the page's figure. -/
def AnyOwners : Prop := ∀ (X Msg : Type) (e : Point Node Node Msg ↪ X) (f : Point Table.Key Half Msg ↪ X) (n : ℕ) c, n ≤ 2 ^ 40 →
  (∀ s : ChainTree.Shape, 2 ^ s.h * s.L = 2 ^ 20 → let C := chainSystem e s n c; let F := Forward.system s e n
    Unguessed C C.predicts (n / 2 ^ 236) ((n * (2 ^ s.h * (s.L + 2) + 1)) ^ 2 / 2 ^ 257) ∧ OneGuess C (C.predicts 1) (1 / 2 ^ 133) ∧
    Unguessed F F.predicts (n / 2 ^ 235) ((n * (2 ^ s.h * (s.L + 4))) ^ 2 / 2 ^ 257) ∧ OneGuess F (F.predicts 1) (1 / 2 ^ 132)) ∧
  ∀ h ≤ 20, let T := Table.system f h n c
    Unguessed T T.predicts (1 / 2 ^ 128) ((n * (3 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129) ∧
    Unguessed T (predictsOn T Apart) (1 / 2 ^ 128) (((n * (3 * 2 ^ h + 2)) ^ 2 + n ^ 2 * 2 ^ h) / 2 ^ 257) ∧
    OneGuess T (T.predicts 1) (1 / 2 ^ 133 + n ^ 2 / 2 ^ 129) ∧ OneGuess T (predictsOn T Apart 1) (1 / 2 ^ 133)
theorem anyOwners : AnyOwners := fun X Msg e f n c hn => by
  refine ⟨fun s hs => ?_, fun h hh => ?_⟩
  · have a : (2 : ℝ) ^ s.h * s.L = 2 ^ 20 := by exact_mod_cast hs
    have b : (2 : ℝ) ^ s.h ≤ 2 ^ 20 := by exact_mod_cast (Nat.le_mul_of_pos_right _ s.hL.1).trans hs.le
    have p : (0 : ℝ) ≤ n := n.cast_nonneg
    have o := guesses.2.1 X Msg e s n c hs.le hn
    refine ⟨(guesses.1.1 X Msg e s n _).1 c ?_, o.1, (guesses.1.1 X Msg e s n _).2 ?_, o.2⟩
    · rw [mul_assoc, a]; linarith
    · have : (n : ℝ) * 2 ^ s.h ≤ n * 2 ^ 20 := by gcongr
      rw [mul_add, mul_assoc, a]; linarith
  · have g := guesses.1.2 X Msg f h n c (by omega) (hn.trans (by norm_num))
    have o := guesses.2.2.1 X Msg f h n c hh hn
    exact ⟨g.1, g.2, o.1, o.2⟩
end Vrf.Hash.Secrecy.Witness
