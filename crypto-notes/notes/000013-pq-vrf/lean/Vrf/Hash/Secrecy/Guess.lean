import Vrf.Hash.Secrecy.Proof.Guess
import Vrf.Hash.Secrecy.Proof.Table
import Vrf.Hash.Secrecy.Proof.Erases
/-! # Guesses at unexposed outputs: the theorems -/
namespace Vrf.Hash.Secrecy
open Common Vrf.Hash.Delay
theorem guessed : Guessed := by
  refine ⟨fun _ _ e s n δ => ⟨fun corrupt h => ?_, fun h => ?_⟩, fun _ _ e h n corrupt hh hn => ⟨?_, ?_⟩⟩
  · have := s.hL.1
    have l : (n * (2 ^ s.h * s.L) : ℕ) / 2 ^ 256 ≤ δ := by push_cast; rwa [← mul_assoc]
    have := family_ok (e := e) (n := n) oneSeed_sound (M := 2 ^ s.h * (s.L + 2) + 1) (by simp [add_comm]) (le_trans (by
      gcongr; exact Nat.succ_le_of_lt (by positivity)) l) l
    push_cast at this
    exact unguessed_of (chainLayout e s n corrupt) this (chain_fits corrupt)
  · have := s.hL.1
    have l : (n * (2 ^ s.h * (s.L + 1)) : ℕ) / 2 ^ 256 ≤ δ := by push_cast; rwa [← mul_assoc]
    have := family_ok (e := e) (n := n) Forward.sound (M := 2 ^ s.h * (s.L + 4)) (by simp [pow_succ]; exact le_of_eq (by ring))
      (le_trans (by gcongr; rw [Fintype.card_fin, pow_succ]; gcongr; omega) l) (le_trans (by gcongr; omega) l)
    push_cast at this
    exact unguessed_of (Forward.layout s e n) this Forward.fits
  · exact unguessed_of (Table.layout e h n corrupt) (Table.ok_of hh Table.rare_strict ⟨by positivity, fun S w x =>
      le_trans (pr_mono _ fun _ a => ⟨a.1, by simpa only [Table.salt_key, Table.family, if_true] using a.1.2, a.2.2⟩)
        ((Table.hidden hh hn).2 S w x)⟩) (Table.fits corrupt)
  · exact unguessedOn_of (Table.layout e h n corrupt false) (δ₀ := 1) Apart
      (Table.ok_of hh Table.rare_loose ⟨zero_le_one, fun _ _ _ => pr_le_of_mean zero_le_one (by simpa using mean_ind_le_one ..)⟩)
      (Table.hidden hh hn) (Table.fits corrupt)
theorem guessPage : GuessPage := by
  have sq {n V : ℝ} (c : ℝ) (a : 0 ≤ n) (b : n ≤ 2 ^ 40) (a' : 0 ≤ V) (b' : V ≤ c) : (n * V) ^ 2 ≤ (2 ^ 40 * c) ^ 2 := by gcongr
  refine ⟨fun X Msg e s n c hs hn => ?_, fun X Msg e h n c hh hn => ?_, fun Q hQ => by nlinarith⟩ <;>
    have b : (n : ℝ) ≤ 2 ^ 40 := (by exact_mod_cast hn) <;> have a : (0 : ℝ) ≤ n := n.cast_nonneg
  · have l : (2 : ℝ) ^ s.h * s.L ≤ 2 ^ 20 := by exact_mod_cast hs
    have l' : (2 : ℝ) ^ s.h ≤ 2 ^ 20 := by exact_mod_cast (Nat.le_mul_of_pos_right _ s.hL.1).trans hs
    have d : (n : ℝ) * (2 ^ s.h * (s.L + 1)) ≤ 2 ^ 40 * 2 ^ 21 := mul_le_mul b (by linarith) (by positivity) (by positivity)
    have : (0 : ℝ) ≤ n * 2 ^ s.h := by positivity
    have g := guessed.1 X Msg e s n (1 / 2 ^ 128)
    refine ⟨oneGuess_of (g.1 c (by linarith)) ?_, oneGuess_of (g.2 (by linarith)) ?_⟩
    · have := sq (3 * 2 ^ 20 + 1) a b (V := 2 ^ s.h * (s.L + 2) + 1) (by positivity) (by linarith)
      rw [pow_succ 2 256]; linarith
    · have := sq (5 * 2 ^ 20) a b (V := 2 ^ s.h * (s.L + 4)) (by positivity) (by linarith)
      rw [pow_succ 2 256]; linarith
  · have l : (2 : ℝ) ^ h ≤ 2 ^ 20 := by gcongr; norm_num
    have := sq (3 * 2 ^ 20 + 2) a b (V := 3 * 2 ^ h + 2) (by positivity) (by linarith)
    have : (n : ℝ) ^ 2 * 2 ^ h ≤ (2 ^ 40) ^ 2 * 2 ^ 20 := by gcongr
    have g := guessed.2 X Msg e h n c (by omega) (hn.trans (by norm_num))
    refine ⟨oneGuess_of g.1 ?_, oneGuess_of g.2 ?_⟩ <;> rw [pow_succ 2 256] <;> linarith
theorem guesses : Guessed ∧ GuessPage := ⟨guessed, guessPage⟩
end Vrf.Hash.Secrecy
