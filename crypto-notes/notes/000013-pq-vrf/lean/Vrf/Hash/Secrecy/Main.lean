import Vrf.Hash.Secrecy.Proof.Table
import Vrf.Hash.Secrecy.Proof.Erases
import Vrf.Core.Proof.Delta
/-! # Pseudorandomness of the chain tree and the Merkle table: the theorems -/
namespace Vrf.Hash.Secrecy
open Vrf.Core.Proof
theorem chain : Chain := chain_of deltaHides
theorem merkle : Merkle := Table.merkle_of deltaHides
theorem salted : Salted := Table.salted_of deltaHides
theorem erases : Erases := Forward.erases_of deltaHides
theorem page : Page := by
  have sq {n V : ℝ} (c : ℝ) (a : 0 ≤ n) (b : n ≤ 2 ^ 40) (a' : 0 ≤ V) (b' : V ≤ c) : (n * V) ^ 2 ≤ (2 ^ 40 * c) ^ 2 := by gcongr
  refine ⟨fun X Msg e s n c hs hn => ?_, fun X Msg e h n c hh hn => ?_⟩ <;>
    have b : (n : ℝ) ≤ 2 ^ 40 := (by exact_mod_cast hn) <;> have a : (0 : ℝ) ≤ n := n.cast_nonneg
  · have l : (2 : ℝ) ^ s.h * s.L ≤ 2 ^ 20 := by exact_mod_cast hs
    have l' : (2 : ℝ) ^ s.h ≤ 2 ^ 20 := by exact_mod_cast (Nat.le_mul_of_pos_right _ s.hL.1).trans hs
    have d : (n : ℝ) * (2 ^ s.h * (s.L + 1)) ≤ 2 ^ 40 * 2 ^ 21 := mul_le_mul b (by linarith) (by positivity) (by positivity)
    have : (0 : ℝ) ≤ n * 2 ^ s.h := by positivity
    refine ⟨figures_of (chain X Msg e s n c _ (by linarith)).on ?_, figures_of (erases X Msg e s n _ (by linarith)).on ?_⟩
    · have := sq (3 * 2 ^ 20 + 1) a b (V := 2 ^ s.h * (s.L + 2) + 1) (by positivity) (by linarith)
      rw [pow_succ 2 256]; linarith
    · have := sq (5 * 2 ^ 20) a b (V := 2 ^ s.h * (s.L + 4)) (by positivity) (by linarith)
      rw [pow_succ 2 256]; linarith
  · have l : (2 : ℝ) ^ h ≤ 2 ^ 20 := by gcongr; norm_num
    have := sq (3 * 2 ^ 20 + 2) a b (V := 3 * 2 ^ h + 2) (by positivity) (by linarith)
    have : (n : ℝ) ^ 2 * 2 ^ h ≤ (2 ^ 40) ^ 2 * 2 ^ 20 := by gcongr
    refine ⟨figures_of (merkle X Msg e h n c (by omega) (hn.trans (by norm_num))).on ?_,
      figures_of (salted X Msg e h n c (by omega) (hn.trans (by norm_num))) ?_⟩ <;> rw [pow_succ 2 256] <;> linarith
theorem secrecy : Claim := ⟨chain, merkle, salted, erases, page, hands, Forward.hands⟩
end Vrf.Hash.Secrecy
