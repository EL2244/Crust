import Vrf.Math.Negacyclic.Proof.Window
import Vrf.Math.Negacyclic.Proof.Primes
/-! # The widths at the two primes -/
namespace Vrf.Math.Negacyclic
open Finset

theorem primes : Primes := ⟨by simpa [q1] using prime_q1, by simpa [q3] using prime_q3, by decide, by decide⟩
theorem sized {q Δ W : ℕ} (hq : q.Prime) (hW : W < 256) (h : (256 * ((q - 1) / Δ) ^ 2) ^ 256 < q ^ (2 * (256 - W + 1)))
    (h' : q ^ (2 * (256 - W)) ≤ (256 * ((q - 1) / Δ) ^ 2) ^ 256) : Sized q Δ W := by
  refine ⟨fun ι _ x l hx hs w hw => short 256 q (256 - W) w ι x l hq hx ?_ (by omega), h, fun κ hκ => ?_⟩
  · have : ∑ j, x l j ^ 2 ≤ (256 * ((q - 1) / Δ) ^ 2 : ℕ) :=
      (sum_le_card_nsmul _ _ _ fun j _ => (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hs j) 2)).trans_eq (by simp)
    exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) this 256).trans_lt (by exact_mod_cast h)
  · have := (Nat.pow_lt_pow_iff_right hq.one_lt).1 (h'.trans_lt hκ); omega
theorem widths : Widths :=
  ⟨sized primes.1 (by omega) (by decide +kernel) (by decide +kernel), sized primes.2.1 (by omega) (by decide +kernel) (by decide +kernel)⟩
end Vrf.Math.Negacyclic
