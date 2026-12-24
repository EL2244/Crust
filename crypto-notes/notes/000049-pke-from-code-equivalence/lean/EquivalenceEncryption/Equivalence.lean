import EquivalenceEncryption.Security
import EquivalenceEncryption.Security.DecryptingWithASolver
import EquivalenceEncryption.Security.RunningTheTests

/-! # Security and hardness are equivalent (Theorem 9.6)

The proof is the same for the four meanings of "efficient". All that it asks of a kind of computer is in `Computers`. -/

noncomputable section
namespace EquivalenceEncryption
open Complexity Cryptography Shared Filter Real
variable {𝓜 : Model} {G : Symmetry} {p : ℕ → OddPrime} {E : Schemes p}

/-- **An attacker gives a solver.** Run the reduction with `ε = k⁻ᶜ`. At every large length where the attacker's advantage exceeds
`ε`, the solver succeeds with probability about `ε / 4`, and hardness allows that only finitely often. -/
theorem Hard.secure (hard : Hard 𝓜 G p) (hG : G ≠ .monomial) (hp : LargePrimes p) (hE : IsImplementation G E) : Secure 𝓜 E := by
  intro A hA
  rw [hE.negligible_iff hp hA, negligible_def]
  intro c
  let ε (k : ℕ) : ℚ := 1 / (k ^ c : ℕ)
  let q (k : ℕ) : ℕ := 32 * (4 * (4 * k) ^ 2) * (k ^ c) ^ 2
  obtain ⟨solver, efficient, close⟩ := hA.exists_solver hp (ε := ε) (q := q) (by polytime) (by polytime)
  have rare := ((hard solver efficient).add (Negligible.inv_two_pow.add .inv_two_pow)).poly_mul (.const 8)
  filter_upwards [rare.abs_le_inv_pow c, hp.four_le_entryBound, eventually_ge_atTop (2 ^ 9)] with k rare wide long
  have k_pos : 0 < k := by omega
  have hε : (ε k : ℝ) = 1 / k ^ c := by simp [ε]
  have many : 32 * log (4 * (4 * k : ℕ) ^ 2) / ε k ^ 2 ≤ q k := by
    rw [hε, one_div_pow, div_div_eq_mul_div, div_one]
    push_cast [q]
    gcongr
    exact log_le_self (by positivity)
  refine (abs_abs _).trans_le (not_lt.1 fun advantage => ?_)
  have often := le_success_solveFromTests hG (dvd_mul_right 4 k) (by omega) wide (entryBound_le _ _) (entryBound_spec (by omega))
    (A k) (ε k) (q k) (by positivity) (hε.trans_le advantage.le) many
  have precise := success_le_add G fun I => (close k I).symm
  have tiny : (1 / 2 ^ (4 * k) : ℝ) ≤ 1 / 2 ^ k := by gcongr; exacts [one_le_two, by omega]
  have ε_pos : (0 : ℝ) < 1 / k ^ c := by positivity
  push_cast at rare
  linarith [le_of_abs_le rare]

/-- **A solver gives an attacker,** because any solution decrypts. -/
theorem Secure.hard (secure : Secure 𝓜 E) (hG : G ≠ .monomial) (hp : LargePrimes p) (hE : IsImplementation G E) : Hard 𝓜 G p := by
  intro solver efficient
  have attacker := efficient.hasAttacker_decryptWith G hp.computable hE.efficient
  have negligible := (hE.negligible_iff hp attacker).1 (secure _ attacker)
  refine (negligible.add ((Negligible.exp_neg_rpow one_pos).poly_mul (.const 2))).of_le ?_
  filter_upwards [hE.follows, hp.four_le_entryBound] with k follows wide
  rw [abs_of_nonneg (success_nonneg ..)]
  have decrypts := follows.success_le_advantage hG (dvd_mul_right 4 k) wide (two_mul_entryBound_lt _ _) (solver k)
  refine (sub_le_iff_le_add.1 decrypts).trans (add_le_add le_rfl ?_)
  rw [rpow_one, Nat.cast_ofNat]
  gcongr
  omega

theorem every_implementation_works : EveryImplementationWorks := fun _ _ hG hp _ hE =>
  ⟨hE.correct hG hp, fun _ => ⟨fun secure => secure.hard hG hp hE, fun hard => hard.secure hG hp hE⟩⟩

end EquivalenceEncryption
