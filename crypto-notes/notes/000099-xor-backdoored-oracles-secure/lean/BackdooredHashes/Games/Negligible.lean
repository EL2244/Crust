import BackdooredHashes.Games.Composition
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Logb

/-!
# Negligible advantage from a simulator whose error is not negligible

Corollary 9.2. The error `ε` of the simulator is chosen after the attacker, well below the inverse polynomial that the
attacker's advantage is to stay under.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography Shared

namespace Games

/-- An inverse-polynomial error costs polynomially many queries. -/
theorem queryBound_le (q r : ℕ) : queryBound q (1 / r) ≤ ((q + r) ^ 6 * r ^ 4 : ℕ) := by
  have log_le : ⌈Real.logb 2 r⌉₊ ≤ r := Nat.ceil_le.2 (Real.logb_two_le_self r.cast_nonneg)
  rw [queryBound, one_div_one_div, one_div, inv_pow, div_inv_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left log_le q) 6)

/-- A bound on the game's evaluations of the hash function holds in every execution. -/
theorem evaluations_le {N m t : ℕ} {Message Reply Q R : Type} (hash : Table N m) (O : Q → R)
    (A : Attacker Message Reply Q R) {g : QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool}
    (h : g.CostsAtMost (fun query => if query.isLeft then 1 else 0) t) (s : A.State) :
    (play hash O A g s).evaluations ≤ t := by
  induction g generalizing s t with
  | ret won => exact t.zero_le
  | ask x k ih =>
    cases x
    · exact Nat.add_le_of_le_sub h.1 (ih _ (h.2 _) s)
    · exact ih _ (h.2 _) _

end Games

open Games in
/-- **Corollary 9.2.** -/
theorem security_transfers : SecurityTransfers := by
  intro N m t hm ht Message Reply G baseline evaluates secure A q hq receives
  refine negligible_def.2 fun c => ?_
  -- To bring the advantage below `1 / κ ^ c`, simulate with `ε = 1 / r κ`.
  obtain ⟨r, hr, large⟩ : ∃ r, PolyBounded r ∧ ∀ κ, 1 < r κ ∧ 60 * κ ^ c ≤ r κ :=
    ⟨fun κ => 60 * κ ^ c + 2, by fun_prop, by simp⟩
  have one_lt (κ) : (1 : ℝ) < r κ := Nat.one_lt_cast.2 (large κ).1
  have few (κ) : ∀ e ∈ (playBackdoored (G κ) (A κ)).support,
      e.evaluations * m κ + (e.queries.map Query.bits).sum ≤ t κ * m κ + q κ := fun e he => by
    obtain ⟨H, g, hg, s, -, rfl⟩ := mem_support_playBackdoored.1 he
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (evaluations_le _ _ _ (evaluates κ g hg) s)) (receives κ _ he)
  choose B queries close using fun κ => games_transfer (N κ) (m κ) _ (1 / r κ)
    (one_div_pos.2 (one_pos.trans (one_lt κ))) ((div_lt_one (one_pos.trans (one_lt κ))).2 (one_lt κ))
    _ _ (G κ) (A κ) (few κ)
  -- The attacker without backdoors makes polynomially many queries, so its advantage is negligible.
  have harmless := secure B (fun κ => (t κ * m κ + q κ + r κ) ^ 6 * r κ ^ 4) (by fun_prop) fun κ e he =>
    Nat.cast_le.1 ((queries κ e he).trans (queryBound_le _ _))
  filter_upwards [(harmless.poly_mul (.const 2)).abs_le_inv_pow c, Filter.eventually_gt_atTop 0] with κ small pos
  have error : 60 * (1 / (r κ : ℝ)) ≤ 1 / (κ : ℝ) ^ c := by
    rw [mul_one_div, div_le_div_iff₀ (one_pos.trans (one_lt κ)) (by positivity), one_mul]
    exact_mod_cast (large κ).2
  have twice := le_of_abs_le small
  push_cast at twice
  rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (by positivity) ?_
  linarith [(abs_le.1 (close κ)).1, le_max_right 0 (winning (playRandomOracle (G κ) (B κ)) - baseline κ)]

end BackdooredHashes
