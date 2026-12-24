import RandomWiring.Hardness
import RandomWiring.Hardness.BlockLengths
import RandomWiring.NetworkTheorem.Parameters
import RandomWiring.Scheme
import RandomWiring.Statements

/-!
# Public-key encryption from key recovery for an ordinary cipher

The argument, read backwards:

* If the public-key scheme is insecure, then there is a natural property or a solver for the hint problem (`Scheme`).
* Either algorithm notices a fault with a switch, without seeing the fault-free ciphertexts (`Algorithms`).
* Trees of S-boxes work the switch (`Trees`), and a cycle makes the fault cancel exactly if a guess for one inner word
  is right (`Comparison`, `Fault`).
* Almost every wiring has two such gadgets, one before full diffusion and one after it (`Wiring`, `GoodNetworks`).
* The words that they reveal determine the key (`Plaintexts`), so tampering with the constants finds it (`Recovery`).
* The constants are random, so the attacker only has to pretend that it has tampered (`ImaginaryFault`).

`Obstruction` and `Hardness` match up the sizes, and this file draws the conclusion.
-/

namespace RandomWiring
open Cryptography Filter

/-- **Theorem 9.6.** -/
theorem encryption_from_any_key_schedule : Statements.EncryptionFromAnyKeySchedule := by
  intro F _ a S M s ε C₀ adm s_pos s_lt ε_pos hard β one_le
  -- There are no natural properties, so the scheme is secure wherever the hint problem is hard.
  obtain ⟨_, tall⟩ := noTallPair adm s_pos s_lt ε_pos hard
  have noProperty : ¬NaturalPropertiesExist := no_natural_properties (by positivity) tall
  obtain ⟨γ, E, scheme⟩ := scheme_secure_unless_easy noProperty one_le
  -- The hint problem is not easy at two widely separated lengths, ...
  obtain ⟨_, short⟩ := noShortPair adm s_pos s_lt ε_pos hard
  obtain ⟨C, not_both⟩ := not_both_easy (by positivity) short noProperty γ
  -- ... and if `s > 1/2`, it is not easy at any large length.
  have never : ∀ᶠ y in atTop, 1 / 2 < s → ¬Easy γ y := eventually_imp_distrib_left.2 fun half_lt =>
    let ⟨_, single⟩ := noShortOne adm s_pos s_lt ε_pos hard half_lt
    not_easy (by positivity) single noProperty γ
  obtain ⟨y₀, hints⟩ := eventually_atTop.1 (not_both.and never)
  obtain ⟨t₀, scheme⟩ := eventually_atTop.1 scheme
  have log_large : Tendsto (fun t : ℕ => Real.logb 2 t) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  refine ⟨E, 2 * (C + 1), ?_⟩
  filter_upwards [eventually_ge_atTop t₀, log_large.eventually_gt_atTop 1,
    log_large.eventually (eventually_far_apart (C + 1)),
    log_large.eventually ((tendsto_rpow_atTop (y := 2 / 3) (by norm_num)).eventually_ge_atTop y₀)]
    with t t_large one_lt far_apart y_large
  obtain ⟨correct, easy⟩ := scheme t t_large
  refine ⟨correct, fun insecure t' far near => by_contra fun insecure' => ?_,
    fun half_lt => by_contra fun insecure => ?_⟩
  · have later : t ≤ t' := le_of_not_ge fun le =>
      (far.trans (Real.logb_natCast_le_logb_natCast one_le_two le)).not_gt (lt_self_pow₀ one_lt (by omega))
    obtain ⟨y, le_y, y_le, easy⟩ := easy insecure
    obtain ⟨y', le_y', y'_le, easy'⟩ := (scheme t' (t_large.trans later)).2 insecure'
    obtain ⟨far, near⟩ := far_apart _ y y' far near le_y y_le le_y' y'_le
    exact (hints y (Nat.cast_le.1 (y_large.trans le_y))).1 y' ((Nat.mul_le_mul_right _ C.le_succ).trans far)
      ((Nat.mul_le_mul_right _ C.le_succ).trans near) ⟨easy, easy'⟩
  · obtain ⟨y, le_y, -, easy⟩ := easy insecure
    exact (hints y (Nat.cast_le.1 (y_large.trans le_y))).2 half_lt easy

/-- **Theorem 1.1.** -/
theorem encryption_from_key_recovery : Statements.EncryptionFromKeyRecovery := by
  intro F _ a S M r C s adm rounds s_pos hard β
  have pos : 0 < min s (3 / 4) := lt_min s_pos (by norm_num)
  have lt_one : min s (3 / 4) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨E, C, scheme⟩ := encryption_from_any_key_schedule F a S M _ _ _ adm pos lt_one (by norm_num)
    (hard.someCipherIsHard adm.three_le rounds pos lt_one (min_le_left _ _)) (max β 1) (le_max_right _ _)
  have scheme := scheme.and (E.eventually_of_le (eventually_quasiPoly_le (le_max_left β 1)))
  refine ⟨E, scheme.mono fun t ⟨⟨correct, _⟩, weaken, _⟩ => weaken correct, frequently_atTop.2 fun t₀ => ?_,
    fun half_lt => scheme.mono fun t ⟨⟨_, _, secure⟩, _, weaken⟩ => weaken (secure (lt_min half_lt (by norm_num)))⟩
  -- A large `t` at which the scheme is not secure is followed by one at which it is.
  obtain ⟨t₁, scheme⟩ := eventually_atTop.1 scheme
  obtain ⟨t, large, t', large', far, near⟩ := exists_far_apart C (t₀ + t₁)
  by_cases secure : E.Secure t (quasiPoly (max β 1) t)
  · exact ⟨t, by omega, (scheme t (by omega)).2.2 secure⟩
  · exact ⟨t', by omega, (scheme t' (by omega)).2.2 ((scheme t (by omega)).1.2.1 secure t' far near)⟩

/-- **The headline.** Take `β = 2`, for which the attackers are larger than every polynomial. -/
theorem headline : Statements.Headline := by
  intro F _ a S M adm hard
  obtain ⟨E, correct, -, secure⟩ :=
    encryption_from_key_recovery F a S M _ 9 _ adm (eventually_enough_rounds F adm.three_le) (by norm_num) hard 2
  refine ⟨_, _, _, E.scheme, E.efficient, fun c => ?_⟩
  filter_upwards [correct, secure (by norm_num), E.eventually_of_le (eventually_pow_le_quasiPoly c)]
    with t correct secure weaken
  exact ⟨weaken.1 correct, weaken.2 secure⟩

end RandomWiring
