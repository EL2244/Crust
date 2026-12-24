import ShannonKEM.Correctness.Exchange
/-!
# Trying every message wins the game

The search finds the real key whenever there is one. A uniform key is longer than the message, so it
is almost never the key of any message.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Classical Params Correctness
variable {P : Params} {δ δ' : ℝ} {h d : ℕ}

theorem search_wins (fits : Fits P) (rates : KeyRates P δ δ') (longer : P.m + 8 ≤ P.keyLength)
    (X : P.Implementation) (accepts : (P.attackerQueries h d).Oracles → Bits (P.Challenge 1) → ℝ)
    (searches : ∀ O pk ζ y, accepts O (pk ⧺ ζ ⧺ y) = if ∃ μ, X.encaps (O .hash) pk (saltOf (fun i =>
    y (0, .inl i)) ⧺ μ) = (fun i => y (0, .inl i), fun i => y (0, .inr i)) then 1 else 0) :
    99 / 100 ≤ X.advantage accepts := by
  have real : 1 - 1 / 2 ^ 8 ≤ X.game accepts true := by
    rw [Implementation.game, Law.ex_comm]
    refine Law.const_le_ex _ fun s₀ => ?_
    have rejection := rates.rejection.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (show 8 ≤ 384 by decide)))
    rw [Law.pr_not, sub_le_comm, Law.pr_eq, ← ex_keyVectors fits s₀
      fun e => if Slots.PassesOverlapTest P.overlap e then 1 else 0] at rejection
    refine rejection.trans (Law.ex_mono _ fun H => ?_)
    rw [keyGen_eq]
    split
    · refine Law.const_le_ex _ fun x => Law.const_le_ex _ fun random =>
        ((searches ..).trans (ite_eq_left ?_)).ge
      refine ⟨x 0 ∘ .inr, congrArg (X.encaps H _) (funext fun i => ?_)⟩
      cases i with
      | inl i => exact add_zero (x 0 (.inl i))
      | inr i => rfl
    · exact le_rfl
  have random : X.game accepts false ≤ 1 / 2 ^ 8 := by
    refine Law.ex_le_const _ fun H => Law.ex_le_const _ fun s₀ => ?_
    cases keyGen H s₀ with
    | none => exact (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 8)
    | some sk =>
      refine Law.ex_le_const _ fun x => (Law.ex_congr _ fun _ => searches ..).trans_le ?_
      rw [← Law.pr_eq]
      refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ P.keyLength) fun μ => ?_).trans ?_
      · refine (Law.pr_mono _ fun random same => funext fun s => ?_).trans_eq
          ((pr_unif_eq fun _ : Fin 1 => (X.encaps H (publicKey H sk)
          (saltOf (X.encaps H (publicKey H sk) (x 0)).1 ⧺ μ)).2).trans (by simp))
        obtain rfl := Fin.eq_zero s
        exact (congrArg Prod.snd same).symm
      · rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
          mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ one_le_two longer
  exact le_trans (by norm_num at real random; linarith) (le_abs_self _)

end ShannonKEM.KEM.Sanity
