import SemiHonest.Vote.Simulators
import SemiHonest.Vote.Impossible
import Shared.Cryptography.Asymptotics
import Shared.LinearAlgebra.Growth

/-! # The oracle helps with the vote -/

namespace SemiHonest
open Cryptography Shared Filter

/-- The vote can be performed with the oracle. -/
theorem Vote.performs (S : ∀ κ, Vote.Scrambler κ) : Performs (fun κ => (S κ).protocol) vote :=
  ⟨⟨.const 3, (PolyBounded.const 4).mul .id, fun _ => 1, .const 1, fun κ => (S κ).one_query⟩, fun T poly =>
    ⟨_, Negligible.inv_two_pow.poly_mul (poly.add (.const 3)), fun κ =>
      Protocol.Secure.mono ⟨_, _, (S κ).simulatedBy (T κ)⟩ le_rfl (le_of_eq (by push_cast; ring))⟩⟩

theorem Vote.not_possible : ¬ PossibleWithoutOracle vote := by
  rintro ⟨P, δ, -, negligible, secure⟩
  have vanishes : Tendsto δ atTop (nhds 0) := by simpa using negligible 0
  obtain ⟨κ, small, large⟩ := ((vanishes.eventually_le_const (u := 1 / 128) (by norm_num)).and (eventually_ge_atTop 32)).exists
  exact vote_without_oracle κ large (P κ) (secure κ).1 ((secure κ).2.mono le_rfl small)

theorem Vote.long_of_card_le {X : ℕ → Type} [∀ κ, Fintype (X κ)] [∀ κ, Nonempty (X κ)]
    (h : ∀ κ, Fintype.card (X κ) ≤ 2 ^ (4 * κ + 2 * κ + 2)) : Long X :=
  ⟨fun _ => ⟨inferInstance, inferInstance⟩, (((PolyBounded.const 6).mul .id).add (.const 2)).mono fun κ => by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.log_mono_right (h κ)).trans (by rw [Nat.log_pow (by decide)]; omega)⟩

theorem sometimes : Sometimes := by
  refine ⟨Vote.long_of_card_le fun κ => ?_, Vote.long_of_card_le fun κ => ?_,
    ⟨_, Vote.performs fun κ => (Vote.exists_scrambler κ).some⟩, Vote.not_possible⟩
  all_goals
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, pow_add]
    nlinarith [Nat.two_pow_pos (2 * κ), Nat.two_pow_pos (4 * κ), (4 * κ).lt_two_pow_self]

end SemiHonest
