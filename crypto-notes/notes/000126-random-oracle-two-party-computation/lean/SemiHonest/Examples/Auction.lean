import SemiHonest.Decomposable.SmallTables
import SemiHonest.Examples.Counting

/-!
# The oracle does not save the bidders from counting (Example 8.19)

Suppose that there were a protocol with the oracle. Then for some polynomial `R`, every small part of the table would have a
perfectly private protocol with `R` messages. But the auction on the first `R + 2` prices is such a part, and it needs more.
-/

namespace SemiHonest
open Cryptography Shared

theorem Auction.not_computes (P : ∀ n, Protocol (Fin (2 ^ n)) (Fin (2 ^ n)) ℕ ℕ) :
    ¬ComputesPrivately P (fun _ => .univ) (fun _ => auction) fun _ => auction := fun h => by
  have long : Long fun n => Fin (2 ^ n) :=
    ⟨fun n => ⟨inferInstance, ⟨0, n.two_pow_pos⟩⟩, PolyBounded.id.mono fun n => by rw [Nat.card_fin, Nat.log_pow (by decide)]⟩
  obtain ⟨R, poly, perfect⟩ := h.perfect_on_small long long
  have prices := poly.add (.const 2)
  obtain ⟨n, perfect, room⟩ :=
    ((perfect _ (prices.mul prices)).and ((Negligible.inv_two_pow.poly_mul prices).abs_le_inv_pow 0)).exists
  have le : R n + 2 ≤ 2 ^ n := by
    simp only [pow_zero, div_one, mul_one_div] at room
    exact_mod_cast (div_le_one (by positivity)).1 ((le_abs_self _).trans room)
  obtain ⟨Q, perfect, few⟩ := perfect _ _ (Fin.castLE le) (Fin.castLE le) (by simp)
  have many := Auction.le_messages (P := Q) perfect
  omega

theorem auction_impossible : AuctionImpossible :=
  ⟨fun ⟨P, h⟩ => Auction.not_computes P h, fun ⟨P, performs⟩ => Auction.not_computes P (.of_performs performs)⟩

end SemiHonest
