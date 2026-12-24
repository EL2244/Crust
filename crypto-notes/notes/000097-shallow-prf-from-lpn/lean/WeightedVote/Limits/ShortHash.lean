import Shared.Complexity.Math.Log2
import Shared.Cryptography.Levels
import Shared.Cryptography.Pseudorandom.Basic
import WeightedVote.Statements

/-!
# The full function is not sub-exponentially secure

It uses its input only through a linear hash of `h = N ^ o(1)` bits. So in a subspace of dimension `h + 1` some nonzero
shift never changes the output, as the end of Section 4 remarks. The values on that subspace then come in equal pairs, and
their XOR is 0. For a random function it is a coin.
-/

noncomputable section
namespace WeightedVote
open Complexity Cryptography Finset Filter

namespace ShortHash
variable {N h : ℕ} {H : Type} [AddCommGroup H] [Finite H]

/-- A function of a short linear hash has the sum 0 on a subspace that is larger than the range of the hash. -/
theorem sum_eq_zero (short : Nat.card H ≤ 2 ^ h) (hash : Str (h + 1) →+ H) (g : H → F2) : ∑ y, g (hash y) = 0 := by
  have := Fintype.ofFinite H
  obtain ⟨a, b, ne, collide⟩ := Fintype.exists_ne_map_eq_of_card_lt hash <| by
    simpa using short.trans_lt (Nat.pow_lt_pow_right one_lt_two h.lt_succ_self)
  refine sum_ninvolution (· + (a - b)) (fun y => ?_) (fun y _ => by simpa [sub_eq_zero] using ne) (fun _ => mem_univ _)
    fun y => LinearBits.add_add_cancel_right _ _
  rw [map_add, map_sub, collide, sub_self, add_zero]
  exact LinearBits.add_self _

/-- A function that reads its input through a linear hash of `h` bits is told from random by `2 ^ (h + 2)` gates. -/
theorem half_le_advantage {K : Type} [Finite K] [Nonempty K] (short : Nat.card H ≤ 2 ^ h) (room : h + 1 ≤ N)
    (hash : K → Str N →+ H) (g : K → H → F2) {ε : ℝ} (secure : PRF (fun k x => g k (hash k x)) (2 ^ (h + 2)) ε) :
    1 / 2 ≤ ε := by
  let pad : Str (h + 1) →+ Str N := Function.ExtendByZero.hom F2 (Fin.castLE room)
  have distinct : Function.Injective pad := Function.extend_injective (Fin.castLE_injective room) 0
  have values := secure.pseudorandom (S' := 2 ^ (h + 1)) distinct (by simp [pow_succ 2 (h + 1), Nat.mul_two])
  have xor : HasCirc (fun y : Str (h + 1) → F2 => ∑ i, y i) (2 ^ (h + 1)) :=
    (HasCirc.sum univ fun i _ => (IsProj.apply i).hasCirc (s := 0)).mono (by simp)
  have real (k : K) : ∑ y, g k (hash k (pad y)) = 0 := sum_eq_zero short ((hash k).comp pad) (g k)
  have ideal : (law fun y : Str (h + 1) → F2 => ∑ i, y i) = unif F2 :=
    law_of_surjective (.mk' (fun y : Str (h + 1) → F2 => ∑ i, y i) fun _ _ => sum_add_distrib) fun b =>
      ⟨Pi.single 0 b, by simp⟩
  have advantage := values _ xor
  rw [pr_eq_of_unif ideal] at advantage
  simpa [real] using advantage

/-- The hashes at all leaves of all trees. -/
abbrev Hashes (N : ℕ) : Type := ∀ j : Heights N, Str (j + 1) → Str (indexLength N)

/-- All that the full function reads of its input. -/
def allHashes {k : ℕ → ℕ} (key : ForestKey k N) : Str N →+ Hashes N :=
  .mk' (fun x j v i => x ⬝ᵥ (key j).1 v i) fun x y => by
    funext j v i
    exact add_dotProduct ..

/-- The hashes have `2 ^ O(√(lg N))` bits, which is less than any root of `N`. -/
theorem eventually_len_hashes_le (q : ℕ) : ∀ᶠ N in atTop, (len (Hashes N) + 2) ^ q ≤ N := by
  filter_upwards [eventually_ge_atTop (2 ^ ((6 * q + 1) * (6 * q + 1)))] with N large
  have nonzero : N ≠ 0 := ((Nat.two_pow_pos _).trans_le large).ne'
  obtain ⟨r, hr⟩ : ∃ r, (indexLength N).sqrt = r := ⟨_, rfl⟩
  have below : r * r ≤ N.log2 + 1 := hr ▸ Nat.sqrt_le _
  have above : indexLength N < (r + 1) * (r + 1) := hr ▸ Nat.lt_succ_sqrt _
  have tall : 6 * q + 1 ≤ r := hr ▸ Nat.le_sqrt.2 (Nat.le_succ_of_le ((Nat.le_log2 nonzero).2 large))
  have small : r < 2 ^ r := Nat.lt_two_pow_self
  have bits : len (Hashes N) ≤ 2 ^ (4 * r) :=
    calc _ = ∑ j : Heights N, 2 ^ (j.val + 1) * indexLength N := by rw [len_pi]; simp
      _ ≤ ∑ _j : Heights N, 2 ^ r * (2 ^ r * 2 ^ r) := sum_le_sum fun j _ =>
          Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (j.2.trans_eq hr)) (above.le.trans (Nat.mul_le_mul small small))
      _ = r * (2 ^ r * (2 ^ r * 2 ^ r)) := by simp [hr]
      _ ≤ 2 ^ r * (2 ^ r * (2 ^ r * 2 ^ r)) := Nat.mul_le_mul_right _ small.le
      _ = _ := by ring
  have exponent : (4 * r + 2) * q ≤ N.log2 := by
    have := Nat.mul_le_mul_left r tall
    have := Nat.mul_le_mul_right q (show 1 ≤ r by omega)
    linarith [show 1 ≤ r by omega]
  calc _ ≤ (2 ^ (4 * r + 2)) ^ q := Nat.pow_le_pow_left (by have := Nat.two_pow_pos (4 * r); rw [pow_add]; omega) q
    _ ≤ 2 ^ N.log2 := (pow_mul ..).symm.trans_le (Nat.pow_le_pow_right two_pos exponent)
    _ ≤ N := Nat.log2_self_le nonzero

end ShortHash

open ShortHash in
theorem forest_not_subexponential : ForestNotSubexponential := by
  intro k f secure
  obtain ⟨q, secure⟩ := (subexponentially_iff (by monotonic)).1 secure
  obtain ⟨N, secure, short, room⟩ := (secure.and ((eventually_len_hashes_le q).and (eventually_len_hashes_le 1))).exists
  have broken := half_le_advantage (h := len (Hashes N)) (Nat.card_eq_fintype_card.trans_le card_le_two_pow_len)
    (by rw [pow_one] at room; omega) (allHashes (k := k))
    (fun key u => ∑ j : Heights N, root (allPairs (f (dimension N (j + 1)))) (j + 1) (fun v => (key j).2 v (u j v)) 0 0)
    (secure _ short)
  have := broken.trans (one_div_natCast_le (S := 2 ^ 2) (by norm_num) (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)))
  norm_num at this

end WeightedVote
