import SpnFromLpn.Belt
import SpnFromLpn.Feistel
import SpnFromLpn.Scales.Trees
import SpnFromLpn.Tree
import SpnFromLpn.Estimates
import Shared.Cryptography.Monotonic

/-!
# The cipher and its concrete security (Construction 9.13 and Theorem 9.15)

The trees make the round function, and the belt makes that into a bit permutation. The proof takes the same steps. By LPN one
tree shuffles its deck (`tree_shufflesDeck`), so the Feistel network is secure (`network_isStrong`), and so is the SPN that
runs it (`belt_runs_network`).

The circuit `tree K t d` has the height `d`, rests on LPN in dimension `K`, and is accurate to about `2 ^ (-t)`. It shuffles
a deck by a function of its address, which can take `addresses d` values. `ShufflesDeck` (in `Keyed/Tables`) says that this
function looks random. The `N`th cipher contains every tree with at most `N` gates (`Fits N K t d`).
-/

noncomputable section
namespace SpnFromLpn
open Cryptography

/-- The number of words in a block of the `N`th cipher. -/
def words (N : ℕ) : ℕ := boxes (roundFunction (trees N))

/-- **The bit permutation `L_N`.** -/
def wiring (N : ℕ) : Wiring (words N) := belt (roundFunction (trees N))

theorem lt_words (N : ℕ) : N < words N := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt' (by omega)

theorem registers_le_words (N : ℕ) : 8 * (roundFunction (trees N)).length + 1 ≤ words N :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem words_le_rounds {N R : ℕ} (h : (4 * words N) ^ 2 ≤ R) : words N ≤ R :=
  (Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_self_pow (by omega) _).trans h)

/-- **From one tree to the cipher.** If any of its trees shuffles a deck, then the cipher is secure, up to the chance that
two queries share an address in that tree. -/
theorem secure_of_tree : ∃ C : ℕ, ∀ {N K t d R s : ℕ} {ε : ℝ}, Fits N K t d → (4 * words N) ^ 2 ≤ R → R ≤ s →
    ShufflesDeck (tree K t d) ((s * addresses d) ^ C) ε →
    StrongPRP (spn toffoli (wiring N) R) s (s ^ C * (ε + 1 / addresses d)) := by
  obtain ⟨C, strong⟩ := network_isStrong
  refine ⟨4 * C, fun {N K t d R s ε} fits rounds large shuffles => ?_⟩
  -- The round function contains the tree, and the SPN runs a Feistel network on the round function.
  obtain ⟨e, mem⟩ := tree_mem_trees fits
  have nonempty := roundFunction_ne_nil N.succ_pos (List.ne_nil_of_mem mem)
  obtain ⟨steps, laps, short, secure⟩ := belt_runs_network nonempty (roundFunction_valid _) rounds large
  have block : words N ≤ s ^ 4 := (words_le_rounds rounds).trans (large.trans (Nat.le_self_pow (by omega) s))
  have table : (s ^ 4 * addresses d) ^ C ≤ (s * addresses d) ^ (4 * C) := by
    rw [pow_mul, mul_pow s]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)) C
  -- One good tree makes the network secure.
  have network := strong e (trees_keepAddress N) mem laps N.succ_pos ((lt_words N).trans_le block)
    (by have := List.length_pos_iff.2 nonempty; omega) ((registers_le_words N).trans block) short
    (Indist.mono shuffles table le_rfl)
  exact secure _ (by simpa only [addresses, pow_mul, Nat.cast_pow, Nat.cast_ofNat] using network)

/-- **From LPN to the cipher** (Theorem 9.15). The three terms of the bound are the advantage against LPN, the error of the
decoder and of the random walks, and the chance that two queries share an address. -/
theorem secure_of_lpn : ∃ C : ℕ, ∀ {N K t d R s : ℕ} {η ε : ℝ}, Fits N K t d → (4 * words N) ^ 2 ≤ R → R ≤ s →
    η ≤ 1 / t ^ C → LPNHard K η ((s * addresses d) ^ C) ε →
    StrongPRP (spn toffoli (wiring N) R) s ((s * addresses d) ^ C * (ε + 1 / 2 ^ t) + s ^ C / addresses d) := by
  obtain ⟨a, shuffles⟩ := tree_shufflesDeck
  obtain ⟨b, secure⟩ := secure_of_tree
  refine ⟨b + (b + 1) * a, fun {N K t d R s η ε} fits rounds large low hard => ?_⟩
  have hN : N < s := (lt_words N).trans_le ((words_le_rounds rounds).trans large)
  have hs : s ≤ s * addresses d := Nat.le_mul_of_pos_right s (addresses_pos d)
  have hd : addresses d ≤ s * addresses d := Nat.le_mul_of_pos_left _ (by omega)
  have power := Nat.le_self_pow (Nat.add_one_ne_zero b) (s * addresses d)
  have deck := shuffles (S := (s * addresses d) ^ (b + 1)) (fits.mono (by omega) le_rfl) (by omega)
    (low.trans (one_div_natCast_pow_le fits.two_le (by rw [Nat.add_one_mul]; omega)))
    (hard.mono (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)) le_rfl)
  refine (secure fits rounds large (Indist.mono deck (Nat.pow_le_pow_right (by omega) b.le_succ) le_rfl)).mono le_rfl ?_
  -- The losses of the two steps multiply.
  have hybrids : s ^ b * ((s * addresses d) ^ (b + 1)) ^ a ≤ (s * addresses d) ^ (b + (b + 1) * a) := by
    rw [← pow_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs b)
  have collisions : s ^ b ≤ s ^ (b + (b + 1) * a) := Nat.pow_le_pow_right (by omega) (by omega)
  have nonneg : 0 ≤ ε + 1 / 2 ^ t := add_nonneg hard.nonneg (by positivity)
  rw [mul_add, ← mul_assoc, mul_one_div]
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hybrids) nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast collisions) (Nat.cast_nonneg _))

end SpnFromLpn
