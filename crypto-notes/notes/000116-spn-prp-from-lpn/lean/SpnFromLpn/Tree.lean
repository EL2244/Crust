import SpnFromLpn.Assumption
import SpnFromLpn.Tree.Level
import SpnFromLpn.Estimates

/-!
# A tree of decks (Section 8.2)

The circuit `tree K t d` shuffles the deck at its root by a pseudorandom function of all its other wires. The proof is an
induction on the height, and each level (`node_shufflesDeck`) goes as follows.

* The runs of the subtrees are replaced by runs that begin with a truly random shuffle (`nodeWord_indist`).
* The node then shuffles its deck by a table (`nodeWord_ideal`) with a random key for each row and a random input for each
  column (`nodeTable_close`).
* Each row is the weak PRF (`entry_weaklyPseudorandom`), so the table looks uniform (`grid_pseudorandom`).

We depart from the paper in three ways. The attacker sees whole tables, so no wreath product has to be simulated. The
shuffles of the weak PRF come from a gadget that reads both roots, in place of long runs of fixed shuffles and random cuts.
And we plant the secret by negating the left stream, which makes the Chernoff bound unnecessary.
-/

namespace SpnFromLpn
open Complexity Cryptography Decks Filter

/-- Theorem 7.1 at one level of the tree: from LPN if the vectors have full length, and unconditionally if not. -/
theorem Decks.weak_at_level : ∀ᶠ C : ℕ in atTop, ∀ {K t d S : ℕ} {η ε : ℝ}, Fits S K t d → addresses d ≤ S →
    η ≤ 1 / t ^ C → 1 / 2 ^ t ≤ ε → LPNHard K η (S ^ C) ε →
    WeaklyPseudorandom (shuffleAndCut cuts (dimension K t d) (t ^ cutsExponent)) (addresses d) S ((1 + 2 * S) * ε) := by
  obtain ⟨a, weak⟩ := cutsExponent_spec
  filter_upwards [eventually_le_pow fun t => 2 * (16 * t ^ cutsExponent),
    eventually_le_pow fun S => S * (16 * S ^ cutsExponent), eventually_le_pow fun S => S + S * (S * S) ^ a]
  intro C rate samples size K t d S η ε ⟨hK, ht, _, _, _⟩ few low precise hard
  obtain ⟨fromLPN, unconditional⟩ := weak t (dimension K t d) (addresses d) S ht (le_min hK (by omega))
  have decoding : 2 * addresses d / 2 ^ t ≤ 2 * S * ε := by rw [← mul_one_div]; gcongr
  obtain full | short : dimension K t d = K ∨ dimension K t d = _ := min_choice ..
  · refine Indist.mono (fromLPN η ε (low.trans ?_) ?_) le_rfl (by linarith)
    · have pos : 0 < 2 * (16 * t ^ cutsExponent) := by have := Nat.one_le_pow cutsExponent t (by omega); omega
      exact one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast rate t ht)
    · rw [full]
      exact Indist.mono (hard _ ((samples S (by omega)).trans' (by gcongr))) ((size S (by omega)).trans' (by gcongr)) le_rfl
  · exact Indist.mono (unconditional short.ge) le_rfl (by linarith)

/-- One level from LPN. We pay for each run of a subtree, and for the table of the node. -/
theorem Decks.tree_succ_shufflesDeck : ∀ᶠ C : ℕ in atTop, ∀ {K t d S : ℕ} {η ε δ : ℝ}, Fits S K t d → addresses d ≤ S →
    η ≤ 1 / t ^ C → 1 / 2 ^ t ≤ ε → LPNHard K η (S ^ C) ε → ShufflesDeck (tree K t d) S δ →
    ShufflesDeck (tree K t (d + 1)) S
      (2 * (calls (mixingTime * t) (t ^ cutsExponent) (dimension K t d) * δ + S ^ C * ε)) := by
  obtain ⟨a, level⟩ := node_shufflesDeck
  obtain ⟨b, weak⟩ := weak_at_level.exists
  -- `Y` bounds the sizes of the node, and an attacker on one row has `S + a Y⁴` gates.
  obtain ⟨Y, poly, above⟩ : ∃ Y, Shared.PolyBounded Y ∧ ∀ S, S < Y S ∧ S ^ cutsExponent ≤ Y S :=
    ⟨fun S => S + 1 + S ^ cutsExponent, by fun_prop, fun S => ⟨Nat.le_add_right .., Nat.le_add_left ..⟩⟩
  filter_upwards [eventually_ge_atTop b, eventually_le_pow fun S => (S + a * Y S ^ 4) ^ b,
    eventually_le_pow fun S => Y S ^ 3 + Y S * (1 + 2 * (S + a * Y S ^ 4))]
  intro C large size loss K t d S η ε δ fits few low precise hard subtree
  obtain ⟨larger, cuts⟩ := above S
  have rows := weak (S := S + a * Y S ^ 4) (fits.mono (by omega) le_rfl) (by omega)
    (low.trans (one_div_natCast_pow_le fits.two_le large)) precise (hard.mono (size S fits.two_le_size) le_rfl)
  rw [← card_addresses] at rows few
  refine Indist.mono (level (mixes_mixingTime t) (tree_keepsAddress K t d) (few.trans larger.le)
    ((Nat.pow_le_pow_left fits.precision_le _).trans cuts) (((min_le_left ..).trans fits.dimension_le).trans_lt larger)
    subtree rows) le_rfl ?_
  have mixing : Y S ^ 3 / 2 ^ t ≤ Y S ^ 3 * ε := by rw [← mul_one_div]; gcongr
  have total := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (loss S fits.two_le_size)) hard.nonneg
  push_cast at total ⊢
  linarith

/-- Suppose that a level adds `δ` to the total error of the runs of its subtrees, and doubles the sum. Then the tree has
an error of at most `4 ^ d δ` for each of its gates. -/
theorem Decks.shufflesDeck_of_levels {K t d S : ℕ} {δ : ℝ} (ht : 1 ≤ t) (leaf : ShufflesDeck (tree K t 0) S δ)
    (level : ∀ k < d, ∀ ε, ShufflesDeck (tree K t k) S ε →
      ShufflesDeck (tree K t (k + 1)) S (2 * (calls (mixingTime * t) (t ^ cutsExponent) (dimension K t k) * ε + δ))) :
    ShufflesDeck (tree K t d) S ((tree K t d).length * (4 ^ d * δ)) := by
  have nonneg : 0 ≤ δ := Indist.nonneg leaf
  have nonempty (k) : (1 : ℝ) ≤ (tree K t k).length := by exact_mod_cast tree_length_pos K ht k
  induction d with
  | zero => exact Indist.mono leaf le_rfl (by rw [pow_zero, one_mul]; exact le_mul_of_one_le_left nonneg (nonempty 0))
  | succ d ih =>
    refine Indist.mono (level d d.lt_succ_self _ (ih fun k lt => level k (by omega))) le_rfl ?_
    have gates := Nat.cast_le (α := ℝ).2 (calls_mul_length_le K t d)
    have grown : δ ≤ 4 ^ d * δ := le_mul_of_one_le_left nonneg (one_le_pow₀ (by norm_num))
    rw [Nat.cast_mul] at gates
    rw [pow_succ']
    linarith [mul_le_mul_of_nonneg_right gates (nonneg.trans grown),
      le_mul_of_one_le_left (nonneg.trans grown) (nonempty (d + 1))]

/-- **The tree shuffles its deck by a pseudorandom function of its address,** if LPN is hard in dimension `K`
(compare Lemma 8.14(c)). -/
theorem tree_shufflesDeck : ∃ C : ℕ, ∀ {K t d S : ℕ} {η ε : ℝ}, Fits S K t d → addresses d ≤ S →
    η ≤ 1 / t ^ C → LPNHard K η (S ^ C) ε → ShufflesDeck (tree K t d) S (S ^ C * (ε + 1 / 2 ^ t)) := by
  obtain ⟨C, level, pos⟩ := (tree_succ_shufflesDeck.and (eventually_gt_atTop 0)).exists
  refine ⟨C + 2, fun {K t d S η ε} fits few low hard => ?_⟩
  have two := fits.two_le_size
  have precise : 1 / 2 ^ t ≤ ε + 1 / 2 ^ t := le_add_of_nonneg_left hard.nonneg
  replace low := low.trans (one_div_natCast_pow_le fits.two_le (C.le_add_right 2))
  replace hard : LPNHard K η (S ^ C) (ε + 1 / 2 ^ t) :=
    hard.mono (Nat.pow_le_pow_right (by omega) (by omega)) (le_add_of_nonneg_right (by positivity))
  generalize ε + 1 / 2 ^ t = δ at *
  have nonneg := hard.nonneg
  have leaf : ShufflesDeck (tree K t 0) S (S ^ C * δ) := Indist.mono (leaf_shufflesDeck (mixes_mixingTime t) S) le_rfl <|
    mul_le_mul (by exact_mod_cast two.trans (Nat.le_self_pow pos.ne' S)) precise (by positivity) (by positivity)
  refine Indist.mono (shufflesDeck_of_levels (one_le_two.trans fits.two_le) leaf fun k lt _ =>
    level (fits.mono le_rfl lt.le) ((addresses_mono lt.le).trans few) low precise hard) le_rfl ?_
  have gates : ((tree K t d).length * 4 ^ d : ℝ) ≤ S * S := by exact_mod_cast Nat.mul_le_mul fits.length_le fits.four_pow_le
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right gates (by positivity)).trans_eq (by ring)

end SpnFromLpn
