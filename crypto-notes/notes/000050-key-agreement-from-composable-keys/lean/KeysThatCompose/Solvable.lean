import KeysThatCompose.Formulas
import KeysThatCompose.Pairs.Orbit
import KeysThatCompose.Solvable.Example
import KeysThatCompose.Solvable.RunningTime
import KeysThatCompose.Statements.Groups

/-!
# Five samples suffice for solvable groups (Corollary 7.4)

This is the paper's worked example of running a proof as a protocol. No protocol is described here. We write down a
derivation in the logic of cosets, check its two ends, and hand it to `running_a_proof`.

* `Tuples`: the public block consists of five plaintexts, on which the keys and the permutations of five places act.
* `Derivation`: if the keys hide two 5-cycles, then so do the derived subgroups, at a cost of three rounds each.
* `Ends`: a pseudorandom cipher appears to hide every permutation, and the trivial subgroup visibly does not.
* `RunningTime`: all this takes polynomial time.
* `Example`: the hypotheses on the groups can be met.
-/

namespace KeysThatCompose
open Complexity Cryptography Filter Shared Solvable

/-- A polynomial loss leaves room to compare blocks, and to triple an advantage. -/
theorem Solvable.exists_room {length : ℕ → ℕ} (h : PTime enc length) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ S ≥ n, 4 * length n < S ^ c ∧ 3 * (1 / (S ^ c : ℕ) : ℝ) ≤ 1 / S := by
  obtain ⟨c, short⟩ : ∃ c, ∀ᶠ n in atTop, 4 * length n + 3 ≤ n ^ c :=
    polyBounded_iff_eventually.1 (polyBounded_of_pbound (by ptime))
  refine ⟨c + 1, c.succ_pos, ?_⟩
  filter_upwards [short, eventually_gt_atTop 0] with n short pos S large
  have room : (4 * length n + 3) * S ≤ S ^ (c + 1) := Nat.mul_le_mul_right S (short.trans (Nat.pow_le_pow_left large c))
  have blocks := (Nat.le_mul_of_pos_right _ (by omega)).trans room
  have triple := one_div_natCast_le (by omega) ((Nat.mul_le_mul_right S (Nat.le_add_left 3 _)).trans room)
  rw [Nat.cast_mul, ← one_div_mul_one_div, Nat.cast_ofNat] at triple
  exact ⟨by omega, by linarith⟩

theorem five_samples : FiveSamples := by
  intro G _ _ _ d hG draw hd solvable C ν hC hν
  have group := hG.pgroup (papprox_keys draw)
  -- Run the derivation on five blocks. The last line is tested by comparing a tuple with the public one.
  obtain ⟨a, b, m, P, efficient, few, secure⟩ :=
    running_a_proof (fun n => G n × Key 5) (fun n => masks (G n)) (fun n => (C n).tuples 5) (fun n => fiveBlocks (ν n))
      (efficientGroups_prod group) (drawable_masks draw) (hC.tuples 5) (drawable_fiveBlocks draw hC hν)
      _ _ _ (polyTime_start group) (polyTime_derivation group hd.ptime) (fun n => derives_derivation (d n))
      (test := fun _ p => p.2 ≠ p.1) (by efficient)
  obtain ⟨c, pos, room⟩ := exists_room hC.length.ptime
  refine ⟨a, b, m, P, efficient, fun n => (few n).trans (by simp only [rounds_derivation]; omega),
    secure.of_reduction pos (room.mono fun n room S large hard => ?_)⟩
  -- The protocol is secure as long as the first line looks true and the last is visibly false.
  obtain ⟨blocks, error⟩ := room S large
  have first (s : Key 5) := Indist.mono (first_line_looks_true (hard.mono le_rfl fun _ => And.right) s)
    (Nat.le_self_pow pos.ne' S) error
  have last := last_line_is_refuted (solvable n) (cycles_move (d n)) blocks
    (hard.mono le_rfl fun _ => And.imp_left fun ⟨_, moved⟩ => Pairs.collision_le_half moved)
  exact ⟨⟨first _, first _⟩, last.trans error⟩

end KeysThatCompose
