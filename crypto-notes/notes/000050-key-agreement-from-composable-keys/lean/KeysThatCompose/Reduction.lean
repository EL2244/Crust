import KeysThatCompose.Background.Levels
import KeysThatCompose.Background.PublicInput
import KeysThatCompose.Reduction.Observer
import KeysThatCompose.Reduction.Twins

/-!
# Whoever sees the marks can find the key (Sections 4 and 10)

If the cipher resists key recovery from `161 n` known plaintexts, then marks change enough blocks, and no small circuit
sees them on all but a fraction `1 / n³` of the tuples. Each half is proved by an attack.

* If marks rarely change a block, then the blocks are so symmetric that the key is easy to find (`Twins`).
* If Eve reads a bit that is committed under the marks, then she notices when `n - 3` marks are left out (`Observer`).
  1. One pass over the coordinates finds distinguishers for `n` single marks (`Scan`).
  2. A swap of two letters reverses a mark, so these distinguishers nearly always notice a swap too (`Packing`).
  3. They therefore decide a game between any two letters. The plaintexts define a tournament, and the ciphertexts
     define the same tournament with its players renamed by the key (`Scores`).
  4. Eight random tournaments identify every letter (`Ties`, `EightTournaments`), which gives the key (`Solver`).

Both attacks make guesses, and use `n` spare plaintexts to check them (`Candidates`).

The paper starts from an Eve against many runs at once, and searches for an Eve against one run separately for each
tuple. Here the XOR lemma (see `Walk`) has already given one Eve who succeeds on nearly all tuples.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Reduction

variable {L : Level} [Robust L] {C : ∀ n, Cipher (Key n)} {μ : ∀ n, Law (C n).Block}

theorem Reduction.monotonic_resists (μ : ∀ n, Law (C n).Block) :
    Monotonic fun n S _ => ResistsKeyRecovery (Key n) (μ n) (161 * n) S :=
  fun _ _ _ _ _ h le _ A circ => h A (circ.mono le)

/-- **Marks change enough blocks** (Lemma 10.2). -/
theorem rarely_not_full (hC : Cipher.IsEfficient C) (invariant : ∀ n, Invariant (Key n) (μ n))
    (resists : L fun n S _ => ResistsKeyRecovery (Key n) (μ n) (161 * n) S) :
    L fun n _ ε => (((μ n).iid (Coordinate n)).pr fun w => ¬Full w) ≤ ε := by
  have action := hC.paction PTime.self
  have space := hC.pspace PTime.self
  obtain ⟨size, bound, circ⟩ : PCirc enc fun n => solver (X := (C n).Block) (n := n) (twinCandidates n) :=
    .of_ptime (ptime_solver (candidates := fun n => twinCandidates n) action PTime.self (by ptime))
  have small : L fun n _ ε => Real.exp (-(n / 10)) ≤ ε := Robust.of_le_exp 10 (by norm_num) (by simp)
  refine Robust.of_reduces (Robust.and resists small (monotonic_resists μ) (monotonic_le _))
    (.intro_poly ((monotonic_resists μ).and (monotonic_le _)) (monotonic_le _) (polyBounded_of_pbound bound) 1 ?_)
  filter_upwards [shortlist_suffices 2, eventually_ge_atTop 60] with n solves large S _ fits ⟨resists, small⟩
  rw [pow_one] at resists small
  obtain shortlist | full := shortlist_or_full (invariant n) large
  · linarith [solves _ _ _ shortlist, resists _ ((circ n).mono fits)]
  · exact full.trans small

/-- **The marks are hidden on a noticeable fraction of the tuples,** and so is a bit that is committed under them. -/
theorem sometimesHides_of_resists {Y : ℕ → Type} [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
    {commit : ∀ n, Tuple n (C n).Block → Shown n (C n).Block → F2 → Law (Y n)}
    (hC : Cipher.IsEfficient C) (invariant : ∀ n, Invariant (Key n) (μ n))
    (resists : L fun n S _ => ResistsKeyRecovery (Key n) (μ n) (161 * n) S)
    (efficient : PApprox (ext enc fun n => Tuple n (C n).Block × Shown n (C n).Block × F2)
      fun p => commit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (commits : ∀ᶠ n in atTop, CommitsUnderMarks (commit n)) (hY : PSpace enc Y := by ptime) :
    L fun n => SometimesHides ((μ n).iid (Coordinate n)) (fun w => commit n w (markedOutside w ∅))
      (1 / (n ^ 3 : ℕ)) := by
  obtain ⟨c, recovers⟩ := eavesdropper_recovers_keys hC invariant hY efficient
  have full := rarely_not_full hC invariant resists
  refine Robust.of_reduces (Robust.and resists full (monotonic_resists μ) (monotonic_le _))
    (.intro ((monotonic_resists μ).and (monotonic_le _)) (fun _ _ _ _ _ => SometimesHides.mono) (c + 3) ?_)
  filter_upwards [recovers, commits, eventually_gt_atTop 0] with n recovers commits pos S le ⟨resists, full⟩ eve circ
  have powers {k : ℕ} (h : k ≤ c + 3) : S ^ k ≤ S ^ (c + 3) := Nat.pow_le_pow_right (by omega) h
  rw [← Nat.cast_pow] at full
  have cube : n ^ 3 ≤ S ^ (c + 3) := (Nat.pow_le_pow_left le 3).trans (powers (by omega))
  replace full := full.trans (one_div_natCast_le (Nat.pow_pos pos) cube)
  by_contra! reads
  exact recovers S le eve circ (usuallySees_success eve commits full reads.le)
    fun A circ => resists A (circ.mono (powers (by omega)))

end KeysThatCompose
