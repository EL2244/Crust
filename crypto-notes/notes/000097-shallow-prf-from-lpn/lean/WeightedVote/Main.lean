import WeightedVote.Statements
import WeightedVote.Circuits.Keys
import WeightedVote.Vote.Asymptotics
import WeightedVote.Vote.Depth
import WeightedVote.Tree.Security
import WeightedVote.Tree.Depth
import WeightedVote.Limits.ChosenInputs
import WeightedVote.Limits.SmallLevels
import WeightedVote.Limits.ShortHash

/-!
# The main theorems

Each one joins a bound on the depth to a proof of security. Theorem 3.3 (`concrete_security`), on which they all rest, is
in `Vote.Hybrids`, and Lemma 3.4 (`blurring`) is in `Vote.Blurring`.
-/

namespace WeightedVote
open Complexity Cryptography Function

theorem ptime_levelSize (d : ℕ) : PTime enc (levelSize d) := by unfold levelSize; ptime

theorem ptime_levels (d : ℕ) : PTime enc (levels d) := PTime.self.addNat (.clog (.const 2) (ptime_levelSize d))

/-- **Theorem 3.5.** -/
theorem weak_function : WeakFunction := by
  refine fun d => ⟨explicitTC0_vote (ptime_levels d) (ptime_levelSize d),
    explicitNC1_vote (ptime_levels d) (ptime_levelSize d), fun η rate => ?_⟩
  simp only [List.forall_mem_cons]
  exact ⟨isWeakPRF_vote rate, isWeakPRF_vote rate, isWeakPRF_vote rate, nofun⟩

/-- **Corollary 3.6.** -/
theorem few_voters : FewVoters := by
  intro η nonneg half
  obtain ⟨c, secure⟩ := isWeakPRF_fewVoters nonneg half
  refine ⟨fewLevels c, fewLevelSize c, _, ?_, ?_, fun _ => few_voters_le c, ?_, secure⟩
  · exact PTime.polyTime (by unfold fewLevels fewLevelSize; ptime)
  · exact PTime.polyTime (by unfold fewLevelSize; ptime)
  · exact explicitAC0_winner (R := fun l => (l + 1) ^ 2 + (2 * c * ((l + 1) ^ 2 + 3) + 1))
      (T := fun l => 2 * c * ((l + 1) ^ 2 + 3) + 1) (by ptime) (by ptime)

/-- **Section 4.** -/
theorem weak_to_full : WeakToFull := fun _ _ hk weak =>
  have short := (hk.ptime.pbound.exists_le_poly (t := fun N => N) 0).imp fun _ => And.right
  ⟨explicitNC1_forest hk weak, isPRF_forest short (weak.hasCirc hk)⟩

/-- **Section 4.** The trees are built from the weighted vote. -/
theorem forest_of_votes : ForestOfVotes := by
  intro d
  have := ptime_levels d
  have := ptime_levelSize d
  obtain ⟨-, voteShallow, voteSecure⟩ := weak_function d
  obtain ⟨k, f, hk, weakShallow, isVote⟩ := voteShallow.exists_string_keys (by ptime)
  obtain ⟨forestShallow, forestSecure⟩ := weak_to_full k f hk weakShallow
  refine ⟨k, f, isVote, hk, forestShallow, fun η rate L level hard => forestSecure L level ?_⟩
  simpa only [IsWeakPRF, WeakPRF, isVote] using voteSecure η rate L (List.mem_append_left [_] level) hard

/-- **Corollary 4.1.** -/
theorem full_function : FullFunction := by
  intro d
  obtain ⟨k, f, -, hk, forestShallow, forestSecure⟩ := forest_of_votes d
  obtain ⟨k', F, hk', fullShallow, isForest⟩ := forestShallow.exists_string_keys (.idxPi (by ptime) (listed_treeKey hk))
  refine ⟨k', F, hk', fullShallow, fun η rate L level hard => ?_⟩
  have same (N) : PRF (F N) = PRF (forest f N) := by unfold PRF; rw [isForest]
  simpa only [IsPRF, same] using forestSecure η rate L level hard

/-- **Theorem 1.1.** -/
theorem main_theorem : MainTheorem := by
  intro d η rate hard
  obtain ⟨voteShallow, -, voteSecure⟩ := weak_function d
  obtain ⟨k, F, hk, fullShallow, fullSecure⟩ := full_function d
  exact ⟨⟨levels d, levelSize d, (ptime_levels d).polyTime, (ptime_levelSize d).polyTime, voteShallow,
    voteSecure η rate _ List.mem_cons_self hard⟩, k, F, hk, fullShallow, fullSecure η rate _ List.mem_cons_self hard⟩

end WeightedVote
