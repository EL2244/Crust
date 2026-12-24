import KeysThatCompose.Background.Protocols
import KeysThatCompose.Derivations
import KeysThatCompose.FirstLine
import KeysThatCompose.Statements

/-!
# The main theorem

Bob publishes a tuple of random plaintexts, and a *mark* encrypts one of them under a 3-cycle (`Marks`).

1. `Counting`: a derivation leads from "a key hides `n - 3` of the marks" to "some mark is hidden without a key", which
   is visibly false.
2. `Derivations`, on top of `Walk`: the parties run that derivation, one line per round, and agree on a key unless Eve
   can read the first line.
3. `FirstLine`: to read the first line is to see the marks.
4. `Reduction`: whoever sees the marks can find the key.
-/

namespace KeysThatCompose
open Complexity Cryptography Derivations Counting Filter

variable {L : Level} [Robust L] {C : ∀ n, Cipher (Key n)} {μ : ∀ n, Law (C n).Block}

/-- The parties can write down the counting derivation for Bob's tuple. -/
theorem runnable_counting (hC : Cipher.IsEfficient C) :
    Runnable (fun n (w : Tuple n (C n).Block) => derivation w) (fun _ w => thrice w) rounds :=
  have action := hC.paction PTime.self
  have _ := hC.pspace PTime.self
  { derivation := pderivation (action.pull _ ptree_ext) PTime.self.weaken .var
    shares := listed_share PTime.self
    gates := listed_gate PTime.self }

set_option synthInstance.maxSize 1024 in
/-- The main theorem at any level of security, for any distribution of plaintexts that encryption preserves. -/
theorem keyAgreement_of_resists (hC : Cipher.IsEfficient C) (hμ : PApprox enc μ)
    (invariant : ∀ n, Invariant (Key n) (μ n)) (resists : L fun n S _ => ResistsKeyRecovery (Key n) (μ n) (161 * n) S) :
    KeyAgreementIn (fun n => 2 * rounds n + 3) L := by
  let tuples (n : ℕ) := (μ n).iid (Coordinate n)
  -- Marks change enough blocks, or else the key would be easy to find. So the last line is visibly false.
  have last : L fun n _ ε => ((tuples n).pr fun w => ¬(derivation w).Reveals (thrice w) (rounds n)) ≤ ε :=
    Robust.error_le (rarely_not_full hC invariant resists) <| (eventually_ge_atTop 4).mono fun n large =>
      (tuples n).pr_mono fun w => mt (reveals_derivation w large)
  -- Whoever reads the first line on nearly all tuples sees the marks, and so finds the key.
  have first : L fun n =>
      SometimesHides (tuples n) (fun w => ((derivation w).line 0).holding (thrice w)) (1 / (n ^ 3 : ℕ)) := by
    have := hC.paction PTime.self
    have := hC.pspace PTime.self
    have := listed_share PTime.self
    simpa only [opening_marked] using sometimesHides_of_resists (commit := fun _ => opening) hC invariant resists
      (by ptime) ((eventually_ge_atTop 4).mono fun _ => commitsUnderMarks_opening)
  -- So the parties can run the derivation.
  exact (runnable_counting hC).keyAgreement_of_sometimesHides (hμ.iid (by ptime)) (by ptime)
    ((eventually_gt_atTop 0).mono fun _ => Nat.pow_pos) (.of_forall fun _ => valid_derivation) last first

theorem linearly_many_pairs : LinearlyManyPairs := by
  obtain ⟨K, short⟩ := rounds_le
  refine ⟨2 * K + 3, fun C ν hC hν => ?_⟩
  have := hC.paction PTime.self
  have := (samplable_iff.1 hν).approx
  refine keyAgreementIn_of_eventually_le (keyAgreement_of_resists (μ := fun n => plaintexts (Key n) (ν n)) hC
    (by unfold plaintexts randomEncryption; ptime) (fun n g => (ν n).bind_congr fun x => invariant_randomEncryption x g)
    (AsLongAs.intro (.of_forall fun _ _ _ resists => resists))) ?_
  filter_upwards [short, eventually_ge_atTop 2] with n short large
  have : 0 < n ^ 5 * Nat.log 2 n := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.log_pos one_lt_two large)
  nlinarith

theorem usual_security : UsualSecurity := fun _ _ ⟨a, b, m, P, efficient, few, secure⟩ hard =>
  ⟨a, b, m, P, efficient, few, secure.polynomially (by monotonic) hard⟩

theorem main_theorem : MainTheorem := fun C ν hC hν resists =>
  let ⟨_, agreement⟩ := linearly_many_pairs
  ⟨_, usual_security _ _ (agreement C ν hC hν) resists⟩

end KeysThatCompose
