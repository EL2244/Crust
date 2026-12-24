import KeysThatCompose.Pairs.Hybrids
import KeysThatCompose.Pairs.Moves
import KeysThatCompose.Pairs.Orbit
import KeysThatCompose.Statements
import KeysThatCompose.Statements.Groups
import KeysThatCompose.Walk

/-!
# A protocol that Eve can break only by comparing keys (Sections 2.1, 6.2 and 6.3)

The parties walk from a random pair of blocks to an equal pair (`Pairs/Staircase`), by swaps or by 3-cycles
(`Pairs/Moves`). To see Alice's bit at the top, or to notice a relay, Eve would have to tell whether two blocks were
encrypted under the same key (`Pairs/Hybrids`). She cannot if the cipher is pseudorandom on two plaintexts
(`Pairs/Samples`), and on one orbit this is the very problem of comparing keys (`Pairs/Orbit`).

The paper's Corollary 6.3 makes an exception for a public block that no key changes. None is needed here, because the
assumption makes such blocks negligibly rare.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Pairs

/-! ## Any group with a set of moves -/

section
variable {L : Level} [Robust L] {G X : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)]
  [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, MulAction (G n) (X n)] {ν : ∀ n, Law (X n)}
  {m : ℕ → ℕ} {D : ∀ n, Descent (G n) (m n + 1)} (hD : Descent.Efficient enc D) (action : PAction enc G X)
  (hX : PSpace enc X) (hν : PApprox enc ν)
include hD action hX hν

/-- **The walk on pairs,** from a public block that is drawn from `ν`. If `m + 1` moves sort every offset, keys cannot
be compared, and a random pair is rarely equal, then `2 m + 3` messages agree on a key. -/
theorem walk_on_pairs (hidden : L fun n => Hides (ν n) (challenge (G n)))
    (unequal : L fun n _ ε => ((ν n).ex fun x => (randomPair (G n) x).pr fun p => p.1 = p.2) ≤ ε) :
    KeyAgreementIn (fun n => 2 * m n + 3) L := by
  classical
  have steps := hD.steps
  have moves := hD.listed
  have short := moves.bounded
  refine keyAgreement_of_staircase (St := fun n x => (D n).staircase x) (hD.staircase action) hν steps
    ?top ?relays ?bottom
  case top =>
    -- Change Alice's bit in one entry of her lists at a time.
    refine reduce_with_loss (Hides.process_forall hidden (fun n (i : _ × _) x => (D n).plantAtTop x i.1 i.2)
      (hD.plantAtTop action)) (fun _ _ _ _ _ h hS hε i => (h i).mono hS hε) (by monotonic) (.const 0)
      (fun n => Fintype.card (Fin (m n + 1) × (D n).Move)) (by ptime) (.of_forall fun n S ε _ _ planted => ?_)
    rw [funext fun x => funext ((D n).stop_zero x)]
    exact Hides.of_switches fun b place => by simpa only [Descent.mixedTop_update, add_zero] using planted (b, place)
  case relays =>
    exact relays_are_hidden hidden (fun n j x => (D n).plantAtRelay x j) steps (hD.plantAtRelay action)
      (fun n x => (D n).relayed_one x) (fun n x => (D n).relayed_zero x) (fun n x => (D n).stopped_zero x)
  case bottom => simpa only [Descent.misread_eq] using unequal

/-- **Non-commutative Diffie–Hellman** (Theorem 6.1), with a polynomial loss in place of the paper's constants. -/
theorem keyAgreement_of_diffieHellman (moved : L fun n _ ε => NearlyAll (ν n) ε fun x => ∃ g : G n, g • x ≠ x)
    (h : L fun n => Hides (ν n) (diffieHellman (G n))) : KeyAgreementIn (fun n => 2 * m n + 3) L :=
  have _ := hD.draw
  have hidden : L fun n => Hides (ν n) (challenge (G n)) :=
    Hides.process (f := fun n x t => law fun s : G n => ((s • x, s • t.1), t.2)) h (by ptime)
      (.of_forall fun _ => challenge_eq_diffieHellman)
  walk_on_pairs hD action hX hν hidden (equal_pairs_are_rare_of_moved hidden moved hX)

/-- **Two samples suffice** (Corollary 6.3). Bob takes a plaintext as the public block. -/
theorem keyAgreement_of_pseudorandom : KeyAgreementIn (fun n => 2 * m n + 3)
    (AsLongAs fun n S => (ν n).collision ≤ 1 / 2 ∧ PseudorandomOn (G n) (ν n) 2 S (1 / S)) := by
  refine walk_on_pairs hD action hX hν (challenge_is_hidden ?pseudorandom hν hD.draw action hX)
    (equal_pairs_are_rare ?pseudorandom ?spread hν hD.draw action hX)
  case spread => exact AsLongAs.intro (.of_forall fun _ _ _ => And.left)
  case pseudorandom => exact AsLongAs.intro (.of_forall fun _ _ _ => And.right)

/-- **On one orbit, Eve can break the protocol only by comparing keys.** -/
theorem keyAgreement_of_resistsComparison : KeyAgreementIn (fun n => 2 * m n + 3)
    (AsLongAs fun n S => NearlyAll (ν n) (1 / S) fun x =>
      (∃ g : G n, g • x ≠ x) ∧ ResistsComparison (G n) (randomEncryption (G n) x) S (1 / S)) := by
  refine walk_on_pairs hD action hX hν ?hidden (equal_pairs_are_rare_of_moved ?hidden ?moved hX)
  case moved => exact AsLongAs.intro (.of_forall fun _ _ _ hard => hard.mono le_rfl fun _ => And.left)
  case hidden =>
    -- The exceptional public blocks at most double her advantage.
    refine reduce_with_loss (P := fun n S ε => Hides (ν n) (challenge (G n)) S (ε + ε)) ?_
      (fun _ _ _ _ _ h hS hε => h.mono hS (add_le_add hε hε)) (by monotonic) (.const 0) (fun _ => 2) (.const 2)
      (.of_forall fun _ _ ε _ _ h => h.mono le_rfl (two_mul ε).ge)
    exact AsLongAs.intro (.of_forall fun _ _ _ hard =>
      (hard.mono le_rfl fun _ h => challenge_is_hard h.2).indist (by positivity))

end

/-! ## Permutations -/

theorem two_samples : TwoSamples := fun _ _ hC hμ =>
  let ⟨_, swaps⟩ := exists_descent_by_swaps
  keyAgreementIn_of_eventually_le (keyAgreement_of_pseudorandom swaps (hC.paction .self) (hC.pspace .self) hμ.papprox)
    ((eventually_ge_atTop 2).mono fun _ _ => by omega)

theorem two_samples_for_even_keys : TwoSamplesForEvenKeys := fun _ _ hC hμ =>
  let ⟨_, cycles⟩ := exists_descent_by_cycles
  keyAgreementIn_of_eventually_le (keyAgreement_of_pseudorandom cycles (hC.paction .self) (hC.pspace .self) hμ.papprox)
    ((eventually_ge_atTop 3).mono fun _ _ => by omega)

theorem agreement_unless_keys_are_compared : AgreementUnlessKeysAreCompared := fun _ _ hC hν =>
  let ⟨_, cycles⟩ := exists_descent_by_cycles
  keyAgreementIn_of_eventually_le
    (keyAgreement_of_resistsComparison cycles (hC.paction .self) (hC.pspace .self) hν.papprox)
    ((eventually_ge_atTop 3).mono fun _ _ => by omega)

end KeysThatCompose
