import KeysThatCompose.Pairs.Nilpotent.Masks
import KeysThatCompose.Pairs.Nilpotent.Staircase
import KeysThatCompose.Pairs.Samples
import KeysThatCompose.Statements.Groups
import KeysThatCompose.Walk

/-!
# The walk on pairs for nilpotent groups (Sections 6.2 and 6.3)

The offset of Bob's pair goes down the lower central series, one term in each round (`Nilpotent/Staircase`). He draws
from these terms by way of random commutators (`Nilpotent/Layers`, `Nilpotent/Masks`). The paper quotes this row of its
table from note 000019, and does not print the protocol.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Pairs Nilpotent

section
variable {L : Level} [Robust L] {G X : ℕ → Type} [∀ n, Group (G n)] [∀ n, Finite (G n)] [∀ n, Coded (G n)]
  [∀ n, Bits (X n)] [∀ n, Coded (X n)] [∀ n, Coded (Idx (X n))] [∀ n, MulAction (G n) (X n)] {μ : ∀ n, Law (X n)}
  {m : ℕ → ℕ}

/-- **The walk on pairs** (Theorem 6.1) for groups of class `m + 1`. If keys cannot be compared, then `2 m + 3` messages
agree on a key. -/
theorem walk_on_nilpotent_pairs (group : PGroup enc G) (draw : PUniform enc G) (hm : PTime enc m)
    (nilpotent : ∀ n, series (G n) (m n + 1) = ⊥) (action : PAction enc G X) (hX : PSpace enc X)
    (hμ : PApprox enc μ) (hidden : L fun n => Hides (μ n) (challenge (G n)))
    (unequal : L fun n _ ε => ((μ n).ex fun x => (randomPair (G n) x).pr fun p => p.1 = p.2) ≤ ε) :
    KeyAgreementIn (fun n => 2 * m n + 3) L := by
  classical
  have masks : PApprox (ext enc fun _ => ℕ) fun p => Derivations.uniformIn (series (G p.1) p.2) :=
    papprox_masks (group.pull _ ptree_ext) (draw.pull _ ptree_ext) hm.succ.weaken (fun p => nilpotent p.1) .var
  refine keyAgreement_of_staircase (St := fun n => staircase (G n)) (pstaircase group draw action masks) hμ hm
    ?top ?relays ?bottom
  case top =>
    simp only [funext (stop_zero _)]
    exact Hides.repeated hidden (by unfold challenge randomPair encryptPair twoKeys; ptime) (.fin hm.succ)
  case relays =>
    exact relays_are_hidden hidden (fun n j x => plantAtRelay (G n) x j) hm
      (papprox_plantAtRelay group draw action masks hm) (fun _ x => relayed_one x) (fun _ x => relayed_zero x)
      (fun _ x => stopped_zero x)
  case bottom => simpa only [misread_eq _ (nilpotent _)] using unequal

end

/-- **Two samples suffice** for groups of class `c`, with `2 c + 1` messages. -/
theorem two_samples_for_nilpotent_keys : TwoSamplesForNilpotentKeys := by
  intro G _ _ _ c groups keys hc nilpotent C μ hC hμ
  have draw : PUniform enc G := ⟨inferInstance, inferInstance, keys.papprox⟩
  have action := hC.paction (e := enc) .self
  have blocks := hC.pspace (e := enc) .self
  have length := hc.ptime
  have rounds (n : ℕ) : c n - 1 + 1 = c n := Nat.sub_add_cancel (nilpotent n).1
  refine keyAgreementIn_of_eventually_le (walk_on_nilpotent_pairs (m := fun n => c n - 1) (groups.pgroup keys.papprox)
    draw (by ptime) (fun n => (rounds n).symm ▸ (nilpotent n).2) action blocks hμ.papprox ?_ ?_)
    (.of_forall fun n => by have := rounds n; omega)
  · exact challenge_is_hidden (AsLongAs.intro (.of_forall fun _ _ _ hard => hard.2)) hμ.papprox draw action blocks
  · exact equal_pairs_are_rare (AsLongAs.intro (.of_forall fun _ _ _ hard => hard.2))
      (AsLongAs.intro (.of_forall fun _ _ _ hard => hard.1)) hμ.papprox draw action blocks

end KeysThatCompose
