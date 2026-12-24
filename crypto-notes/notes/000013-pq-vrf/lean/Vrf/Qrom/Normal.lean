import Vrf.Qrom.Proof.Normal.OuterTop
import Vrf.Qrom.Proof.Normal.Lifts
import Vrf.Qrom.Proof.Normal.Listed
import Vrf.Qrom.Proof.Normal.Untested
import Vrf.Qrom.Proof.Normal.Quantum
import Vrf.Qrom.Proof.Normal.Stored
import Vrf.Qrom.Proof.Normal.InnerPool
import Vrf.Qrom.Proof.Normal.InnerSoft
import Vrf.Qrom.Proof.Normal.Joined
import Vrf.Qrom.Proof.Normal.Proofs
import Vrf.Qrom.Proof.Normal.Cipher
import Vrf.Qrom.Proof.Normal.Costs
import Vrf.Qrom.Proof.Normal.Digest
import Vrf.Qrom.Proof.Normal.LateBy
/-! # The normal form, full bias with no forks, and requests in superposition -/
namespace Vrf.Qrom.Normal
theorem outerHash : Pseudorandom ∧ PseudorandomLifts ∧ SchemePseudorandom ∧ Cases ∧ TagCases :=
  ⟨pseudorandom, pseudorandomLifts, schemePseudorandom, cases, tagCases⟩
theorem predicted : Checked ∧ Unpredictable ∧ Probes ∧ Stored ∧ Tests := ⟨checked, unpredictable, probes, stored_holds, tests⟩
theorem classical : Listed ∧ Untested := ⟨listed, untested_holds⟩
theorem innerHash : Weak ∧ Pool ∧ Targets ∧ Sizes := ⟨weak_holds, pool, targets, sizes⟩
theorem composes : Proofs ∧ Outside ∧ Lowers := ⟨proofs, outside, lowers⟩
theorem unbiased : Late ∧ Chosen ∧ Forks ∧ BiasLifts := ⟨late, chosen, forks, biasLifts⟩
theorem oneShot : OneShot.Honest ∧ OneShot.NoForks ∧ OneShot.Biased ∧ OneShot.Unpinned :=
  ⟨OneShot.honest, OneShot.noForks, OneShot.biased, unpinned⟩
theorem inSuperposition : Superposed ∧ Instance := ⟨superposed, cipherInstance⟩
theorem innerCosts : TargetLifts ∧ CallsBelow := ⟨targetLifts, callsBelow⟩
theorem withDigest : Publishes ∧ Digests ∧ DigestPseudorandom ∧ DigestCases ∧ LateBy ∧ LateByLifts ∧ ChosenBy :=
  ⟨publishes, digests, digestPseudorandom, digestCases, By.late, lateByLifts, chosenBy⟩
end Vrf.Qrom.Normal
