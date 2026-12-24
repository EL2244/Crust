import Vrf.Symmetric.Sets.Proof.Crate
/-! # The premises hold for the crate's three sets -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Vrf.Core Vole Qrom AsconVrf Function Fintype
open Common hiding beside right Block PK
open Cipher (Dg Blk)
/-- The three sets meet the premises of SetsHide and are the crate's sets. The verifier is the one of AllSets. A tester that asks
one user for proofs of one input under two sets meets the counts. -/
def Premises : Prop := (∀ (In : Type) [Finite In], (sets In).Ok (2 ^ 10) (nvAll In) (1 / 2 ^ 128)) ∧ (∀ In s, (sets In).P s = P s In) ∧
  (∀ In (bytes : In → Bytes), (anyScheme bytes).toVerifier = anySet bytes) ∧
  ∃ A : (onStrings (fun _ : Unit => []) 1).Tester, (∀ k, Law.Calls Sum.isLeft (A k) 0) ∧ (∀ k, Law.Calls onRequest (A k) 2) ∧
    ∀ k, ∃ f g, A k = .ask (.inr (.inl (.act (.prove 0 () .fast)))) f ∧ ∀ r, f r = .ask (.inr (.inl (.act (.prove 0 () .slow)))) g
theorem premises : Premises := ⟨fun In _ => sets_ok In, fun _ _ => rfl, fun _ _ => rfl,
  fun _ => .ask (.inr (.inl (.act (.prove 0 () .fast)))) fun _ => .ask (.inr (.inl (.act (.prove 0 () .slow)))) fun _ => .ret True,
  fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, fun _ => ⟨_, _, rfl, fun _ => rfl⟩⟩
end Vrf.Symmetric.Coded
