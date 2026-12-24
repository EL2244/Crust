import Vrf.Symmetric.Ruled.Witness.Instances
import Vrf.Symmetric.Quantum.Witness.Met
/-! # The premises of uniqueness and correctness hold together at nine trees -/
noncomputable section
namespace Vrf.Symmetric.Ruled.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding beside right
open Quantum.Witness (In sizes keyed at' thenAsk thenAsk_counted thenAsk_calls)
/-- With digests, a hashed salt and a key for the coins, the form is one of the page's sets. An attacker with one quantum query on two salts
and a request for a proof has the effort (1, 1, 0). -/
def Priced : Prop := let L := form In (Crt.even 9 112) 136 sizes (.keyed () 0) .hashed
  L.toForm.Page 112 ∧ L.toForm.Ground 112 ∧ (∃ y ∈ Count.sets, L.Shaped y) ∧ L.sa.Room (2 ^ 256) ∧ L.G.Exact ∧
  let A : (keyed.outputs Cipher.Dg).Player Prop := fun _ =>
    thenAsk (fun i => .inl (.inl (.inr (.salt (at' i) ())))) (fun _ r => r 0) (.inr (.act (.prove 0 0 ())));
  (∀ k, (Effort.quantum 1 1 0).Fits Sum.isLeft (A k)) ∧ Sends Sum.isLeft A 1
theorem priced : Priced :=
  ⟨Real.page (by decide) _ rfl rfl (Real.card_bits 256).ge, grinds _ _ (by norm_num) rfl rfl, shaped .., Real.room, Quantum.Witness.meets.1,
    fun _ => thenAsk_counted (fun _ => rfl) rfl, fun _ => thenAsk_calls fun _ => rfl⟩
end Vrf.Symmetric.Ruled.Witness
