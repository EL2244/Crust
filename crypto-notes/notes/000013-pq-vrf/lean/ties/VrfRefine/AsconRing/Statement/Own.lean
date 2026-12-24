import VrfRefine.AsconRing.Statement.Games
import VrfRefine.AsconRingHash.Statement
/-! # The games, with the crate's own hashes -/
noncomputable section
namespace VrfRefine.AsconRing
open Vrf.Ring Vrf.Ring.Code Common Fips204.Keccak
open VrfRefine.AsconRingHash (crate Use use lead table Stream)
/-- In each suite the whole crate, with SHAKE128 and AES, carries the games at the tables of its hashes. In the suite Shake one
rule cuts the answers of all calls from the bits of any function G on their strings, and gives the tables of G. At G = SHAKE128
the crate is the member of a family. -/
def Own : Prop :=
  (∀ u fill, strings.Carries (code crate u) (.fixed fun
    | .inl (.inl (.inl a)) => block (lead (shake128 (Use.point a).string) 40) 0 | .inl (.inl (.inr _)) => ()
    | .inl (.inr y) => table shake128 u fill y | .inr a => fun i => shake128 (Use.output a.1 a.2).string i)) ∧
  ∃ (ω : _) (e : ∀ b j x, use b j = some x → (Fin 76992 → Bool) ≃ ω.U b) (cut : (Bytes → Stream) → (y : _) → Calls ω y),
    (∀ G, (∀ a, cut G (.inl (.inl (.inl a))) = block (lead (G (Use.point a).string) 40) 0) ∧
      (∀ b j x h, cut G (.inl (.inr ⟨b, j⟩)) = e b j x h fun i => (G x.string (i / 8)).val.testBit (i % 8)) ∧
      (∀ x v, cut G (.inr (x, v)) = fun i : Fin 32 => G (Use.output x v).string i) ∧
      ∃ fill, AsconRingHash.tables G .Shake fill = tables fun z => Vrf.Vole.val (cut G) (run ω z)) ∧
    ∃ F, Family ω .Shake F ∧ F (cut shake128) = crate
end VrfRefine.AsconRing
