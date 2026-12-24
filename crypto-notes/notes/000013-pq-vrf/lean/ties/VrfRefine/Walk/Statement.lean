import Vrf.Hash.Walk.Statement.Scheme
import VrfRefine.TableVrfHash.Statement.Sha256
/-! # The secret walk on SHA-256 against ref.py

These are the values of `Walk(2, 4, flat, seed, rho)` in designs/d-hash/ref.py, for both values of flat. The seed and the salt hold the bytes 0 to 47, and
the input is "abc". -/
namespace VrfRefine.Walk
open Vrf.Hash Vrf.Hash.Walk
open Common (Bytes)
open Sha256 (sha256)
def hash (s : Shape) (p : Point s.k (Key s) Input) : Node := fun i => (sha256 (p.bytes s))[i.1]!
/-- The key, the proof, the owner's output and the verifier's. -/
def run {M : Type → Type} [Monad M] (s : Shape) (H : Point s.k (Key s) Input → M Node) : M (Bytes × Bytes × Bytes × Option Bytes) := do
  let seed : Node := fun i => .ofNat _ i
  let m : Input := ⟨[97, 98, 99], by decide⟩
  let pk ← key s H seed fun i => .ofNat _ (32 + i)
  let π ← prove s H seed pk m
  let y ← eval s H seed pk m
  let z ← verify s H pk m π
  pure (pk.bytes s, π.bytes s, .ofFn y, z.map .ofFn)
abbrev small (κ : Kind) : Shape := ⟨2, 2, κ, by decide, true⟩
/-- The walk gives a key and a proof with these digests, and this output. -/
def Gives (κ : Kind) (key proof output : ℕ) : Prop :=
  let r := run (M := Id) (small κ) (hash _)
  sha256 r.1 = be 32 key ∧ sha256 r.2.1 = be 32 proof ∧ r.2.2 = (be 32 output, some (be 32 output))

def Vectors : Prop :=
  Gives .tree 0xe3f893755b2a2f0dcb937ed2be985c1664710720bed1821b555d2a0f2031311d
    0x46359037a25987f00f141df345fcd0ee2e5ee0c14b3a323d34c722750de7f538 0x80eaa15d27cee3b94edcd08cb9c8fa9f262936256d673e3c723940c6d557d85a ∧
  Gives .flat 0x16a50cf09837520ea6feaaa800b46826041eef499a57b39dac7ecb53bc5b9382
    0x738db719ddbc3c98bdb223eec82df81bea0dc73457f2d35461b01a95c088ee77 0xdbf1537a1f91b551baca4dae257c33fce079d267a9de56aecfe852e68a62e318
end VrfRefine.Walk
