import Aeneas
/-! # The hash module of the crate lattice-vrf, as calls that leave the translated code

The class leaves the types of sponges and streams open. VrfRust.LatticeVrfHash translates the module itself. -/
open Aeneas Aeneas.Std Result
namespace lattice_vrf

class Ext where
  Stream : Type
  KeyHash : Type
  InputHash : Type
  xof : U8 → Slice U8 → Result Stream
  fill : Stream → Slice U8 → Result (Stream × Slice U8)
  keyHash : Slice U8 → Result KeyHash
  withInput : KeyHash → Slice U8 → Result InputHash
  stream : InputHash → U8 → Slice U8 → Result Stream

variable [X : Ext]
abbrev hash.Stream : Type := X.Stream
abbrev hash.KeyHash : Type := X.KeyHash
abbrev hash.InputHash : Type := X.InputHash
def hash.xof := X.xof
def hash.Stream.fill := X.fill
def hash.KeyHash.new := X.keyHash
def hash.KeyHash.with_input := X.withInput
def hash.InputHash.stream := X.stream
end lattice_vrf
