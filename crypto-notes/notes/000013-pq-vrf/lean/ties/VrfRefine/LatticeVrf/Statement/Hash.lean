import VrfRust.LatticeVrf.Funs
import Rust.Std.Spec
import Rust.Std.Bytes
import Vrf.Lattice.Spec.Scheme
/-! # The calls that leave the translation of lattice-vrf: the hash and the cache -/
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)

/-- A table of the hash, in the form of the model: the first 2^21 bytes of the answer to each string. -/
abbrev Oracle := Bytes → cat1.Stream
abbrev Word := Array U8 32#usize
/-- The n bytes of an answer from place i on. -/
def read {L : ℕ} (f : Stream L) (i n : ℕ) : Bytes := List.ofFn fun k : Fin n => if h : i + k < L then f ⟨i + k, h⟩ else 0
/-- A slice as an input of the model. -/
def input (x : Slice U8) : Input := ⟨bytes x.val, by have := x.property; have := usize_small; simp only [bytes_length]; omega⟩

/-- How the states of the hash module are read. `At s f i` says that s has given the first i bytes of the answer f. Nothing
is asked of reads past 2^21 bytes. -/
structure Views (X : Ext) (g : Oracle) where
  (At : X.Stream → cat1.Stream → ℕ → Prop) (Keyed : X.KeyHash → Bytes → Prop) (Given : X.InputHash → Bytes → Input → Prop)
  xof : ∀ tag data, X.xof tag data ⦃ s => At s (g (xofIn cat1 (byte tag) (bytes data.val))) 0 ⦄
  keyHash : ∀ pk, X.keyHash pk ⦃ h => Keyed h (bytes pk.val) ⦄
  withInput : ∀ h pk x, Keyed h pk → X.withInput h x ⦃ h' => Given h' pk (input x) ⦄
  stream : ∀ h pk x tag data, Given h pk x → X.stream h tag data ⦃ s => At s (g (hashIn cat1 pk x (byte tag) (bytes data.val))) 0 ⦄
  fill : ∀ s f i (out : Slice U8), At s f i → i + out.val.length ≤ 2 ^ 21 →
    X.fill s out ⦃ s' y => At s' f (i + out.val.length) ∧ bytes y.val = read f i out.val.length ⦄
/-- The hash module computes the table g. -/
def Computes (X : Ext) (g : Oracle) : Prop := Nonempty (Views X g)
/-- The cache returns what its initialiser returns, which is the law of LazyLock. -/
def Cached (X : Ext) (D : Cache) : Prop := ∀ i, D.shared i = keys.expand_shared >>= fun v => v.index_usize i
end VrfRefine.LatticeVrf
