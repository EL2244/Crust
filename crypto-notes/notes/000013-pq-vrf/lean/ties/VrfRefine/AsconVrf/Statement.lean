import VrfRust.AsconVrf.Funs
import Rust.Std.Bytes
import Vrf.Symmetric.Statement.Bytes
/-! # The crate ascon-vrf computes the Ascon VRF on bytes

The model is Vrf.Symmetric.Coded.scheme, and the build is the one with the portable backend. The calls of oracle.rs are outside
calls, which compute any tables H. VrfRefine.AsconVrfHash shows that oracle.rs is such calls. The claims say what each public call
returns, at the three parameter sets. Only the prover can panic. -/
noncomputable section
namespace VrfRefine.AsconVrf
open Aeneas Aeneas.Std Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes fixed unif)
open Vrf.Math (bit)
open Cipher (Blk Dg num)
open lean.params (Params)

def size : Params → Size | .Recommended => .recommended | .Fast => .fast | .Slow => .slow
def blk (x : U128) : Blk := fun i => bit x.val i
/-- The first n bits of an array of bytes. -/
def bits (n : ℕ) {N : Usize} (a : Array U8 N) : Bits (Fin n) := get (bytes a.val) 0 Fin.val
/-- Inputs are slices. -/
def text (x : Slice U8) : Bytes := bytes x.val
abbrev model (s : Size) := scheme s text
abbrev Tables (s : Size) := (z : Raw) → Ans s z
section
variable {s : Size} (H : Tables s)
def shake (u : Use) (x : Bytes) : Bits (Fin (u.bits s)) := H (.inl (.inl (u, x)))
def aes128 (k x : Blk) : Blk := H (.inr (.inl (k, true, x)))
def aes256 (k : Dg) (x : Blk) : Blk := H (.inr (.inr (k, true, x)))
end

/-- The outside calls return what the tables H hold. Keyed c k says that c is the cipher under the key k. -/
class Computes [Ext] (s : outParam Size) (H : outParam (Tables s)) where
  Keyed128 : vrf_primitives.aes.Aes U128 11#usize → Blk → Prop
  Keyed256 : vrf_primitives.aes.Aes U128 15#usize → Dg → Prop
  point : ∀ a, oracle.key_point a ⦃ r => bits _ r = shake H .point (text a) ⦄
  first : ∀ a, oracle.first_matrix a ⦃ r => bits _ r = shake H .first (text a) ⦄
  second : ∀ a, oracle.second_matrix a ⦃ r => bits _ r = shake H .second (text a) ⦄
  input : ∀ k x, oracle.input_point k x ⦃ r => bits _ r = shake H .input (bytes k.val ++ text x) ⦄
  output : ∀ k x y, oracle.output k x y ⦃ r => bits _ r = shake H .output (bytes k.val ++ text x ++ bytes y.val) ⦄
  salt : ∀ a k x y, oracle.salt a k x y ⦃ r => bits _ r = shake H .salt (text a ++ bytes k.val ++ text x ++ bytes y.val) ⦄
  coins : ∀ a δ, oracle.coins a δ ⦃ r => bits _ r = shake H .coins (bytes a.val ++ bytes δ.val) ⦄
  one : ∀ a d m, oracle.first_message a d m ⦃ r => bits _ r = shake H .one (bytes a.val ++ bytes d.val ++ text m) ⦄
  two : ∀ h m, oracle.second_message h m ⦃ r => bits _ r = shake H .two (bytes h.val ++ text m) ⦄
  three : ∀ h m, oracle.third_message h m ⦃ r => bits _ r = shake H .three (bytes h.val ++ text m) ⦄
  delta : ∀ h i, oracle.challenge h i ⦃ r => bits _ r = shake H .delta (bytes h.val ++ bytes i.val) ⦄
  digest : ∀ x, x.val.length % 64 = 0 → oracle.digest x ⦃ r => bytes r.val = weave fun i => H (.inl (.inr (lane (text x) i))) ⦄
  key128 : ∀ k, oracle.aes128 k ⦃ c => Keyed128 c (blk k) ⦄
  one128 : ∀ c k x, Keyed128 c k → oracle.encrypt128 c x ⦃ y => blk y = aes128 H k (blk x) ⦄
  all128 : ∀ c k x, Keyed128 c k → oracle.encrypt128_all c x ⦃ y => y.val.map blk = x.val.map fun b => aes128 H k (blk b) ⦄
  key256 : ∀ k, oracle.aes256 k ⦃ c => Keyed256 c (bits _ k) ⦄
  one256 : ∀ c k x, Keyed256 c k → oracle.encrypt256 c x ⦃ y => blk y = aes256 H k (blk x) ⦄
  eight256 : ∀ c k a, Keyed256 c k → oracle.encrypt256_counters c a ⦃ y =>
    y.val.map blk = (List.range 8).map fun i => aes256 H k (num (a.val ^^^ i)) ⦄
  stream : ∀ c k a n, n.val ≤ 2 ^ 20 → Keyed256 c k → oracle.keystream c a n ⦃ y =>
    y.val.map blk = (List.range n.val).map fun i => aes256 H k (num (a.val ^^^ i)) ⦄

/-- A claim for every parameter set, all tables and all outside calls that compute them. -/
def All (claim : ∀ [Ext] (p : Params) (_ : Tables (size p)), Prop) : Prop :=
  ∀ [Ext] (p : Params) (H : Tables (size p)) [Computes (size p) H], claim p H
def pub (k : vrf.PublicKey) (s : Size) : (model s).PK := ⟨bytes k.val, by simp⟩
def secret (k : ascon.function.Key) : Keys.Key := (fun j => bit k.k1.val j.val, fun j => bit k.k2.val j.val, fun j => bit k.k3.val j)

/-! ## Parsers -/
/-- A proof is kept as its bytes. It is refused if it does not decode, or if its challenge is zero. -/
def Parses : Prop := ∀ p x, lean.proof.Proof.from_bytes p x ⦃ r => match r with
  | .Ok π => π.params = p ∧ π.bytes.val = x.val ∧ (∃ d ∈ decode (size p) (Slice U8) (text x), d.2.later.c ≠ 0) ∧
      π.to_bytes = ok π.bytes
  | .Err (.Length a b) => a.val = (size p).len ∧ b.val = x.val.length ∧ a ≠ b
  | .Err .MalformedChallenge => x.val.length = (size p).len ∧ ∀ d ∈ decode (size p) (Slice U8) (text x), d.2.later.c = 0
  | .Err .InvalidProof => False ⦄
/-- A public key is any 56 bytes, and an output is its bytes. -/
def Keys : Prop := (∀ a, vrf.PublicKey.from_bytes a = ok a ∧ vrf.PublicKey.to_bytes a = ok a) ∧ (∀ y, vrf.Output.to_bytes y = ok y) ∧
  ∀ x, vrf.PublicKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from x ⦃ r => match r with
    | .Ok k => k.val = x.val | .Err e => x.val.length ≠ 56 ∧ e = .Length 56#usize x.len ⦄

/-! ## The four calls -/
/-- Decodes a proof and verifies it. -/
def check [Ext] (p : Params) (k : vrf.PublicKey) (x π : Slice U8) : Result (Option Bytes) := do
  let r ← lean.proof.Proof.from_bytes p π
  match r with
  | .Err _ => ok none
  | .Ok π =>
    let v ← k.verify x π
    match v with
    | .Err _ => ok none
    | .Ok y => ok (some (bytes y.val))
/-- **The verifier** accepts what the model accepts, with the same output, and refuses the rest. -/
def Verifies : Prop := All fun p H => ∀ k x π, check p k x π = ok (val H ((model (size p)).verify (pub k _) x (text π)))
/-- A decoded proof is refused with one error only, and the length of proofs is that of the model. -/
def Refuses : Prop := All fun p _ => (lean.proof.Proof.encoded_len p ⦃ n => n.val = (size p).len ⦄) ∧
  ∀ (k : vrf.PublicKey) x b π e, lean.proof.Proof.from_bytes p b = ok (.Ok π) → k.verify x π = ok (.Err e) → e = .InvalidProof
/-- **Key generation** from 33 uniform bytes has the law of the model. The bytes are the key's encoding. -/
def Generates : Prop := All fun p H => ∃ f : Array U8 33#usize → vrf.SecretKey,
  (∀ b, vrf.SecretKey.from_bytes b = ok (f b) ∧ (f b).to_bytes = ok b ∧ vrf.SecretKey.impl.public_key (f b) = ok (f b).public_key) ∧
  (∀ x, vrf.SecretKey.Insts.CoreConvertTryFromShared0SliceU8Error.try_from x ⦃ r => match r with
    | .Ok k => ∃ b, b.val = x.val ∧ k = f b | .Err e => x.val.length ≠ 33 ∧ e = .Length 33#usize x.len ⦄) ∧
  fixed H (model (size p)).keygen =
    (unif (Fin 33 → Fin 256)).map fun b => (pub (f (arr 33#usize b)).public_key _, secret (f (arr 33#usize b)).key)
/-- **Evaluation.** -/
def Evaluates : Prop := All fun p H => ∀ (k : vrf.SecretKey) x,
  k.evaluate x ⦃ y => val H ((model (size p)).eval (pub k.public_key _) (secret k.key) x) = some (bytes y.val) ⦄
/-- **The prover,** under a generated key. It panics if none of the 2^32 counters is valid, where the model gives no proof. -/
def Proves : Prop := All fun p H => ∀ b k x, vrf.SecretKey.from_bytes b = ok k →
  match (val H ((model (size p)).prove (pub k.public_key _) (secret k.key) x ())).1.1 with
  | some π => k.prove p x ⦃ y q => k.evaluate x = ok y ∧ q.params = p ∧ bytes q.bytes.val = π ⦄
  | none => k.prove p x = fail .panic
/-- The parser gives back the proof that the prover returns. -/
def Reparses : Prop := All fun p _ => ∀ b k x y q, vrf.SecretKey.from_bytes b = ok k → k.prove p x = ok (y, q) →
  lean.proof.Proof.from_bytes p q.bytes.deref = ok (.Ok q)
end VrfRefine.AsconVrf
