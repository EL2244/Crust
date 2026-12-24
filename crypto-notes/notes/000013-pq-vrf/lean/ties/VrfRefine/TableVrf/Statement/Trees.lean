import VrfRefine.TableVrf.Statement.Calls
import Vrf.Hash.ChainTree.Statement
/-! # The Merkle table and the chain tree of the crate are those of the model

A claim on calls that hash holds for every hash g and all outside calls that compute it. No call in a claim panics. -/
namespace VrfRefine.TableVrf
open Aeneas Aeneas.Std Result Rust table_vrf Vrf.Hash
open Common (Bytes)
abbrev Digest := Array U8 32#usize
/-- Slot::new accepts the numbers below 2^20. -/
def Slots : Prop := ∀ c, types.Slot.new c = ok (if c.val < 2 ^ 20 then .Ok c else .Err .SlotOutOfRange) ∧ types.Slot.index c = ok c
/-- A verdict is the model's: its output, or the refusal of the proof. -/
def Verdict (r : core.result.Result types.Output error.Error) : Option Node → Prop
  | some y => ∃ u, r = .Ok u ∧ full u = y
  | none => r = .Err .InvalidProof

namespace Table
def pub (k : table.PublicKey) : Table.Key := Fin.append (half k.salt) (full k.root)
def proof (p : table.Proof) : Table.Proof := (half p.secret, p.path.val.map full)
/-- verify, on each key and each proof with twenty siblings, which all parsed and honest proofs have. -/
def Judges : Prop := ∀ g (X : Ext), Computes g X → ∀ (k : table.PublicKey) (c : U32) (h : c.val < 2 ^ 20) m (p : table.Proof),
  p.path.val.length = 20 →
  k.verify c m p ⦃ r => Verdict r (Table.verify (M := Id) (onTable g) 20 (pub k) ⟨c.val, h⟩ (bytes m.val) (proof p)) ⦄
/-- A verifier's calls on an encoded key, a number, a message and an encoded proof. -/
def check [Ext] (pk : Slice U8) (c : U32) (m π : Slice U8) : Result (Option Digest) :=
  given (table.PublicKey.from_bytes pk) fun k => given (types.Slot.new c) fun s => given (table.Proof.from_bytes π) fun p =>
    given (k.verify s m p) fun y => types.Output.to_bytes y >>= fun b => ok (some b)
/-- The calls return the output that the model accepts for these bytes, and nothing if it accepts none. -/
def Verifies : Prop := ∀ g (X : Ext), Computes g X → ∀ pk c m π, check pk c m π ⦃ r => ∀ y, r.map (fixed 32 ·.val) = some y ↔
  ∃ k p, ∃ h : c.val < 2 ^ 20, bytes pk.val = .ofFn k ∧ bytes π.val = wire p ∧
    Table.verify (M := Id) (onTable g) 20 k ⟨c.val, h⟩ (bytes m.val) p = some y ⦄
/-- Keys and proofs are read from and written to the model's bytes. -/
def Parsers : Prop := (∀ b, Parses (table.PublicKey.from_bytes b) b 48 (fun k => bytes b.val = .ofFn (pub k)) ∧
    Parses (table.Proof.from_bytes b) b 656 fun p => bytes b.val = wire (proof p)) ∧
  (∀ k : table.PublicKey, k.to_bytes ⦃ y => bytes y.val = .ofFn (pub k) ⦄) ∧
  ∀ p : table.Proof, p.path.val.length = 20 → p.to_bytes ⦃ y => bytes y.val = wire (proof p) ⦄
/-- The owner's calls give the model's key, outputs and proofs. -/
def Owns : Prop := ∀ g (X : Ext), Computes g X → ∀ seed : Digest, let s := fixed 32 seed.val
  let pk := Table.key (M := Id) (onTable g) 20 s
  (types.Seed.from_bytes seed >>= table.SecretKey.generate) ⦃ k =>
    table.SecretKey.impl.public_key k ⦃ u => pub u = pk ⦄ ∧
    ∀ (c : U32) (h : c.val < 2 ^ 20),
      (∀ m, (k.evaluate c m >>= types.Output.to_bytes) ⦃ y =>
        fixed 32 y.val = Table.eval (M := Id) (onTable g) 20 s pk ⟨c.val, h⟩ (bytes m.val) ⦄) ∧
      k.prove c ⦃ π => proof π = Table.prove (M := Id) (onTable g) 20 s pk ⟨c.val, h⟩ ⦄ ⦄
end Table

namespace Chain
open chain_tree
/-- 1,024 chains of length 1,024. -/
def shape : ChainTree.Shape := ⟨10, 1024, by decide, by decide⟩
/-- The position of a slot. -/
def place : Layout → Fin (2 ^ 20) → shape.Pos
  | .Consecutive, t => (⟨t / 1024, by have := t.2; simp only [shape]; omega⟩, ⟨t % 1024, Nat.mod_lt _ (by decide)⟩)
  | .Interleaved, t => (⟨t % 1024, Nat.mod_lt _ (by decide)⟩, ⟨t / 1024, by have := t.2; simp only [shape]; omega⟩)
/-- Slots and positions match one to one. -/
def Places : Prop := ∀ l, Function.Bijective (place l)
def proof (p : chains.Opening) : ChainTree.Proof := (full p.secret, p.path.val.map full)
def Judges : Prop := ∀ g (X : Ext), Computes g X → ∀ (k : PublicKey) (c : U32) (h : c.val < 2 ^ 20) m (p : chains.Opening),
  p.path.val.length = 10 → k.verify c m p ⦃ r =>
    Verdict r (ChainTree.verify (M := Id) (onChains g) shape (full k.root) (place k.layout ⟨c.val, h⟩) (bytes m.val) (proof p)) ⦄
def check [Ext] (l : Layout) (pk : Slice U8) (c : U32) (m π : Slice U8) : Result (Option Digest) :=
  given (PublicKey.from_bytes pk l) fun k => given (types.Slot.new c) fun s => given (Proof.from_bytes π) fun p =>
    given (k.verify s m p) fun y => types.Output.to_bytes y >>= fun b => ok (some b)
def Verifies : Prop := ∀ g (X : Ext), Computes g X → ∀ l pk c m π, check l pk c m π ⦃ r => ∀ y, r.map (fixed 32 ·.val) = some y ↔
  ∃ k p, ∃ h : c.val < 2 ^ 20, bytes pk.val = .ofFn k ∧ bytes π.val = wire p ∧
    ChainTree.verify (M := Id) (onChains g) shape k (place l ⟨c.val, h⟩) (bytes m.val) p = some y ⦄
def Parsers : Prop := (∀ b, (∀ l, Parses (PublicKey.from_bytes b l) b 32 fun k => bytes b.val = .ofFn (full k.root) ∧ k.layout = l) ∧
    Parses (Proof.from_bytes b) b 352 fun p => bytes b.val = wire (proof p)) ∧
  (∀ k : PublicKey, k.to_bytes ⦃ y => bytes y.val = .ofFn (full k.root) ⦄) ∧
  ∀ p : chains.Opening, p.path.val.length = 10 → Proof.to_bytes p ⦃ y => bytes y.val = wire (proof p) ⦄
/-- The owner's calls change its cache. Good holds of a new key, each call keeps it, and under it the calls give the model's
key, outputs and proofs. -/
def Owns : Prop := ∀ g (X : Ext), Computes g X → ∀ (seed : Digest) l, let s := fixed 32 seed.val
  let pk := ChainTree.key (M := Id) (onChains g) shape s
  ∃ Good : SecretKey → Prop, (types.Seed.from_bytes seed >>= (SecretKey.generate · l)) ⦃ Good ⦄ ∧ ∀ k, Good k →
    k.public_key ⦃ u => u.layout = l ∧ full u.root = pk ⦄ ∧
    ∀ (c : U32) (h : c.val < 2 ^ 20), let p := place l ⟨c.val, h⟩
      (∀ m, k.evaluate c m ⦃ v k' => Good k' ∧ types.Output.to_bytes v ⦃ y =>
        fixed 32 y.val = ChainTree.eval (M := Id) (onChains g) shape s pk p (bytes m.val) ⦄ ⦄) ∧
      k.prove c ⦃ π k' => Good k' ∧ proof π = ChainTree.prove (M := Id) (onChains g) shape s p ⦄
end Chain
end VrfRefine.TableVrf
