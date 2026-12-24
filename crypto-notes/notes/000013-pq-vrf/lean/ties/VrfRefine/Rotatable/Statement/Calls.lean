import VrfRust.Rotatable.Funs
import Rust.Std.Bytes
import Vrf.Transparency.Statement.Bytes.Text
/-! # The hash calls of the crate rotatable-vrf

Computes says that each outside call returns the bits of a table at the point that its arguments name. -/
namespace VrfRefine.Rotatable
open Aeneas Aeneas.Std Result rotatable_vrf Vrf.Transparency.Bytes
open Rust (bytes nats)

abbrev Table (cap : ℕ) := (z : Pt) → Ans cap z
/-- Words, and 32 bytes, as a little-endian number. -/
def num (l : List U64) : ℕ := Nat.ofDigits (2 ^ 64) (nats l)
def dig (a : Array U8 32#usize) : ℕ := number (bytes a.val)
/-- Strings have at most 2^20 words, so that no count of digits overflows. -/
abbrev Short (l : List U64) : Prop := l.length ≤ 2 ^ 20
/-- The point of a first hash, from the parts of the first message. -/
def firstPt (st : Stmt) (salt : U128) (layout : Array (Array Usize 2#usize) 9#usize) (coms : List (Array U8 32#usize))
    (fix garbled : List (alloc.vec.Vec U64)) : Pt :=
  .first st salt.val (layout.val.map fun x => (x.val[0]!.val, x.val[1]!.val)) (coms.map dig) (fix.map (num ·.val))
    (garbled.map (num ·.val))
def first (st : Stmt) (f : vole.proof.First) : Pt := firstPt st f.salt f.layout f.commitments.val f.corrections.val f.garbled.val
def Fits (f : vole.proof.First) : Prop := ∀ s ∈ f.corrections.val ++ f.garbled.val, Short s.val
def pairs (l : List (Array (Array U64 5#usize) 2#usize)) : List (ℕ × ℕ) := l.map fun x => (num x.val[0]!.val, num x.val[1]!.val)
def node (x : Array U32 4#usize) : Node := ⟨x.val[0]!.val, x.val[1]!.val, x.val[2]!.val, x.val[3]!.val⟩

variable {cap : ℕ}
/-- The n bits from place a on of the answer at z. -/
def out (g : Table cap) (z : Pt) (a n : ℕ) : ℕ := field (g z).val a n
structure Computes (X : Ext) (g : Table cap) : Prop where
  alpha : ∀ s y, X.hash_alpha s y ⦃ r => num r.val = out g (.alpha (s.val, num y.val)) 0 320 ⦄
  beta : ∀ s y, X.hash_beta s y ⦃ r => num r.val = out g (.beta (s.val, num y.val)) 0 320 ⦄
  input : ∀ x, X.hash_input x ⦃ r => num r.val = out g (.input (bytes x.val)) 0 320 ⦄
  seed : ∀ s, X.hash_seed_point s ⦃ r => num r.val = out g (.seed s.val) 0 320 ⦄
  tree : ∀ σ p s, X.hash_tree σ p s ⦃ r => nats r.val = [0, 128].map (out g (.tree σ.val p.val s.val) · 128) ⦄
  leaf : ∀ σ p s n, Short (.replicate n.val 0#u64) → 256 + 64 * n.val ≤ cap → X.hash_leaf σ p s n ⦃ c t =>
    dig c = out g (.leaf σ.val p.val s.val) 0 256 ∧ t.val.length = n.val ∧
    num t.val = out g (.leaf σ.val p.val s.val) 256 (64 * n.val) ⦄
  label : ∀ σ e l n, Short l.val → 64 * n.val ≤ cap → X.hash_label σ e l n ⦃ t =>
    t.val.length = n.val ∧ num t.val = out g (.label σ.val e.val (num l.val)) 0 (64 * n.val) ⦄
  key : ∀ s y f, Fits f → X.hash_first_of_key s y f ⦃ d => dig d = out g (first (.key (s.val, num y.val)) f) 0 256 ⦄
  lookup : ∀ s y l f, Fits f → X.hash_first_of_lookup s y l f
    ⦃ d => dig d = out g (first (.lookup (s.val, num y.val) (pairs l.val)) f) 0 256 ⦄
  shard : ∀ s y c r f, Fits f → X.hash_first_of_shard s y c r f ⦃ d => dig d = out g (first
    (.shard (s.val[0]!.val, num y.val[0]!.val) (s.val[1]!.val, num y.val[1]!.val) (dig c) (bytes r.val)) f) 0 256 ⦄
  line : ∀ h r i, X.hash_line h r i ⦃ x => x.val = out g (.line (dig h) r.val i.val) 0 128 ⦄
  second : ∀ h α β, X.hash_second h α β ⦃ d => dig d = out g (.second (dig h) (nats α.val) (nats β.val)) 0 256 ⦄
  inner : ∀ h m, X.hash_inner h m
    ⦃ c d => c.val = out g (.inner (dig h) (nats m.val)) 0 128 ∧ dig d = out g (.inner (dig h) (nats m.val)) 128 256 ⦄
  weight : ∀ h i, X.hash_weight h i ⦃ x => x.val = out g (.weight (dig h) i.val) 0 128 ⦄
  third : ∀ h a, X.hash_third h a ⦃ d => dig d = out g (.third (dig h) (nats a.val)) 0 256 ⦄
  last : ∀ h c, X.hash_last h c ⦃ r => nats r.val = [0, 128].map (out g (.last (dig h) c.val) · 128) ⦄
  circuit : ∀ ns o, X.hash_circuit ns o ⦃ d => dig d = out g (.circuit (ns.val.map node) (nats o.val)) 0 256 ⦄
  rows : ∀ l, X.hash_rows l ⦃ d => dig d = out g (.rows (l.val.flatMap fun r => le 80 (num r.val))) 0 256 ⦄
/-- Every table is computed by some outside calls. -/
def Served : Prop := ∀ cap (g : Table cap), ∃ X, Computes X g
end VrfRefine.Rotatable
