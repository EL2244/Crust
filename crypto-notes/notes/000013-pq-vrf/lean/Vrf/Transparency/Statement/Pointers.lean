import Vrf.Transparency.Statement.Merkle
import Vrf.Core.Statement.Scheme
/-! # Pointers and snapshots within one generation (section 4)

`Pk` is what each root of the generation hashes beside the tree: its number, and the key of the VRF or the table of positions. -/
noncomputable section
namespace Vrf.Transparency.Pointers
open Classical Common Vrf.Core Merkle
variable {Pk X Salt C Y D N Q : Type} {R : Q → Type}

/-- A record hashes the generation, salt, name, version and commitment, and the pointer the same without the commitment. -/
structure Hash (Pk X Salt C Y D : Type) where
  (record : Pk × Salt × X × ℕ × C → D) (next : Pk × Salt × X × ℕ → Y)
/-- What the server sends: the salts and commitments of the records, and paths. -/
structure Answer (Pk Salt C Y D N : Type) where (pk : Pk) (chain : List (Salt × C)) (paths : List (Path Y D N))
variable (H : Hash Pk X Salt C Y D) (T : Tree Pk Y D N)
/-- From the label `y` and the version `i` on, each record is shown at its predecessor's pointer, and the last pointer is vacant. -/
def Follows (look : Y → Option D → Prop) (pk : Pk) (x : X) : Y → ℕ → List (Salt × C) → Prop
  | y, _, [] => look y none
  | y, i, a :: l => look y (some (H.record (pk, a.1, x, i, a.2))) ∧ Follows look pk x (H.next (pk, a.1, x, i)) (i + 1) l
/-- A server's output: the generation, its trees at an earlier and a later epoch, and a lookup of `x` in each. -/
structure Fork (Pk X Salt C Y D N : Type) where
  (pk : Pk) (leaves leaves' : List (Y × D)) (x : X) (a a' : Answer Pk Salt C Y D N)
/-- Two records with one hash, or a break of the tree's hash. -/
abbrev Break (Pk X Salt C Y D N : Type) := (Pk × Salt × X × ℕ × C) × (Pk × Salt × X × ℕ × C) ⊕ Merkle.Break Pk Y D N
def Holds : Break Pk X Salt C Y D N → Prop | .inl b => b.1 ≠ b.2 ∧ H.record b.1 = H.record b.2 | .inr b => T.Holds b
namespace Fork
variable (o : Fork Pk X Salt C Y D N)
/-- The tree has grown under one key, and the clients accept from the first labels `y` and `y'` against the two roots. -/
def Passes (y y' : Y) : Prop := (o.leaves'.map (·.1)).Nodup ∧ (o.leaves.map (·.1)).Nodup ∧ o.leaves ⊆ o.leaves' ∧
  Follows H (T.Shows (T.root o.pk o.leaves) o.a.pk o.a.paths) o.a.pk o.x y 0 o.a.chain ∧
  Follows H (T.Shows (T.root o.pk o.leaves') o.a'.pk o.a'.paths) o.a'.pk o.x y' 0 o.a'.chain
/-- The later client sees every record that the earlier one was given, and the same list if the tree is the same. -/
def Agrees : Prop := o.a.chain <+: o.a'.chain ∧ (o.leaves = o.leaves' → o.a.chain = o.a'.chain)
/-- The two records of each version, and each path against the true one. -/
def suspects : List (Break Pk X Salt C Y D N) :=
  ((o.a.chain.zip o.a'.chain).zipIdx.map fun r => .inl ((o.pk, r.1.1.1, o.x, r.2, r.1.1.2), (o.pk, r.1.2.1, o.x, r.2, r.1.2.2))) ++
  (T.against o.pk o.leaves o.a.pk o.a.paths ++ T.against o.pk o.leaves' o.a'.pk o.a'.paths).map .inr
end Fork
/-- **A snapshot.** The first record is at the position that the table in the root gives. -/
def Snapshot : Prop := ∀ (Pk X Salt C Y D N : Type) (H : Hash Pk X Salt C Y D) (T : Tree Pk Y D N) (position : Pk → X → Y)
    (o : Fork Pk X Salt C Y D N), T.Apart → o.Passes H T (position o.a.pk o.x) (position o.a'.pk o.x) →
  (∀ b ∈ o.suspects T, ¬ Holds H T b) → o.Agrees

/-! ## A first label from any VRF -/
variable (S : Verifier Q R) (E : Env Q R) {Pk : Type} (key : Pk → S.PK) (H : Hash Pk S.In Salt C S.Out D) (T : Tree Pk S.Out D N)
  (B : Prog Q R (Fork Pk S.In Salt C S.Out D N × S.Proof × S.Proof))
/-- Each client verifies its proof under the key that it was sent. -/
def forks : ℝ := E.Pr do
  let o ← B
  let y ← S.verify (key o.1.a.pk) o.1.x o.2.1
  let y' ← S.verify (key o.1.a'.pk) o.1.x o.2.2
  pure (∃ l ∈ y, ∃ l' ∈ y', o.1.Passes H T l l' ∧ ¬ o.1.Agrees)
/-- Both reductions run the server once and make no call of their own. -/
def twoProofs (_ : Unit) : Prog Q R (S.Claim × S.Proof) := (fun o => ((key o.1.pk, o.1.x, o.2.1), o.2.2)) <$> B
def finder : Prog Q R (Option (Break Pk S.In Salt C S.Out D N)) := (fun o => (o.1.suspects T).find? (Holds H T)) <$> B
/-- **Pointers.** The server wins with at most the chance of a fork of the VRF and that of the finder. -/
def Labelled : Prop := ∀ (Q Pk Salt C D N : Type) (R : Q → Type) (S : Verifier Q R) (E : Env Q R) (key : Pk → S.PK)
    (H : Hash Pk S.In Salt C S.Out D) (T : Tree Pk S.Out D N) (B : Prog Q R (Fork Pk S.In Salt C S.Out D N × S.Proof × S.Proof)),
  (T.Apart → forks S E key H T B ≤ S.forks E (twoProofs S key B) + E.Pr ((·.isSome) <$> finder S H T B)) ∧
  ∀ o k, Law.Calls o B k → Law.Calls o (twoProofs S key B ()) k ∧ Law.Calls o (finder S H T B) k
end Vrf.Transparency.Pointers
