import Vrf.Transparency.Statement.Labels
import Vrf.Transparency.Statement.Merkle
import Vrf.Core.Statement.Scheme
/-! # The cascade keeps presence and absence (section 5)

Names and labels are inputs of the VRF. The hash `H` is any fixed function, and each root hashes the keys of all generations so far. -/
noncomputable section
namespace Vrf.Transparency.Cascade
open Classical Common Vrf.Core Merkle
variable {Q D N : Type} {R : Q → Type} (S : Verifier Q R)

/-- What `H` reads: a key, the previous label and its value. -/
abbrev Point := S.PK × S.In × S.Out
variable {S} (H : Point S → S.In) (T : Tree (List S.PK) S.In D N)
/-- From the label `u` on, the points of a lookup with their proofs, and the last label. -/
def walk : S.In → List (S.PK × S.Out × S.Proof) → List (Point S × S.Proof) × S.In
  | u, [] => ([], u)
  | u, a :: l => let r := walk (H (a.1, u, a.2.1)) l; (((a.1, u, a.2.1), a.2.2) :: r.1, r.2)
/-- A server's output: for each epoch the keys and the leaves, the new key and the old labels with values and proofs if a rotation
follows it, and two lookups of `x`, each with a key, value and proof for every generation and a path. -/
structure Run (S : Verifier Q R) (D N : Type) where
  (keys : ℕ → List S.PK) (leaves : ℕ → List (S.In × D)) (rows : ℕ → Option (S.PK × List (S.In × S.Out × S.Proof)))
  (x : S.In) (e e' : ℕ) (a a' : List (S.PK × S.Out × S.Proof) × Path S.In D N)
/-- Two points with one hash, or a break of the tree's hash. -/
abbrev Break (S : Verifier Q R) (D N : Type) := Point S × Point S ⊕ Merkle.Break (List S.PK) S.In D N
def Holds : Break S D N → Prop | .inl b => b.1 ≠ b.2 ∧ H b.1 = H b.2 | .inr b => T.Holds b
namespace Run
variable (o : Run S D N)
/-- All that clients and auditors verify. -/
def claims : List (Point S × S.Proof) := (walk H o.x o.a.1).1 ++ (walk H o.x o.a'.1).1 ++
  (List.range o.e').flatMap fun i => (o.rows i).toList.flatMap fun r => r.2.map fun c => ((r.1, c.1, c.2.1), c.2.2)
/-- The audit up to epoch `e'`. Between rotations the keys stay and the tree grows. A rotation adds one key, and moves each leaf
from its old label to the hash. -/
structure Audited : Prop where
  distinct : ∀ i ≤ o.e', ((o.leaves i).map (·.1)).Nodup
  grows : ∀ i < o.e', o.rows i = none → o.keys (i + 1) = o.keys i ∧ o.leaves i ⊆ o.leaves (i + 1)
  rotates : ∀ i < o.e', ∀ r ∈ o.rows i, o.keys (i + 1) = o.keys i ++ [r.1] ∧
    SameLeaves (find (o.leaves i)) (find (o.leaves (i + 1))) (r.2.map fun c => (c.1, H (r.1, c.1, c.2.1)))
/-- The path is for the last label, and leads with the keys of the lookup to the root of epoch `i`. -/
def Looks (i : ℕ) (a : List (S.PK × S.Out × S.Proof) × Path S.In D N) : Prop :=
  a.2.y = (walk H o.x a.1).2 ∧ T.Accepts (T.root (o.keys i) (o.leaves i)) (a.1.map (·.1)) a.2
def Passes : Prop := o.Audited H ∧ o.e ≤ o.e' ∧ o.Looks H T o.e o.a ∧ o.Looks H T o.e' o.a'
/-- An entry that the first lookup shows is shown by the second, and if only rotations lie between them the answers are equal. -/
def Agrees : Prop := (∀ v ∈ o.a.2.leaf, v ∈ o.a'.2.leaf) ∧ ((∀ i, o.e ≤ i → i < o.e' → o.rows i ≠ none) → o.a.2.leaf = o.a'.2.leaf)
def suspects : List (Break S D N) := ((o.claims H ×ˢ o.claims H).map fun c => .inl (c.1.1, c.2.1)) ++
  (T.against (o.keys o.e) (o.leaves o.e) (o.a.1.map (·.1)) [o.a.2] ++
    T.against (o.keys o.e') (o.leaves o.e') (o.a'.1.map (·.1)) [o.a'.2]).map .inr
end Run
variable (E : Env Q R) (B : Prog Q R (Run S D N))
/-- The server wins if each proof is accepted with its value, all checks pass, and the lookups disagree. -/
def forks : ℝ := E.Pr do
  let o ← B
  let refused ← anyOf (o.claims H) fun c => (· ≠ some c.1.2.2) <$> S.verify c.1.1 c.1.2.1 c.2
  pure (¬ refused ∧ o.Passes H T ∧ ¬ o.Agrees)
/-- Both finders run the server once and make no call of their own. This one prints the first two claims with one key and input
and two values, or `c₀` if there are none. -/
def twoProofs (c₀ : S.Claim × S.Proof) (_ : Unit) : Prog Q R (S.Claim × S.Proof) := (fun o =>
  ((o.claims H ×ˢ o.claims H).find? fun c => c.1.1.1 = c.2.1.1 ∧ c.1.1.2.1 = c.2.1.2.1 ∧ c.1.1.2.2 ≠ c.2.1.2.2).elim c₀
    fun c => ((c.1.1.1, c.1.1.2.1, c.1.2), c.2.2)) <$> B
def finder : Prog Q R (Option (Break S D N)) := (fun o => (o.suspects H T).find? (Holds H T)) <$> B
/-- **Presence and absence are preserved,** for any VRF and any keys, up to one fork of the VRF and a collision. -/
def Stays : Prop := ∀ (Q D N : Type) (R : Q → Type) (S : Verifier Q R) (H : Point S → S.In) (T : Tree (List S.PK) S.In D N)
    (E : Env Q R) (B : Prog Q R (Run S D N)) (c₀ : S.Claim × S.Proof),
  (T.Apart → Quantum.Tabled E (fun _ => true) →
    forks H T E B ≤ S.forks E (twoProofs H B c₀) + E.Pr ((·.isSome) <$> finder H T B)) ∧
  ∀ o k, Law.Calls o B k → Law.Calls o (twoProofs H B c₀ ()) k ∧ Law.Calls o (finder H T B) k
end Vrf.Transparency.Cascade
