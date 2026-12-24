import Vrf.Transparency.Statement.Rotatable
import Vrf.Transparency.Statement.Finder
import Vrf.Transparency.Statement.Merkle
/-! # Rotatable permutations: entries stay, and one root gives one answer (section 2)

`Pk` is a public key as it is published and hashed into roots, and `pub` adds its hashes, which are any fixed functions. The check
of parities is part of `Labelling.rel`. The input `u` is the hashed or padded name. -/
noncomputable section
namespace Vrf.Transparency.Agreement
open Classical Common Vrf.Nizk Merkle
variable {G₀ G U Y Key Pub Pk D N Z P K : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
  (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N)

/-- A client accepts the public key and the path for `u`: a direct proof shows the label, and the path leads to the root. -/
def Looks (shown : List (Says U Y Pub)) (root : N) (u : U) (a : Pk × Path Y D N) : Prop :=
  (∃ l, .direct (pub a.1) l ∈ shown ∧ (u, a.2.y) ∈ l) ∧ T.Accepts root a.1 a.2
/-- Two keys for one public key, or a break of the tree's hash. -/
abbrev Break (Key Pk Y D N : Type) := Pk × Key × Key ⊕ Merkle.Break Pk Y D N
def Holds : Break Key Pk Y D N → Prop
  | .inl b => b.2.1 ≠ b.2.2 ∧ L.opens (pub b.1) b.2.1 ∧ L.opens (pub b.1) b.2.2
  | .inr b => T.Holds b
def pairs (pks : List Pk) (ks : List Key) : List (Break Key Pk Y D N) := (pks ×ˢ ks ×ˢ ks).map .inl

/-! ## One root, with no audit -/
structure Twice (U Y Pub Pk D N P : Type) where
  (proofs : List (Says U Y Pub × P)) (root : N) (u : U) (a a' : Pk × Path Y D N)
namespace Twice
variable (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V)) (B : World R V (Twice U Y Pub Pk D N P))
/-- The server wins if both lookups are accepted and show different leaves. -/
def forks : ℝ := wins Γ E B (·.proofs) fun o => Looks pub T (o.proofs.map (·.1)) o.root o.u o.a ∧
  Looks pub T (o.proofs.map (·.1)) o.root o.u o.a' ∧ o.a.2.leaf ≠ o.a'.2.leaf
def finder : World R V (Option (Break Key Pk Y D N)) := Transparency.finder Γ B (·.proofs) (fun o w =>
  pairs [o.a.1] (keys w) ++ (suspects (T.points o.a.1 o.a.2) (T.points o.a'.1 o.a'.2)).map .inr) (Holds L pub T)
end Twice
/-- Two lookups of one input against one root give one answer. -/
def OneAnswer : Prop := ∀ (G₀ G U Y Key Pub Pk D N Z P K : Type) (R₀ : G₀ → Type) (R : G → Type) (V : Z → Type)
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V))
    (B : World R V (Twice U Y Pub Pk D N P)),
  let X : Trier R V _ _ P K _ := extractor B (·.proofs)
  ((∀ z, Γ.set Γ.start z = none) →
    Twice.forks L pub T Γ E B ≤ Γ.simExt E X + E.Pr ((·.isSome) <$> Twice.finder L pub T Γ B)) ∧
  FinderCosts Γ B (·.proofs.length) 0 X (Twice.finder L pub T Γ B) 0

/-! ## Audited epochs -/
/-- A server's output: for each epoch the public key, the leaves and the root, the rows if a rotation follows it, all proofs, and
two lookups of one input. -/
structure Run (U Y Pub Pk D N P : Type) where
  (pk : ℕ → Pk) (leaves : ℕ → List (Y × D)) (root : ℕ → N) (rows : ℕ → Option (List (Y × Y))) (proofs : List (Says U Y Pub × P))
  (u : U) (e e' : ℕ) (a a' : Pk × Path Y D N)
namespace Run
variable (o : Run U Y Pub Pk D N P)
/-- The audit up to epoch `e'`. Between rotations the key stays and the tree grows. At a rotation the rows list the old and the new
labels with the same leaves, and each row is in a shard that was proved. -/
structure Audited (shown : List (Says U Y Pub)) : Prop where
  distinct : ∀ i ≤ o.e', ((o.leaves i).map (·.1)).Nodup
  root : ∀ i ≤ o.e', o.root i = T.root (o.pk i) (o.leaves i)
  grows : ∀ i < o.e', o.rows i = none → o.pk (i + 1) = o.pk i ∧ o.leaves i ⊆ o.leaves (i + 1)
  rotates : ∀ i < o.e', ∀ rows ∈ o.rows i, SameLeaves (find (o.leaves i)) (find (o.leaves (i + 1))) rows ∧
    ∀ r ∈ rows, ∃ l, .rotate (pub (o.pk i)) (pub (o.pk (i + 1))) l ∈ shown ∧ r ∈ l
def Passes (shown : List (Says U Y Pub)) : Prop := o.Audited pub T shown ∧ o.e ≤ o.e' ∧
  Looks pub T shown (o.root o.e) o.u o.a ∧ Looks pub T shown (o.root o.e') o.u o.a'
/-- An entry that the first lookup shows is shown by the second, and if only rotations lie between them the answers are equal. -/
def Agrees : Prop := (∀ v ∈ o.a.2.leaf, v ∈ o.a'.2.leaf) ∧ ((∀ i, o.e ≤ i → i < o.e' → o.rows i ≠ none) → o.a.2.leaf = o.a'.2.leaf)
def suspects (ks : List Key) : List (Break Key Pk Y D N) := pairs ((List.range (o.e' + 1)).map o.pk) ks ++
  (T.against (o.pk o.e) (o.leaves o.e) o.a.1 [o.a.2] ++ T.against (o.pk o.e') (o.leaves o.e') o.a'.1 [o.a'.2]).map .inr
variable (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V)) (B : World R V (Run U Y Pub Pk D N P))
/-- The server wins if the audit passes, both lookups are accepted, and they disagree. -/
def forks : ℝ := wins Γ E B (·.proofs) fun o => o.Passes pub T (o.proofs.map (·.1)) ∧ ¬ o.Agrees
def finder : World R V (Option (Break Key Pk Y D N)) :=
  Transparency.finder Γ B (·.proofs) (fun o w => o.suspects T (keys w)) (Holds L pub T)
end Run
/-- For a labelling that is one to one under each key, entries stay across epochs and rotations. -/
def Stays : Prop := ∀ (G₀ G U Y Key Pub Pk D N Z P K : Type) (R₀ : G₀ → Type) (R : G → Type) (V : Z → Type)
    (L : Labelling R₀ U Y Key Pub) (pub : Pk → Pub) (T : Tree Pk Y D N) (Γ : System L.rel V P K) (E : Env (G ⊕ Z) (Two R V))
    (B : World R V (Run U Y Pub Pk D N P)),
  let X : Trier R V _ _ P K _ := extractor B (·.proofs)
  ((∀ k p, (L.label k p).Injective) → T.Apart → (∀ z, Γ.set Γ.start z = none) →
    Run.forks L pub T Γ E B ≤ Γ.simExt E X + E.Pr ((·.isSome) <$> Run.finder L pub T Γ B)) ∧
  FinderCosts Γ B (·.proofs.length) 0 X (Run.finder L pub T Γ B) 0
/-- Both rotatable permutations are such labellings. -/
def OneToOne : Prop :=
  (∀ (Key S F : Type) [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm F) k p,
    ((Alternating.labelling (S := S) E).label k p).Injective) ∧
  ∀ (X Key S B : Type) [AddCommGroup B] [Fintype B] [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] (E : Key → Equiv.Perm B)
    (d : Block.Padding X B) k p, ((Block.labelling (S := S) E d).label k p).Injective
end Vrf.Transparency.Agreement
