import Mathlib
/-! # The Merkle prefix tree of ref.py

The hash is any fixed function, and a failure of it shows as a `Break` among listed points. -/
noncomputable section
namespace Vrf.Transparency.Merkle
open Classical

/-- What is hashed: the content of a leaf, a leaf at its label, a node, and the root with the generation's public key. -/
inductive Point (Pk Y D N : Type) | wrap (d : D) | leaf (y : Y) (w : N) | node (a b : N) | root (pk : Pk) (h : N)
/-- The hash, the value of an empty subtree, and the bits of a label from the top. -/
structure Tree (Pk Y D N : Type) where (hash : Point Pk Y D N → N) (zero : N) (bits : List (Y → Bool))
/-- A path for the label `y`: the leaf that it shows, or none and then the leaf at which it ends, if any. -/
structure Path (Y D N : Type) where (y : Y) (leaf : Option D) (sibs : List N) (other : Option (Y × N))
/-- Two points with one hash, or a point that hashes to the empty value. -/
inductive Break (Pk Y D N : Type) | clash (a b : Point Pk Y D N) | zero (a : Point Pk Y D N)
variable {Pk Y D N : Type}
/-- Each point of one list against each of the other, and each against the empty value. -/
def suspects (l l' : List (Point Pk Y D N)) : List (Break Pk Y D N) :=
  (l ×ˢ l').map (fun a => .clash a.1 a.2) ++ (l ++ l').map .zero
/-- The leaf at a label. -/
def find (l : List (Y × D)) (y : Y) : Option D := (l.find? (·.1 = y)).map (·.2)

namespace Tree
variable (T : Tree Pk Y D N)
def Holds : Break Pk Y D N → Prop | .clash a b => a ≠ b ∧ T.hash a = T.hash b | .zero a => T.hash a = T.zero
/-- The bits tell labels apart. -/
def Apart : Prop := ∀ y y', (∀ b ∈ T.bits, b y = b y') → y = y'
/-- `node` of ref.py, on the bits that are left. The third case does not occur for distinct labels. -/
def node : List (Y → Bool) → List (Y × D) → N
  | _, [] => T.zero
  | _, [a] => T.hash (.leaf a.1 (T.hash (.wrap a.2)))
  | [], _ => T.zero
  | b :: bs, l => T.hash (.node (node bs (l.filter (!b ·.1))) (node bs (l.filter (b ·.1))))
def root (pk : Pk) (l : List (Y × D)) : N := T.hash (.root pk (T.node T.bits l))
/-- `path` of ref.py. -/
def path (y : Y) : List (Y → Bool) → List (Y × D) → Path Y D N
  | _, [] => ⟨y, none, [], none⟩
  | _, [a] => if a.1 = y then ⟨y, some a.2, [], none⟩ else ⟨y, none, [], some (a.1, T.hash (.wrap a.2))⟩
  | [], _ => ⟨y, none, [], none⟩
  | b :: bs, l => let π := path y bs (l.filter (b ·.1 = b y)); { π with sibs := T.node bs (l.filter (b ·.1 ≠ b y)) :: π.sibs }
/-- The value at which the client starts, and the points that it hashes for it. -/
def bottom (π : Path Y D N) : N × List (Point Pk Y D N) := match π.leaf, π.other with
  | some d, _ => (T.hash (.leaf π.y (T.hash (.wrap d))), [.leaf π.y (T.hash (.wrap d)), .wrap d])
  | none, some o => (T.hash (.leaf o.1 o.2), [.leaf o.1 o.2])
  | none, none => (T.zero, [])
/-- `climbs` of ref.py: the value at the top, and all points hashed on the way. -/
def climb (π : Path Y D N) : List ((Y → Bool) × N) → N × List (Point Pk Y D N)
  | [] => T.bottom π
  | (b, s) :: l => let r := climb π l; let a := if b π.y then .node s r.1 else .node r.1 s; (T.hash a, a :: r.2)
def points (pk : Pk) (π : Path Y D N) : List (Point Pk Y D N) :=
  let r := T.climb π (T.bits.zip π.sibs); .root pk r.1 :: r.2
/-- The client accepts the path and the public key against the root. -/
def Accepts (root : N) (pk : Pk) (π : Path Y D N) : Prop := π.sibs.length ≤ T.bits.length ∧
  (π.leaf = none → ∀ o ∈ π.other, o.1 ≠ π.y) ∧ T.hash (.root pk (T.climb π (T.bits.zip π.sibs)).1) = root
/-- One of the paths is accepted and shows `v` at `y`. -/
def Shows (root : N) (pk : Pk) (πs : List (Path Y D N)) (y : Y) (v : Option D) : Prop :=
  ∃ π ∈ πs, T.Accepts root pk π ∧ π.y = y ∧ π.leaf = v
/-- Each path that a client took under `pk'`, against the true path for its label in the tree `l` under `pk`. -/
def against (pk : Pk) (l : List (Y × D)) (pk' : Pk) (πs : List (Path Y D N)) : List (Break Pk Y D N) :=
  πs.flatMap fun π => suspects (T.points pk' π) (T.points pk (T.path π.y T.bits l))
end Tree

/-- Under any root, audited or not, two accepted paths for one label show the same leaf or vacancy and the same public key. -/
def OneRoot : Prop := ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) (root : N) (pk pk' : Pk) (π π' : Path Y D N),
  T.Accepts root pk π → T.Accepts root pk' π' → π.y = π'.y → (∀ b ∈ suspects (T.points pk π) (T.points pk' π'), ¬ T.Holds b) →
  pk = pk' ∧ π.leaf = π'.leaf
/-- The true path is accepted, and shows what the tree holds. -/
def Complete : Prop := ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) (pk : Pk) (l : List (Y × D)) (y : Y), T.Apart → (l.map (·.1)).Nodup →
  T.Accepts (T.root pk l) pk (T.path y T.bits l) ∧ (T.path y T.bits l).y = y ∧ (T.path y T.bits l).leaf = find l y
/-- An accepted path shows the leaf or vacancy that the tree has, and its public key. -/
def Binds : Prop := ∀ (Pk Y D N : Type) (T : Tree Pk Y D N) (pk pk' : Pk) (l : List (Y × D)) (πs : List (Path Y D N)) (y : Y)
    (v : Option D), T.Apart → (l.map (·.1)).Nodup → T.Shows (T.root pk l) pk' πs y v → (∀ b ∈ T.against pk l pk' πs, ¬ T.Holds b) →
  pk' = pk ∧ v = find l y
end Vrf.Transparency.Merkle
