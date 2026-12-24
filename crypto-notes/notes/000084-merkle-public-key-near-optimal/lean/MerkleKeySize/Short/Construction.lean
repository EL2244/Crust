import MerkleKeySize.Background.Encoding
import MerkleKeySize.Background.Queries

/-!
# A scheme with a short public key (Construction 6.1)

The oracle holds a table of bits. Alice picks a row, and publishes the number of ones in each of its segments. Bob reads
some secret columns in every row, and turns "these bits have the published counts and agree with what I read" into one
random linear equation modulo `p`. He lays its terms out on a layered graph under random masks, and seals each edge in a
Merkle puzzle. Alice opens the path that spells her row, and her labels add up to the mask that unlocks the key.
-/

noncomputable section
namespace MerkleKeySize
open Cryptography Finset

/-- The parameters of the short-key scheme. A segment has `n = (32 u)²` bits, a row has `c` segments, a puzzle costs `D`
queries, and labels are residues modulo `p`. -/
structure Short where
  (u c D p : ℕ)
  [u_ne_zero : NeZero u]
  [c_ne_zero : NeZero c]
  [D_ne_zero : NeZero D]
  [p_prime : Fact p.Prime]

namespace Short
attribute [instance] u_ne_zero c_ne_zero D_ne_zero p_prime
variable (P : Short) (Key : Type)

/-! ## The table -/

/-- The square root of `n`. -/
def root : ℕ := 32 * P.u
def n : ℕ := P.root ^ 2
/-- The number of columns. -/
def a : ℕ := P.c * P.n
/-- The number of rows. -/
def N : ℕ := P.D * P.root
/-- The number of columns that Bob draws. -/
def samples : ℕ := 64 * P.c * P.root
/-- The number of nodes in a layer. -/
def width : ℕ := P.n ^ 3
/-- The parties' budget of queries. -/
def W : ℕ := 68 * P.c * P.n * P.D

instance : NeZero P.root := inferInstanceAs (NeZero (32 * P.u))
instance : NeZero P.n := inferInstanceAs (NeZero (P.root ^ 2))
instance : NeZero P.a := inferInstanceAs (NeZero (P.c * P.n))
instance : NeZero P.N := inferInstanceAs (NeZero (P.D * P.root))
instance : NeZero P.width := inferInstanceAs (NeZero (P.n ^ 3))

abbrev F : Type := ZMod P.p
abbrev Row : Type := Fin P.N
abbrev Column : Type := Fin P.a
abbrev Table : Type := P.Row → P.Column → Bool
abbrev Counts : Type := Fin P.c → Fin (P.n + 1)

/-- The column that is at a given place of a given segment. -/
def column : Fin P.c × Fin P.n ≃ P.Column := finProdFinEquiv

variable {P} in
def segment (i : P.Column) : Fin P.c := (P.column.symm i).1

variable {P} in
/-- The number of ones in each segment. -/
def counts (z : P.Column → Bool) : P.Counts := fun k =>
  ⟨#{t | z (P.column (k, t))}, Nat.lt_succ_of_le ((card_le_univ _).trans (Fintype.card_fin _).le)⟩

/-! ## The graph -/

abbrev Position : Type := ZMod P.width
abbrev Node : Type := Fin (P.a + 1) × P.Position

inductive Edge
  /-- The edge from row `j` into layer 0. -/
  | start (j : P.Row)
  /-- The edge for the bit `z` from the node `x` of layer `i` into the next layer. -/
  | step (i : P.Column) (x : P.Position) (z : Bool)
  deriving DecidableEq, Fintype

/-- The head and the label of every edge. -/
abbrev Graph : Type := P.Edge → P.Position × P.F

/-- The coefficients `α` of the segments and `β` of the columns. -/
abbrev Coefficients : Type := (Fin P.c → P.F) × (P.Column → P.F)
abbrev Masks : Type := P.Node → P.F

section
variable {P}

/-- The layer that the edge leads into. -/
def Edge.layer : P.Edge → Fin (P.a + 1)
  | .start _ => 0
  | .step i _ _ => i.succ

def Edge.tailMask (φ : P.Masks) : P.Edge → P.F
  | .start _ => 0
  | .step i x _ => φ (i.castSucc, x)

/-- The term that an edge contributes to Bob's test. The public key is `y`, and `M` is what he read in the columns `C`. -/
def term (y : P.Counts) (C : Finset P.Column) (M : P.Row → C → Bool) (αβ : P.Coefficients) : P.Edge → P.F
  | .start j => -∑ k, αβ.1 k * (y k : ℕ) - ∑ i : C, αβ.2 i * (M j i).toNat
  | .step i _ z => z.toNat * (αβ.1 (segment i) + if i ∈ C then αβ.2 i else 0)

/-- An edge is labelled with its term, plus the mask at its head, minus the mask at its tail. -/
def masked (term : P.Edge → P.F) (φ : P.Masks) (heads : P.Edge → P.Position) : P.Graph :=
  fun e => (heads e, term e + φ (e.layer, heads e) - e.tailMask φ)

/-- Walk from row `j` along the bits `z` as far as a given layer, asking for one edge at a time. The result is the node that
is reached and the sum of the labels. -/
def walk (j : P.Row) (z : P.Column → Bool) : Fin (P.a + 1) → QueryAlg P.Edge (P.Position × P.F) (P.Position × P.F) :=
  Fin.induction (.query (.start j)) fun i soFar => do
    let here ← soFar
    let edge ← .query (.step i here.1 (z i))
    return (edge.1, here.2 + edge.2)

end

/-! ## The scheme -/

inductive Point
  | row (j : P.Row) (i : P.Column)
  | edge (e : P.Edge) (d : Fin P.D)
  | «end» (x : P.Position) (h : P.F)
  deriving DecidableEq, Fintype

@[ext] structure Value where
  bit : Bool
  tag : P.F
  pad : P.Position × P.F
  string : Key

/-- For each edge, a tag and the padded head and label. For each node of the last layer, an encryption of the key. -/
abbrev Ciphertext : Type := (P.Edge → P.F × P.Position × P.F) × (P.Position → Key)

/-- Bob's coins, apart from the shared key. -/
structure Coins where
  solutions : P.Edge → Fin P.D
  columns : Fin P.samples → P.Column
  heads : P.Edge → P.Position
  coefficients : P.Coefficients
  masks : P.Masks

def Coins.ofTuple :
    (P.Edge → Fin P.D) × (Fin P.samples → P.Column) × (P.Edge → P.Position) × P.Coefficients × P.Masks ≃ P.Coins where
  toFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  invFun ω := (ω.solutions, ω.columns, ω.heads, ω.coefficients, ω.masks)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite P.Coins := .of_equiv _ (Coins.ofTuple P)
instance : Nonempty P.Coins := (Coins.ofTuple P).symm.nonempty

variable [Fintype Key] [AddCommGroup Key]

instance : Finite (P.Value Key) :=
  .of_injective (fun v => (v.bit, v.tag, v.pad, v.string)) fun _ _ h => by simpa [Value.ext_iff] using h
instance : Nonempty (P.Value Key) := ⟨⟨false, 0, 0, 0⟩⟩

variable {P Key} in
/-- Try every solution of the edge's puzzle, and subtract the pad of one whose tag fits. -/
def openEdge (ct : P.Ciphertext Key) (e : P.Edge) : QueryAlg P.Point (P.Value Key) (P.Position × P.F) := do
  let v ← queryAll (Point.edge e)
  return (ct.1 e).2 - (v (Classical.epsilon fun d => (v d).tag = (ct.1 e).1)).pad

/-- **Construction 6.1.** -/
abbrev scheme : KEM P.Counts (P.Ciphertext Key) Key where
  Point := P.Point
  Value := P.Value Key
  AliceCoins := P.Row
  BobCoins := P.Coins × Key
  SecretKey := P.Row × (P.Column → Bool)
  gen j := do
    let row ← queryAll (Point.row j)
    return (counts fun i => (row i).bit, j, fun i => (row i).bit)
  enc y := fun (ω, K) => do
    let C := univ.image ω.columns
    let read ← queryAll fun cell : P.Row × C => Point.row cell.1 cell.2
    let graph := masked (term y C (fun j i => (read (j, i)).bit) ω.coefficients) ω.masks ω.heads
    let puzzle ← queryAll fun e => Point.edge e (ω.solutions e)
    let lock ← queryAll fun x => Point.end x (ω.masks (Fin.last _, x))
    return ((fun e => ((puzzle e).tag, (puzzle e).pad + graph e), fun x => K + (lock x).string), some K)
  dec := fun (j, z) ct => do
    let last ← (walk j z (Fin.last _)).subst (openEdge ct)
    let lock ← .query (Point.end last.1 last.2)
    return some (ct.2 last.1 - lock.string)

end Short
end MerkleKeySize
