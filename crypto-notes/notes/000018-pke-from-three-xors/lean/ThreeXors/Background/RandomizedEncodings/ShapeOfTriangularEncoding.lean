import Foundations.Program.PathSum
import Foundations.Extra

/-! # What is needed of the encoding of Ishai and Kushilevitz

Lemma 12.35 encodes a branching program with the nodes 0, …, B by multiplying its matrix of edge labels by random
triangular matrices. This file states what the proof uses of that encoding, and `TriangularEncoding` constructs it.

There is one entry and one coin for each pair of nodes, and one more entry, the corner. Each entry is its own coin, or
for the corner a mask, plus products of an edge label or a constant with at most two coins (`TriEnc`). Those coins must
belong to earlier entries, so that all entries but the corner are uniform, and decoding must give the path sum plus the
mask (`TriEnc.Spec`). -/

open scoped Classical

noncomputable section

namespace Pke

/-- The type of ordered pairs of nodes. -/
abbrev Pair (B : ℕ) : Type := Fin (B + 1) × Fin (B + 1)

/-- The index set of the entries: all pairs of nodes, together with the corner. -/
abbrev Entry (B : ℕ) : Type := Option (Pair B)

/-- The path sum of the non-corner entries, omitting the edge from the first node to the last. -/
def triBody {B : ℕ} (w : Pair B → F2) : F2 := pathSum fun u v => if u = 0 ∧ v = Fin.last B then 0 else w (u, v)

/-- The decoder adds the corner to the path sum of the remaining entries. -/
def triDec {B : ℕ} (y : Entry B → F2) : F2 := y none + triBody fun p => y (some p)

/-- The shape of an encoding of degree 3. The entry o has one term for each pair t of nodes, and the fields name the
three factors of that term: an edge label or a constant, and two coins, each of which may be absent. -/
structure TriEnc (B : ℕ) where
  /-- The order of the entries, and so of their coins. -/
  rank : Entry B → ℕ
  /-- The edge label in the term, if there is one. -/
  lab : Entry B → Pair B → Option (Pair B)
  /-- The constant factor, used when the term has no edge label. -/
  cst : Entry B → Pair B → F2
  /-- The first coin in the term, if there is one. -/
  co1 : Entry B → Pair B → Option (Pair B)
  /-- The second coin in the term, if there is one. -/
  co2 : Entry B → Pair B → Option (Pair B)

namespace TriEnc

variable {B : ℕ} (T : TriEnc B)

/-- The value of one term of an entry under the labels `L` and the coins `g`. -/
def term (L g : Pair B → F2) (o : Entry B) (t : Pair B) : F2 :=
  (T.lab o t).elim (T.cst o t) L * (T.co1 o t).elim 1 g * (T.co2 o t).elim 1 g

/-- The values of the entries under the labels `L`, the coins `g` and the corner mask `y`. -/
def entry (L g : Pair B → F2) (y : F2) (o : Entry B) : F2 := o.elim y g + ∑ t, T.term L g o t

/-- A coin appears only in terms of entries of larger rank, and the decoder outputs the path sum plus the mask. -/
structure Spec : Prop where
  rank_co1 : ∀ o t c, T.co1 o t = some c → T.rank (some c) < T.rank o
  rank_co2 : ∀ o t c, T.co2 o t = some c → T.rank (some c) < T.rank o
  dec_entry : ∀ L g y, triDec (T.entry L g y) = pathSum (fun u v => L (u, v)) + y

end TriEnc

/-- For each number of nodes there is an encoding that meets these requirements. -/
def TriangularEncodingsExist : Prop := ∀ B, ∃ T : TriEnc B, T.Spec

end Pke
