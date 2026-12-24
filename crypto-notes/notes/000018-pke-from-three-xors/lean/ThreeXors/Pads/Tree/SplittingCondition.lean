import ThreeXors.ThinTables.Windows.SetSystems
import Foundations.Circuit.ClassW
import Foundations.Math.Growth

/-! # Splitting at a node

What an inner node of the tree must provide (`IsSplit`; Definition 18.11, as Lemma 18.12 uses it). With the coordinates
on the node's path set to zero, each table of an array is a sum of products at prescribed cuts, plus leftovers that are
blind to the paths one step deeper. The file also has the size bounds on a signature (`Codes.Small`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Finset

/-- Size bounds on a signature: at most `m` regions, fewer than `m` parts, at most `2 ^ u` region codes, chunks and
partitions, and at most `2 ^ (N * u)` bipartitions. For `N = 1` this is "(m, u)-small" in Definition 18.1. -/
structure Codes.Small (C : Codes) (m N u : ℕ) : Prop where
  area : Fintype.card C.Area ≤ m
  cell : Fintype.card C.Cell < m
  region : Fintype.card C.Region ≤ 2 ^ u
  chunk : Fintype.card C.Chunk ≤ 2 ^ u
  part : Fintype.card C.Part ≤ 2 ^ u
  plain : Fintype.card C.Plain ≤ 2 ^ (N * u)

variable {Nd : Type} {C : Codes} {X A B Key : Type}

namespace System

variable [Fintype X] [DecidableEq X] [Bits Key] (σ : System Nd C X)

/-- Splitting at the node `ν`. Read at points that vanish on `D` and on the path, the array `f` equals the sum
of the products `P j * Q j` plus tables independent of `D` and of a path one step longer. Here `P j` is
independent of `D` and of the part of the set of `ν` outside `S j`, while `Q j` is independent of `D` and
of the part inside `S j`; both have size `s` in the key. -/
structure IsSplit {J : Type} [Fintype J] (f : A → B → Key → Table X) (s : ℕ) (ν : Nd) (D : Finset X)
    (S : J → Finset X) (P : J → A → Key → Table X) (Q : J → B → Key → Table X) : Prop where
  left_mem : ∀ j al k, P j al k ∈ Bl (D ∪ (σ.la ν \ S j))
  right_mem : ∀ j be k, Q j be k ∈ Bl (D ∪ (σ.la ν ∩ S j))
  left_circ : ∀ j al, HasCirc (P j al) s
  right_circ : ∀ j be, HasCirc (Q j be) s
  /-- What the products leave over is a sum of tables blind to the paths of nodes one level deeper. -/
  rest_mem : ∀ al be k, (fun x => f al be k (zeroOn (D ∪ σ.path ν) x)) + ∑ j, P j al k * Q j be k ∈
    ⨆ (ν' : Nd) (_ : σ.depth ν' = σ.depth ν + 1), Bl (D ∪ σ.path ν')

end System

end Pke.Keys
