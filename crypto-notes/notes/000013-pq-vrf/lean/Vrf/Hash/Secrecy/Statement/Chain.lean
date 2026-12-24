import Vrf.Hash.Delay.Statement.System
import Vrf.Hash.Statement.Schemes
/-! # The values of chain trees, and the simulator

Inner nodes of a tree of height h carry the numbers 1 to 2^h - 1, with the root 1 and the children 2 k and 2 k + 1 of k. The
leaf c has the number 2^h + c. The number 0 names a value that nothing uses. -/
noncomputable section
namespace Vrf.Hash.Secrecy
open Classical Common Vrf.Core Vrf.Hash.Delay
variable {X Msg T : Type} (e : Point Node Node Msg ↪ X) (s : ChainTree.Shape) (n : ℕ)

/-- One owner's values: seeds, inner nodes and the chain values x(c, j). -/
inductive Name (T : Type) | seed (t : T) | inner (k : Fin (2 ^ s.h)) | link (c : Fin (2 ^ s.h)) (j : Fin (s.L + 1))
instance [Fintype T] : Fintype (Name s T) := Fintype.ofSurjective
  (fun x : T ⊕ Fin (2 ^ s.h) ⊕ Fin (2 ^ s.h) × Fin (s.L + 1) => x.elim .seed (Sum.elim .inner fun y => .link y.1 y.2))
  fun | .seed t => ⟨.inl t, rfl⟩ | .inner k => ⟨.inr (.inl k), rfl⟩ | .link c j => ⟨.inr (.inr (c, j)), rfl⟩
/-- The node with the number k. A leaf is the head of its chain. -/
def tree (k : ℕ) : Name s T := if h : k < 2 ^ s.h then .inner ⟨k, h⟩ else .link (Fin.ofNat _ (k - 2 ^ s.h)) 0
/-- How seeds are derived. `up t` is the seed and index that give the seed t, if any, and `top c` those that give x(c, L). -/
structure Seeds (T : Type) where (up : T → Option (T × Fin (2 ^ 32))) (top : Fin (2 ^ s.h) → T × Fin (2 ^ 32)) (rank : T → ℕ)
abbrev Values (T : Type) := Fin n × Name s T → Node
abbrev Entry (Msg : Type) := Fin n × s.Pos × Msg
variable {s}
/-- The point of a value of one owner, with the names inside it. -/
def Seeds.source (D : Seeds s T) (v : Name s T → Node) : Name s T → Option (Point Node Node Msg × Set (Name s T))
  | .seed t => (D.up t).map fun p => (.secret (v (.seed p.1)) p.2, {.seed p.1})
  | .inner k => if k.1 = 0 then none else
      some (.parent (v (tree s (2 * k))) (v (tree s (2 * k + 1))), {tree s (2 * k), tree s (2 * k + 1)})
  | .link c j => if h : j.1 < s.L then some (.step (v (.link c ⟨j + 1, by omega⟩)), {.link c ⟨j + 1, by omega⟩})
      else some (.secret (v (.seed (D.top c).1)) (D.top c).2, {.seed (D.top c).1})
/-- Nodes and heads count as known from the start. All values differ. -/
def Seeds.family [Fintype T] (D : Seeds s T) : Family X (Fin n × Name s T) (Entry s n Msg) Node where
  hashed i := (D.source (Msg := Msg) (fun _ => 0) i.2).isSome
  rank | (_, .seed t) => D.rank t | (_, .link _ j) => Finset.univ.sup D.rank + 1 + (s.L - j)
       | (_, .inner k) => Finset.univ.sup D.rank + 2 + s.L + (2 ^ s.h - k)
  ins | .inl (u, a) => {i | i.1 = u ∧ ∃ p ∈ D.source (Msg := Msg) (fun _ => 0) a, i.2 ∈ p.2}
      | .inr (u, p, _) => {(u, tree s 1), (u, .link p.1 p.2.succ)}
  point | .inl (u, a), v => e ((D.source (fun b => v (u, b)) a).elim (.salt 0) (·.1))
        | .inr (u, p, m), v => e (.output (v (u, tree s 1)) (ix p.1) (ix (p.2 + 1)) (v (u, .link p.1 p.2.succ)) m)
  pub := {i | (∃ k, i.2 = .inner k) ∨ ∃ c, i.2 = .link c 0}
  good := Function.Injective
variable {n}
/-- The siblings of the leaf c, and the proof for a position. -/
def path (v : Values s n T) (u : Fin n) (c : ℕ) : List Node :=
  (List.range s.h).map fun l => v (u, tree s (2 ^ (s.h - l) + ((c / 2 ^ l) ^^^ 1)))
def proof (v : Values s n T) (u : Fin n) (p : s.Pos) : ChainTree.Proof := (v (u, .link p.1 p.2.succ), path v u p.1)

variable (s n)
/-- One seed for a key, as in the model. -/
def oneSeed : Seeds s Unit := ⟨fun _ => none, fun c => ((), ix c), fun _ => 0⟩
abbrev chainSystem (corrupt : Bool) := (ChainTree.scheme e s).system (ChainTree.users e s n corrupt)
/-- A proof shows one chain value, and a corruption the seed. -/
def chainLayout (corrupt : Bool) : Layout (chainSystem e s n corrupt) (Fin n × Name s Unit) where
  F := (oneSeed s).family e n
  out := Equiv.refl _
  pub v u := v (u, tree s 1)
  state v _ u := (v (u, .seed ()), v (u, .seed ()))
  shown l := {i | (∃ x : s.Pos × Msg, (.prove i.1 x (), true) ∈ l ∧ i.2 = .link x.1.1 x.1.2.succ) ∨
    ((.corrupt i.1, true) ∈ l ∧ i.2 = .seed ())}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x _, v => (some (proof v u x.1), ())
        | .corrupt u, v => if corrupt then some (v (u, .seed ())) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)
end Vrf.Hash.Secrecy
