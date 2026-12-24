import Validator.ValidatorParts.Back
import Validator.ValidatorParts.LagrangeHelpers
/-! The closer: provers as data, rounds of degree 2, the walk beside the verifier. -/
namespace ByteValidator
open SealLevels
/-- A tree to commit: level, width, bytes of a column, columns; the same in runs of 2^m. -/
structure Tb where
  (l N nb : Nat) (col : Nat → Str) (m : Nat) (run : Nat → Array Str)
inductive PP (α : Type) | pure (a : α) | send (s : Str) (k : Unit → PP α) | round (k : V → PP α) | root (t : Tb) (k : Unit → PP α)
namespace PP
variable {α β : Type}
def bind : PP α → (α → PP β) → PP β
  | pure a, f => f a
  | send s k, f => send s fun u => (k u).bind f
  | round k, f => round fun c => (k c).bind f
  | root t k, f => root t fun u => (k u).bind f
def say (w : V) (k : Unit → PP α) : PP α := send (w.toList.flatMap F.bytes) k
/-- p, and then f on what the verifier e holds at that point (parts with words and rounds only). -/
def along {γ : Type} [Inhabited γ] (f : α → β → PP γ) : XP α → PP β → PP γ
  | .pure a, pure b => f a b
  | .send n c k, send s k' => send s fun u => along f (k (wl n (s ++ zero c)).toArray) (k' u)
  | .round _ _ _ _ k, round k' => round fun c => along f (k c) (k' c)
  | _, _ => pure default
/-- Entries 2i, 2i + 1 on the line at x. -/
def fold (x : F) (a : V) : V := tab (a.size / 2) fun i => let u := a[2 * i]!; u + x * (u + a[2 * i + 1]!)
/-- The words of a sum round on Σ a_i b_i. -/
def ipMsg (a b : V) : V := let h := a.size / 2
  #[sum h fun i => a[2 * i]! * b[2 * i]!, sum h fun i => (a[2 * i]! + a[2 * i + 1]!) * (b[2 * i]! + b[2 * i + 1]!)]
/-- n sum rounds, lowest bit first; io reads coins, oi writes words. -/
def ips (io oi : F → F) : Nat → V → V → PP (V × V)
  | 0, a, b => pure (a, b)
  | n + 1, a, b => say ((ipMsg a b).map oi) fun _ => round fun c => let x := io c[0]!; ips io oi n (fold x a) (fold x b)
/-- The inverse of the linear map with images im; a theorem checks it. -/
def invLin (im : List Nat) : List Nat := ((List.range 128).foldl (fun (s : List Nat × List Nat) j => match s.2.partition (·.testBit j) with
  | (p :: l, o) => (s.1.map (fun r => if r.testBit j then r ^^^ p else r) ++ [p], l.map (· ^^^ p) ++ o)
  | _ => s) ([], im.zipIdx.map fun z => z.1 + 2 ^ (128 + z.2))).1.map (· >>> 128)
def TFI : Array V := mkLin ((invLin TFN).map F.ofNat).toArray
def tfi (x : F) : F := appLin TFI x
end PP
end ByteValidator
