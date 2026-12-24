import Ledger.LazyOracleTerms
import Mathlib.Algebra.BigOperators.Expect
/-! The part of Theorem 7 (privacy for a fixed hash) that does not depend on the ledger: the games that
define the assumed PRF and preimage advantages, keyed programs, hybrids and the reductions. -/
namespace KeyedHops
open Hide Finset
open scoped BigOperators
def ind (b : Bool) : ℚ := if b then 1 else 0

/-! ## The premises -/
/-- a distinguisher asks a function at points of X -/
inductive Dist (X : Type) | ret (b : Bool) | ask (x : X) (k : Nat → Dist X)
variable {X : Type} [DecidableEq X]
def Dist.run (f : X → Nat) : Dist X → Bool | .ret b => b | .ask x k => (k (f x)).run f
/-- probability of 1 against a random function, sampled lazily -/
def Dist.lazy (N : Nat) : Dist X → (X → Option Nat) → ℚ
  | .ret b, _ => ind b
  | .ask x k, T => match T x with
    | some v => (k v).lazy N T | none => avg N fun v => (k v).lazy N (Function.update T x (some v))
/-- advantage against F with a uniform key -/
def adv (N : Nat) (F : Nat → X → Nat) (D : Dist X) : ℚ :=
  avg N (fun k => ind (D.run (F k))) - D.lazy N fun _ => none

/-! ## Keyed programs -/
variable {τ ν : Type} [DecidableEq τ] [DecidableEq ν]
/-- a word, a seed, a hash, or the node c: a hash under a key, with its other arguments -/
inductive KT (τ ν : Type) | w (n : Nat) | atom (c : ν) | h (t : τ) (a : List (KT τ ν))
  | k (c : ν) (t : τ) (key : KT τ ν) (a : List (KT τ ν))
def KT.name : KT τ ν → Option ν | .atom c => some c | .k c .. => some c | _ => none
def KT.under (x : KT τ ν) (S : List ν) : Bool := x.name.any (· ∈ S)
/-- read a value; or raise the flag (output 1) if two values agree -/
inductive Pg (τ ν : Type) | ret (b : Bool) | val (x : KT τ ν) (k : Nat → Pg τ ν) | neq (x y : KT τ ν) (k : Pg τ ν)
variable (H : τ → List Nat → Nat) (pos : τ → Nat)
/-- the calls under a key, as a function of tag and other arguments; pos t is the place of the key -/
def keyed (k : Nat) (x : τ × List Nat) : Nat := H x.1 (x.2.take (pos x.1) ++ k :: x.2.drop (pos x.1))
mutual
/-- the hybrid in which the functions of the keys in S are replaced: their outputs are ρ c -/
def KT.ev (S : List ν) (ρ : ν → Nat) : KT τ ν → Nat
  | .w n => n | .atom c => ρ c | .h t a => H t (KT.evs S ρ a)
  | .k c t key a => if key.under S then ρ c else keyed H pos (key.ev S ρ) (t, KT.evs S ρ a)
def KT.evs (S : List ν) (ρ : ν → Nat) : List (KT τ ν) → List Nat
  | [] => [] | x :: a => x.ev S ρ :: KT.evs S ρ a
end
def Pg.run (S : List ν) (ρ : ν → Nat) : Pg τ ν → Bool
  | .ret b => b | .val x k => (k (x.ev H pos S ρ)).run S ρ
  | .neq x y k => x.ev H pos S ρ = y.ev H pos S ρ || k.run S ρ
def game [Fintype ν] (N : Nat) (S : List ν) (p : Pg τ ν) : ℚ :=
  𝔼 ρ : ν → Fin N, ind (p.run H pos S fun c => ρ c)

/-! ## The reduction at the turn of key K -/
/-- calls under K, each with the name of its node; tests of words against K; reads of own coins -/
inductive Qt (ν X : Type) | ret (b : Bool) | call (c : ν) (x : X) (k : Nat → Qt ν X) | test (w : Nat) (k : Qt ν X)
  | read (c : ν) (k : Nat → Qt ν X)
variable (S : List ν) (K : ν)
mutual
def KT.q : KT τ ν → (Nat → Qt ν (τ × List Nat)) → Qt ν (τ × List Nat)
  | .w n, f => f n | .atom c, f => .read c f | .h t a, f => KT.qs a fun v => f (H t v)
  | .k c t key a, f => if key.under S then .read c f else if key.name = some K then KT.qs a fun v => .call c (t, v) f
      else key.q fun u => KT.qs a fun v => f (keyed H pos u (t, v))
def KT.qs : List (KT τ ν) → (List Nat → Qt ν (τ × List Nat)) → Qt ν (τ × List Nat)
  | [], f => f [] | x :: a, f => x.q fun u => KT.qs a fun v => f (u :: v)
end
def Pg.q : Pg τ ν → Qt ν (τ × List Nat)
  | .ret b => .ret b | .val x k => x.q H pos S K fun v => (k v).q
  | .neq x y k => if x.name = some K then y.q H pos S K fun v => .test v k.q
      else if y.name = some K then x.q H pos S K fun v => .test v k.q
      else x.q H pos S K fun u => y.q H pos S K fun v => if u = v then .ret true else k.q
/-- a test of w is made by one hash: does w, as a key, give y at the extra point? -/
def Qt.dist (g : Nat → Bool) (ρ : ν → Nat) : Qt ν X → Dist X
  | .ret b => .ret b | .call _ x k => .ask x fun v => (k v).dist g ρ
  | .test w k => if g w then .ret true else k.dist g ρ | .read c k => (k (ρ c)).dist g ρ
/-- the distinguisher: its coins are ρ, and it makes one more call, at x₀ -/
def Pg.red (ρ : ν → Nat) (x₀ : τ × List Nat) (p : Pg τ ν) : Dist (τ × List Nat) :=
  .ask x₀ fun y => (p.q H pos S K).dist (fun w => keyed H pos w x₀ = y) ρ

/-! ## What a program must meet at the turn of K -/
/-- x is K, and is an atom or an output already replaced -/
def KT.IsKey : KT τ ν → Prop | .atom c => c = K | .k c _ key _ => c = K ∧ key.under S | _ => False
mutual
/-- where K is used as a key, outside functions already replaced, it is uniform -/
def KT.Free : KT τ ν → Prop
  | .w _ => True | .atom _ => True | .h _ a => KT.Frees a
  | .k _ _ key a => key.under S ∨ KT.Frees a ∧ (key.IsKey S K ∨ key.name ≠ some K ∧ key.Free)
def KT.Frees : List (KT τ ν) → Prop | [] => True | x :: a => x.Free ∧ KT.Frees a
end
def Pg.Free : Pg τ ν → Prop
  | .ret _ => True | .val x k => x.Free S K ∧ ∀ v, (k v).Free
  | .neq x y k => (x.IsKey S K ∧ y.Free S K ∨ x.name ≠ some K ∧ x.Free S K ∧
      (y.IsKey S K ∨ y.name ≠ some K ∧ y.Free S K)) ∧ k.Free
def Qt.NoUse : Qt ν X → Prop | .ret _ => True | .read _ k => ∀ v, (k v).NoUse | _ => False
def Qt.NoRead : Qt ν X → Prop
  | .ret _ => True | .read c k => c ≠ K ∧ ∀ v, (k v).NoRead | .call _ _ k => ∀ v, (k v).NoRead | .test _ k => k.NoRead
/-- no run both reads K and calls or tests it (a shown rcm is skipped) -/
def Qt.Sep : Qt ν X → Prop
  | .read c k => ∀ v, if c = K then (k v).NoUse else (k v).Sep | q => q.NoRead K
/-- at most Q tests; x₀ is never called; names and inputs of calls match one to one; no name is both
read and called (l: calls and reads so far, with their answers) -/
def Qt.Ok (x₀ : X) : Qt ν X → Nat → List (ν × Option X × Nat) → Prop
  | .ret _, _, _ => True
  | .call c x k, Q, l => x ≠ x₀ ∧ (∀ e ∈ l, e.1 = c ↔ e.2.1 = some x) ∧
      ∀ v, (∀ e ∈ l, e.1 = c → e.2.2 = v) → (k v).Ok x₀ Q ((c, some x, v) :: l)
  | .read c k, Q, l => (∀ e ∈ l, e.1 = c → e.2.1 = none) ∧
      ∀ v, (∀ e ∈ l, e.1 = c → e.2.2 = v) → (k v).Ok x₀ Q ((c, none, v) :: l)
  | .test _ k, Q, l => 0 < Q ∧ k.Ok x₀ (Q - 1) l
end KeyedHops
