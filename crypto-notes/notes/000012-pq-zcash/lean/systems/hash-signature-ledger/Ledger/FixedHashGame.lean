import Ledger.PrfAndPreimageGames
/-! fixed_hash_bound: the first game of a play for a fixed H. Leak steers; drawn nodes get their values in the hybrid;
a test that Leak answers by term is repeated on values and raises the flag. -/
namespace KeyedHops
open Hide
variable {τ ν : Type} [DecidableEq τ] [DecidableEq ν]
/-- val: a draw, flagged if the value was seen; pre: an answer of H is a drawn word;
stop: an unshown node opens to a word seen before -/
inductive G1 (τ ν : Type) | ret (b : Bool) | val (x : KT τ ν) (seen : Finset Nat) (k : Nat → G1 τ ν)
  | neq (x y : KT τ ν) (k : G1 τ ν) | pre (p : K τ Nat) | stop
/-- output 1 if the play outputs b or the flag is up -/
def G1.pg (b : Bool) : G1 τ ν → Pg τ ν
  | .ret a => .ret (a = b) | .val x s k => .val x fun v => if v ∈ s then .ret true else (k v).pg b
  | .neq x y k => .neq x y (k.pg b) | _ => .ret true
/-- pos: place of the key; kd: tags with a key; sel: the argument that parts two calls under one key;
atom, nm: names of seeds and of the i-th node -/
structure Tbl (τ ν : Type) where
  (pos : τ → Nat) (kd : τ → Bool) (sel : τ → Option Nat) (atom : Nat → ν) (nm : Nat → τ → List Ref → ν)
variable (B : Tbl τ ν) (H : τ → List Nat → Nat)
def om (s : Nat → Nat) : K τ Nat → Nat | .atom i => s i | .call t a => H t a
abbrev Gam (τ ν : Type) := List (KT τ ν)
def kt (Γ : Gam τ ν) : Ref → KT τ ν | .w n => .w n | .s i => Γ.getD i (.w 0)
def mkT (Γ : Gam τ ν) : K τ Ref → KT τ ν
  | .atom i => .atom (B.atom i)
  | .call t a => match B.kd t, a[B.pos t]? with
    | true, some (.s j) => .k (B.nm Γ.length t a) t (kt Γ (.s j)) ((a.eraseIdx (B.pos t)).map (kt Γ))
    | _, _ => .h t (a.map (kt Γ))
def ans (σ : St τ) (p : K τ Nat) : Nat := (σ.prog p).getD (om H (fun _ => 0) p)

/-! ## The last game -/
/-- the preimage finder: the second game with y as the j-th drawn word; probability that it names a preimage of y -/
def G1.find (N y : Nat) : G1 τ ν → Option Nat → ℚ
  | .val _ s k, some 0 => if y ∈ s then 0 else (k y).find N y none
  | .val _ s k, j => avg N fun v => if v ∈ s then 0 else (k v).find N y (j.map (· - 1))
  | .neq _ _ k, j => k.find N y j
  | .pre p, _ => ind (om H (fun _ => 0) p = y)
  | _, _ => 0
/-- probability of stop in the second game; it is 0 if no unshown node opens -/
def G1.stops (N : Nat) : G1 τ ν → ℚ
  | .val _ s k => avg N fun v => if v ∈ s then 0 else (k v).stops N
  | .neq _ _ k => k.stops N | .stop => 1 | _ => 0
/-- x is an atom or a replaced output, named c -/
def KT.Is (S : List ν) (c : ν) (x : KT τ ν) : Prop := x.IsKey S c
/-- With the keys S replaced, what is drawn or compared is uniform: d lists the names drawn, Z bounds
draws, n bounds the words that draws must miss plus the comparisons. -/
def G1.Last (S : List ν) : G1 τ ν → List ν → Nat → Nat → Prop
  | .val x s k, d, Z, n => ∃ c, x.Is S c ∧ c ∉ d ∧ 0 < Z ∧ s.card ≤ n ∧
      ∀ v ∉ s, (k v).Last S (c :: d) (Z - 1) (n - s.card)
  | .neq x y k, d, Z, n => (∃ c ∉ d, ∃ u, (x.Is S c ∧ u = y ∨ y.Is S c ∧ u = x) ∧
      ((∃ w, u = .w w) ∨ ∃ c' ≠ c, u.Is S c')) ∧ 0 < n ∧ k.Last S d Z (n - 1)
  | _, _, _, _ => True
/-- The key discipline of a game: each key in turn is free, calls match names, the last game is uniform. -/
structure Keyed (g : G1 τ ν) (b : Bool) (ks : List ν) (x₀ : ν → τ × List Nat) (Q Z n : Nat) : Prop where
  hops : ∀ K S, K :: S <:+ ks → K ∉ S ∧ (g.pg b).Free S K ∧ ((g.pg b).q H B.pos S K).Sep K ∧
    ((g.pg b).q H B.pos S K).Ok (x₀ K) Q []
  last : g.Last ks [] Z n
end KeyedHops
