import ArbitraryGates.Sums.Exact

/-! # The routing function, and what is built from it

One level of the recursion permutes arrays and ranks them by short keys (`route`). To the next level these arrays are
small *groups*. This file says what it can do with them, in three stages:

* `Router`: a *pass* permutes short words within each group, or ranks by one digit.
* `Sorter`: groups can be sorted by whole keys, with long words attached.
* `SendsFew`: a few long words can be sent anywhere in their arrays.

Throughout, a call handles `G` groups of `2 ^ b` places, and the addresses of the next level have `L * b` bits. -/

noncomputable section
namespace ArbitraryGates
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {α ι κ ω Ω A J Seed T : Type} {G L b d k n p w u u' : ℕ}

/-! ## Routing -/

/-- The place that `i` takes in a stable sort by the keys. -/
def rank (key : Word b → ℕ) (i : Word b) : ℕ :=
  (univ.filter fun j => key j < key i ∨ key j = key i ∧ num j < num i).card

/-- The ranks of all places, in binary. -/
def ranks (key : Word b → Word d) (i : Word b) : Word b := bin b (rank (fun j => num (key j)) i)

/-- **Definition 9.1,** for one array. The input has a label, a word of `w` bits and a key of `d` bits at each position.
Unless the labels form a permutation, it is rejected. Otherwise the output has the permuted words and the ranks of the
keys. -/
def route (b w d : ℕ) (x : (Word b → Word b) × (Word b → Word w) × (Word b → Word d))
    (y : (Word b → Word w) × (Word b → Word b)) : ℝ :=
  moves x.1 x.2.1 y.1 * 𝟙[y.2 = ranks x.2.2]

/-- A pass over the groups costs `p` for each place. -/
structure Router (O : Oracle) (G L b d p : ℕ) : Prop where
  permute : ∀ (ω : Type) [Strings ω], len ω ≤ 64 * (L * b) →
    Solves O G (fun x : (Word b → Word b) × (Word b → ω) => Bijective x.1)
      (fun x (y : Word b → ω) => Bijective x.1 ∧ ∀ i, y (x.1 i) = x.2 i) (2 ^ b * p)
  ranking : Solves O G (fun _ => True) (fun (key : Word b → Word d) r => r = ranks key) (2 ^ b * p)
  digits : b = 4 * L * d
  pos : 0 < b
  words : 64 * (L * b) ≤ p
  guesses : O.guessPrice ≤ p

theorem Router.base_pos (R : Router O G L b d p) : 0 < L :=
  Nat.pos_of_ne_zero fun zero => R.pos.ne' (by simp [R.digits, zero])

/-! ## Sorting -/

/-- `y` lists the items of `x` in the order of their keys. -/
def IsSortOf (x y : Fin n → Word k × ω) : Prop := (∃ σ : Equiv.Perm (Fin n), y = x ∘ σ) ∧ Monotone fun i => num (y i).1

/-- `n` items with keys of `k` bits can be sorted at the cost `c`. -/
def CanSort (O : Oracle) (N n k : ℕ) (ω : Type) [Strings ω] (c : ℕ) : Prop :=
  Solves O N (fun _ => True) (fun x y : Fin n → Word k × ω => IsSortOf x y) c

/-- Sorting `2 ^ b` items with keys of `b` bits and words of `w` bits costs `u` for each item. Keys and words that are
`k` times as long cost `k` times as much. -/
structure Sorter (O : Oracle) (G b w u : ℕ) : Prop where
  sort : ∀ (k l : ℕ) (ω : Type) [Strings ω], 0 < k → l ≤ k * b → len ω ≤ k * w →
    CanSort O G (2 ^ b) l ω (2 ^ b * (k * u))
  pos : 0 < b
  short : b ≤ w
  words : w ≤ u
  guesses : O.guessPrice ≤ u

theorem Sorter.mono (S : Sorter O G b w u) (le : u ≤ u') : Sorter O G b w u' :=
  ⟨fun k l ω _ pos keys words => Solves.le (S.sort k l ω pos keys words) (by gcongr), S.pos, S.short, S.words.trans le,
    S.guesses.trans le⟩

/-! ## Sending and receiving -/

/-- The number of places whose flag is set. -/
def flagged [Fintype ι] (x : ι → Bool × α) : ℕ := (univ.filter fun i => (x i).1).card

/-- Each flagged sender offers a word under a key. A receiver learns whether a word is offered under its key, and if so
it gets one of them. -/
def Receives (senders : J → Bool × κ × ω) (key : κ) (z : Bool × ω) : Prop :=
  if z.1 then ∃ j, senders j = (true, key, z.2) else ∀ j v, senders j ≠ (true, key, v)

/-- Each of the arrays `T` has up to `2 ^ r` senders and as many receivers. A send-receive with words of `w` bits in
every array costs `c`, if at most `h` senders and `h` receivers are flagged in all arrays together. -/
def SendsFew (O : Oracle) (T : Type) [Fintype T] (r w h c : ℕ) : Prop :=
  ∀ (J I κ ω : Type) [Fintype J] [Fintype I] [Strings κ] [Strings ω],
    Fintype.card J ≤ 2 ^ r → Fintype.card I ≤ 2 ^ r → len κ ≤ r → len ω ≤ w →
    Solves O 1 (fun x : (T × J → Bool × κ × ω) × (T × I → Bool × κ) => flagged x.1 ≤ h ∧ flagged x.2 ≤ h)
      (fun x (z : T × I → Bool × ω) => ∀ i, (x.2 i).1 → Receives (fun j => x.1 (i.1, j)) (x.2 i).2 (z i)) c

theorem SendsFew.mono [Fintype T] {r h c c' : ℕ} (few : SendsFew O T r w h c) (le : c ≤ c') : SendsFew O T r w h c' :=
  fun J I κ ω _ _ _ _ senders receivers keys words => (few J I κ ω senders receivers keys words).le le

/-! ## Labels

A *position* is a pair of an array in `T` and an address in `A`. -/

/-- At each position, a *label* names an address in the same array. -/
abbrev Labels (T A : Type) : Type := T × A → A

/-- The paper's (a, X): a label and a word at each position. -/
abbrev Labelled (T A ω : Type) : Type := Labels T A × (T × A → ω)

/-- The position for which the word at `i` is bound. -/
def goal (a : Labels T A) (i : T × A) : T × A := (i.1, a i)

/-- The labels that add `δ i` to the address of each position `i`. -/
def shifted [Add A] (δ : T × A → A) : Labels T A := fun i => i.2 + δ i

/-- An item usually gets a value that is generated from a short seed. A flagged item is an exception, with a value of
its own. -/
def pick (generator : Seed → Ω) (choice : Bool × Seed × Ω) : Ω := if choice.1 then choice.2.2 else generator choice.2.1

/-- At the cost `c`, every word takes the step that was picked for it, provided that there are at most `h` exceptions.
If two words meet, the program rejects. -/
def MovesAlong (O : Oracle) (T ω : Type) [Fintype T] [Strings ω] [Strings A] [Fintype A] [Add A] [Strings Seed]
    (step : Seed → A) (h c : ℕ) : Prop :=
  let π (choice : T × A → Bool × Seed × A) := goal (shifted fun i => pick step (choice i))
  Solves O 1 (fun x : _ × (T × A → ω) => flagged x.1 ≤ h ∧ Bijective (π x.1))
    (fun x (Y : T × A → ω) => Bijective (π x.1) ∧ ∀ i, Y (π x.1 i) = x.2 i) c

end ArbitraryGates
