import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations
import ThreeXors.PublicKeys.PathHiding.SimulationFromSiblings

/-! # The chain of programs

This is the key encapsulation that Section 14.4 cites from note 000033 (`pke-from-small-obfuscator`), with other details.

The secret key consists of `ρ + 2` keys of a tree pseudorandom function. Its inputs are *names*, which are words of
`ρ + 1` blocks of `s` bits, and its value at a name is a *tag* and a block. The public key consists of encodings of one
program Start (`head`) and of `ρ + 1` programs Step (`link`).

The sender's secret has `ρ + 1` bits, and gives the first name. Start outputs the tag of that name under the first key.
Each Step drops the first block of the name and appends the block that the current key assigns to it. It reveals this
block and the next tag only to someone who knows the current tag. The last name is the *capsule*, which is sent, and the
last tag holds the session key. The receiver just evaluates the last key at the capsule.

Start also has a hidden branch, which is almost never taken and serves only the proof of security. The last section
defines the hybrids and the hypotheses of that proof. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Path

/-! ## Operations on names and tags -/

section Names
variable {ρ s a : ℕ} {Ks : Type}

/-- Sequences of `a` blocks of `s` bits. -/
abbrev Blocks (a s : ℕ) : Type := Fin a → V s

/-- The concatenation of the blocks. -/
def flat (m : Blocks a s) : V (a * s) := (blocks a s).symm m

/-- The block that repeats the bit `b`. -/
def block (s : ℕ) (b : F2) : V s := fun _ => b

/-- The sender's name after `i` steps, if the first name is `z` and the steps append the blocks `y`. -/
def name (z y : Blocks a s) (i : Fin (a + 1)) : Blocks a s := fun l => Fin.append z y ⟨i + l, by omega⟩

/-- A tag holds the session key and `ρ + 1` blocks, of which each step of the chain uses up one. -/
abbrev Tag (ρ s : ℕ) (Ks : Type) : Type := Blocks (ρ + 1) s × Ks

/-- Puts the block `y` in front of a tag. The last block of the tag is dropped to make room. -/
def pack (y : V s) (t : Tag ρ s Ks) : Tag ρ s Ks := (Fin.cons y (Fin.init t.1), t.2)

/-- Removes the first block of a tag. This undoes `pack`, except for the block that was dropped. -/
def unpack (t : Tag ρ s Ks) : Tag ρ s Ks := (Fin.snoc (Fin.tail t.1) 0, t.2)

variable [AddCommGroup Ks]

/-- The *masked string* that Step outputs for the name `ν`: the next block and the next tag, masked by the tag of `ν`.
Here `φ` and `φ'` are the pseudorandom functions of two consecutive keys. -/
def post (φ φ' : Blocks (ρ + 1) s → Tag ρ s Ks × V s) (ν : Blocks (ρ + 1) s) : Tag ρ s Ks :=
  (φ ν).1 + pack (φ ν).2 (φ' (Fin.snoc (Fin.tail ν) (φ ν).2)).1

/-- Runs the chain backwards. This is the first tag from which the masked strings `u i` lead to the blocks `y` and the
last tag `t`. -/
def explain (u : Fin (ρ + 1) → Tag ρ s Ks) (y : Blocks (ρ + 1) s) (t : Tag ρ s Ks) : Tag ρ s Ks :=
  (List.finRange (ρ + 1)).foldr (fun i t => u i + pack (y i) t) t

/-- The blocks that are appended to the first name `z`, if the first `j` are taken from `y` and the others are computed
by the pseudorandom functions `φ`. For `j = 0` these are the *true* blocks. -/
def complete (φ : Fin (ρ + 2) → Blocks (ρ + 1) s → Tag ρ s Ks × V s) (j : ℕ) (z y : Blocks (ρ + 1) s) :
    Blocks (ρ + 1) s :=
  (List.finRange (ρ + 1)).foldl
    (fun y i => if i.1 < j then y else Function.update y i (φ i.castSucc (name z y i.castSucc)).2) y

end Names

/-! ## Programs -/

/-- What the proof stores in the hidden branch of Start: all the keys, and the blocks and the last tag at which the
sender is to arrive. -/
abbrev Payload (n ρ s : ℕ) (Ks : Type) : Type := (Fin (ρ + 2) → V n) × Blocks (ρ + 1) s × Tag ρ s Ks

/-- A flag of `2n` bits and a payload. Start holds such a string in masked form, and takes its hidden branch if the flag
unmasks to zero. -/
abbrev Hidden (n ρ s : ℕ) (Ks : Type) : Type := (V n × V n) × Payload n ρ s Ks

/-- Matrices that hash names to seeds. -/
abbrev Hash (n ρ s : ℕ) : Type := Idx (V ((ρ + 1) * s)) → V n

/-- A state of Start: the bits read so far, the current nodes of the first key and of a key for seeds, the matrix, and
the hidden string. -/
abbrev HeadState (n ρ s : ℕ) (Ks : Type) : Type := V ((ρ + 1) * s) × V n × V n × Hash n ρ s × Hidden n ρ s Ks

/-- A state of Step: a node of the current key for each of the two possible first blocks, and a node of the next key. -/
abbrev LinkState (n : ℕ) : Type := (F2 → V n) × V n

/-- The three pseudorandom generators of the scheme, with seeds of `n` bits. -/
structure Generators (n ρ s : ℕ) (Ks : Type) : Type where
  /-- The two children of a node in the tree of a key. -/
  double : V n → F2 → V n
  /-- The tag and the block at a leaf. -/
  leaf : V n → Tag ρ s Ks × V s
  /-- The mask of the hidden string. -/
  long : V n → Hidden n ρ s Ks

namespace Generators
variable {n ρ s : ℕ} {Ks : Type} [AddCommGroup Ks] (G : Generators n ρ s Ks)

/-- The tree pseudorandom function of Goldreich, Goldwasser and Micali, as a tree program whose root is the key. -/
def tree : Program (V n) (Tag ρ s Ks × V s) := ⟨G.double, G.leaf⟩

/-- The same tree with seeds as its values. Start uses these to try to unmask its hidden string. -/
def seeds : Program (V n) (V n) := ⟨G.double, fun k => k⟩

/-- The tag and the block that a key assigns to a name. -/
def prf (k : V n) (ν : Blocks (ρ + 1) s) : Tag ρ s Ks × V s := G.tree.value k (flat ν)

/-- The output of the hidden branch: the first tag that leads from the name `z` to the blocks and the last tag in the
payload `w`. -/
def pay (w : Payload n ρ s Ks) (z : Blocks (ρ + 1) s) : Tag ρ s Ks :=
  explain (fun i => post (G.prf (w.1 i.castSucc)) (G.prf (w.1 i.succ)) (name z w.2.1 i.castSucc)) w.2.1 w.2.2

/-- The program Start. It reads a name and outputs its tag under the first key. But if the seed for that name unmasks
the hidden string to one with the flag zero, then it outputs the tag that the payload asks for. -/
noncomputable def head : Program (HeadState n ρ s Ks) (Tag ρ s Ks) where
  next a b := (shiftIn a.1 b, G.double a.2.1 b, G.double a.2.2.1 b, a.2.2.2)
  out a :=
    let v := a.2.2.2.2 + G.long (a.2.2.1 + linearHash a.2.2.2.1 a.1)
    if v.1 = 0 then G.pay v.2 (blocks _ _ a.1) else (G.leaf a.2.1).1

/-- The program Step. It reads a name without its first block, and outputs the masked strings for both choices of that
block. So it never sees the bit of the sender's secret that it removes. -/
def link : Program (LinkState n) (F2 → Tag ρ s Ks) where
  next a b := (fun β => G.double (a.1 β) b, G.double a.2 b)
  out a β := (G.leaf (a.1 β)).1 + pack (G.leaf (a.1 β)).2 (G.tree.value a.2 (G.leaf (a.1 β)).2).1

/-- The initial state of Step, for the current key `k` and the next key `k'`. -/
def linkRoot (k k' : V n) : LinkState n := (fun β => G.tree.node k (List.ofFn (block s β)), k')

end Generators

/-! ## The key encapsulation -/

/-- The ingredients of the scheme: the generators, and an encoding with a simulator for each of Start (`headBox`) and
Step (`linkBox`). These have coins in `R₀` and `R₁`, and outputs in `E₀` and `E₁`. Session keys are in `Ks`. -/
structure Parts (n ρ s : ℕ) (Ks R₀ E₀ R₁ E₁ : Type) : Type extends Generators n ρ s Ks where
  /-- The encoding of Start, with its simulator. -/
  headBox : Simulated (HeadState n ρ s Ks) (Tag ρ s Ks) R₀ E₀ ((ρ + 1) * s)
  /-- The encoding of Step, with its simulator. -/
  linkBox : Simulated (LinkState n) (F2 → Tag ρ s Ks) R₁ E₁ (ρ * s)

/-- The coins of key generation besides the `ρ + 2` keys: the key for seeds, the matrix and the hidden string of Start,
and the coins of all the encodings. -/
abbrev Rest (n ρ s : ℕ) (Ks R₀ R₁ : Type) : Type :=
  (V n × Hash n ρ s × Hidden n ρ s Ks) × R₀ × (Fin (ρ + 1) → R₁)

/-- A public key: one encoding of Start and `ρ + 1` encodings of Step. -/
abbrev Key (ρ : ℕ) (E₀ E₁ : Type) : Type := E₀ × (Fin (ρ + 1) → E₁)

namespace Parts
variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] (S : Parts n ρ s Ks R₀ E₀ R₁ E₁)

/-- The public key for the keys `k`. Step number `i` leads from key `i` to key `i + 1`. -/
def key (k : Fin (ρ + 2) → V n) (ω : Rest n ρ s Ks R₀ R₁) : Key ρ E₀ E₁ :=
  (S.headBox.enc (0, k 0, ω.1) ω.2.1, fun i => S.linkBox.enc (S.linkRoot (k i.castSucc) (k i.succ)) (ω.2.2 i))

/-- The first name, in which each bit of the sender's secret `x` fills a block. -/
def start (s : ℕ) (x : V (ρ + 1)) : Blocks (ρ + 1) s := fun i => block s (x i)

/-- What the sender does with the secret `x`: read the first tag from Start, and then unmask one output of each Step.
The result is the last name and the last tag. -/
def walk (pk : Key ρ E₀ E₁) (x : V (ρ + 1)) : Blocks (ρ + 1) s × Tag ρ s Ks :=
  (List.finRange (ρ + 1)).foldl (fun p i =>
      let v := S.linkBox.read (pk.2 i) (flat (Fin.tail p.1)) (x i) + p.2
      (Fin.snoc (Fin.tail p.1) (v.1 0), unpack v))
    (start s x, S.headBox.read pk.1 (flat (start s x)))

/-- The key encapsulation. The capsule is the last name, and the session key is part of its tag under the last key.
Decapsulation accepts every capsule. -/
def kem : Cca.Kem ((Fin (ρ + 2) → V n) × Rest n ρ s Ks R₀ R₁) (Key ρ E₀ E₁) (V (ρ + 1)) (Blocks (ρ + 1) s)
    (Blocks (ρ + 1) s) Ks where
  key ω := S.key ω.1 ω.2
  capsule pk x := (S.walk pk x).1
  session pk x := (S.walk pk x).2.2
  decap ω c := (1, (S.prf (ω.1 (Fin.last _)) c).1.2)
  tag c := c

/-! ## Views used in the proof -/

/-- A key of the tree pseudorandom function, which may be punctured at a name. -/
abbrev CutKey (n ρ s : ℕ) (Ks : Type) : Type := Cut (V n) (Tag ρ s Ks × V s) ((ρ + 1) * s)

/-- What the distinguisher sees: the public key, the capsule, the last key punctured at the capsule, and the session
key. -/
abbrev View (n ρ s : ℕ) (Ks E₀ E₁ : Type) : Type :=
  Key ρ E₀ E₁ × Blocks (ρ + 1) s × (Fin ((ρ + 1) * s) → V n) × Ks

/-- The coins of a hybrid besides the keys: the sender's secret, the other coins of key generation, and uniform blocks
that will replace the true ones. -/
abbrev Advice (n ρ s : ℕ) (Ks R₀ R₁ : Type) : Type := V (ρ + 1) × Rest n ρ s Ks R₀ R₁ × Blocks (ρ + 1) s

/-- The view with the real public key, the capsule `y` and the session key `χ`. -/
def challenge (k : Fin (ρ + 2) → V n) (ω : Rest n ρ s Ks R₀ R₁) (y : Blocks (ρ + 1) s) (χ : Ks) :
    View n ρ s Ks E₀ E₁ :=
  (S.key k ω, y, S.tree.leaving (k (Fin.last _)) (flat y), χ)

/-- The pseudorandom function of a key that may be punctured. -/
def cutPrf (k : CutKey n ρ s Ks) (ν : Blocks (ρ + 1) s) : Tag ρ s Ks × V s :=
  (S.tree.punctured _).value k (flat ν)

/-- The simulated encoding of Start, for the path `z` and the output `t` at its end. Of the first key it needs only the
co-path `L`. -/
noncomputable def headSim (z : V ((ρ + 1) * s)) (L : Fin ((ρ + 1) * s) → V n) (t : Tag ρ s Ks)
    (ω : V n × Hash n ρ s × Hidden n ρ s Ks) : R₀ → E₀ :=
  S.headBox.sim z (fun l => ((leave z l).foldl shiftIn 0, L l, S.seeds.leaving ω.1 z l, ω.2)) t

/-- The view in which every program is simulated along the path on which the sender reads it, for the secret `x` and the
blocks `y`. The output of Start is chosen so that the sender arrives at the capsule `y` and the last tag `t`. -/
noncomputable def view (x : V (ρ + 1)) (ω : Rest n ρ s Ks R₀ R₁) (k : Fin (ρ + 2) → CutKey n ρ s Ks)
    (y : Blocks (ρ + 1) s) (t : Tag ρ s Ks) : View n ρ s Ks E₀ E₁ :=
  let m (i : Fin (ρ + 1)) : Blocks ρ s := Fin.tail (name (start s x) y i.castSucc)
  let u (i : Fin (ρ + 1)) (β : F2) :=
    post (S.cutPrf (k i.castSucc)) (S.cutPrf (k i.succ)) (Fin.cons (block s β) (m i))
  ((S.headSim (flat (start s x)) (fun l => S.tree.inner (k 0) (leave (flat (start s x)) l))
      (explain (fun i => u i (x i)) y t) ω.1 ω.2.1,
    fun i => S.linkBox.sim (flat (m i)) (fun l =>
      (fun β => S.tree.inner (k i.castSucc) (List.ofFn (block s β) ++ leave (flat (m i)) l),
        S.tree.inner (k i.succ) (leave (flat (m i)) l))) (u i) (ω.2.2 i)),
    y, fun l => S.tree.inner (k (Fin.last _)) (leave (flat y) l), t.2)

/-- Hybrid number `j`: the simulated view in which the first `j` blocks are taken from `y`. The other blocks and the
last tag are values of the keys. -/
noncomputable def hybrid (j : ℕ) (x : V (ρ + 1)) (ω : Rest n ρ s Ks R₀ R₁) (y : Blocks (ρ + 1) s)
    (k : Fin (ρ + 2) → CutKey n ρ s Ks) : View n ρ s Ks E₀ E₁ :=
  let y' := complete (fun i => S.cutPrf (k i)) j (start s x) y
  S.view x ω k y' (S.cutPrf (k (Fin.last _)) y').1

/-- Like `view`, but with the real encodings of Step. Only Start is simulated. -/
noncomputable def honest (x : V (ρ + 1)) (ω : Rest n ρ s Ks R₀ R₁) (k : Fin (ρ + 2) → V n) (y : Blocks (ρ + 1) s)
    (t : Tag ρ s Ks) : View n ρ s Ks E₀ E₁ :=
  ((S.headSim (flat (start s x)) (S.tree.leaving (k 0) (flat (start s x))) (S.pay (k, y, t) (start s x)) ω.1 ω.2.1,
    (S.key k ω).2), y, S.tree.leaving (k (Fin.last _)) (flat y), t.2)

variable [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Bits Ks] [Bits E₀] [Bits E₁]

/-- The hypotheses on security, for size `σ` and advantage `ε`. -/
structure Secure (σ : ℕ) (ε : ℝ) : Prop where
  /-- A co-path of a key and the value at its leaf are jointly pseudorandom. -/
  tree : ∀ z : V ((ρ + 1) * s), Pseudorandom σ ε fun k => (S.tree.leaving k z, S.tree.value k z)
  /-- The same holds in the tree of seeds. -/
  seeds : ∀ z : V ((ρ + 1) * s), Pseudorandom σ ε fun k => (S.seeds.leaving k z, S.seeds.value k z)
  /-- The mask of the hidden string is pseudorandom. -/
  long : Pseudorandom σ ε S.long
  /-- The encoding of Start is indistinguishable from its simulation along any path. -/
  head : S.headBox.Faithful S.head σ ε
  /-- So is the encoding of Step. -/
  link : S.linkBox.Faithful S.link σ ε

/-- Each encoding is read correctly at every leaf, except with probability `δ` over its coins. -/
structure Correct (δ : ℝ) : Prop where
  head : S.headBox.Correct S.head δ
  link : S.linkBox.Correct S.link δ

/-- The maps that the reductions apply have circuits of size `c`. -/
structure Small (c : ℕ) : Prop where
  /-- The simulated view, as a function of the keys. -/
  view : ∀ x ω y t, HasCirc (fun k => S.view x ω k y t) c
  /-- Each hybrid, as a function of the keys. -/
  hybrid : ∀ (j : Fin (ρ + 2)) x ω y, HasCirc (S.hybrid j x ω y) c
  /-- Masking a hidden string under the sum of two seeds. -/
  long : HasCirc (fun p : Hidden n ρ s Ks × V n × V n => p.1 + S.long (p.2.1 + p.2.2)) c
  /-- The simulation of Start, as a function of the co-path. -/
  headSim : ∀ z t r, HasCirc (fun L => S.headBox.sim z L t r) c
  /-- The encoding of Start, as a function of its root. -/
  headEnc : ∀ r, HasCirc (fun a => S.headBox.enc a r) c
  /-- Decapsulation with a punctured key. -/
  oracle : HasCirc (fun p : (Blocks (ρ + 1) s × (Fin ((ρ + 1) * s) → V n)) × Blocks (ρ + 1) s =>
    (if p.2 = p.1.1 then 0 else (1, (S.cutPrf (cut (flat p.1.1) p.1.2 0) p.2).1.2) : F2 × Ks)) c

end Parts

end Pke.Path
