import Shared.Cryptography.Definitions.Attackers
import Shared.Cryptography.Ideal.Simulation

/-!
# Definitions

Blocks are elements of a finite set `X`, which in the paper is {0,1}ⁿ, and a state is a tuple of `w` blocks. A keyed object is
identified with its distribution over the choice of the key, so a keyed layer is a `Law` of tweakable permutations. The product
`f * g` of two permutations applies `g` first. The paper's S-boxes S₁, …, Sᵣ are `S 0, …, S (r - 1)`.
-/

noncomputable section
namespace TweakableRounds
open Cryptography QueryAlg Equiv

variable {X Tw M K Q R Ω β : Type} {w r n : ℕ}

/-! ## The network -/

/-- A tweakable permutation of `M`: one permutation for each tweak. -/
abbrev Tweakable (Tw M : Type) : Type := Tw → Perm M

/-- A layer permutes the whole state, under the control of the tweak. -/
abbrev Layer (Tw X : Type) (w : ℕ) : Type := Tweakable Tw (Fin w → X)

/-- An S-box acts on each block of a state. -/
def blockwise (S : Perm X) : Perm (Fin w → X) := piCongrRight fun _ => S

/-- Apply `f 0`, then `f 1`, and so on. -/
def inOrder (f : Fin r → Perm M) : Perm M := (List.ofFn f).reverse.prod

/-- The substitution–permutation network of `r` rounds, equation (1.1). -/
def network (T : Fin (r + 1) → Layer Tw X w) (S : Fin r → Perm X) : Tweakable Tw (Fin w → X) :=
  fun t => inOrder (fun i => T i.succ t * blockwise (S i)) * T 0 t

/-! ## Universal layers -/

/-- Definition 5.1. An output block equals a given other output block, or a given constant, with probability at most `δ`. -/
structure Universal (δ : ℝ) (layer : Law (Layer Tw X w)) : Prop where
  collision : ∀ t x a t' x' a', (t, x, a) ≠ (t', x', a') → (layer.pr fun T => T t x a = T t' x' a') ≤ δ
  constant : ∀ t x a c, (layer.pr fun T => T t x a = c) ≤ δ

/-- The layer and its inverse are both `δ`-blockwise universal. -/
def SuperUniversal (δ : ℝ) (layer : Law (Layer Tw X w)) : Prop :=
  Universal δ layer ∧ Universal δ (layer.map fun T t => (T t).symm)

/-- The random layer `T` is `δ`-blockwise universal given each possible value of the random variable `Y`. -/
def UniversalGiven (δ : ℝ) (μ : Law Ω) (T : Ω → Layer Tw X w) (Y : Ω → β) : Prop :=
  ∀ y, 0 < μ.pr (Y · = y) → Universal δ ((μ.cond (Y · = y)).map T)

/-- The condition (Forward): each layer but the last is universal given those before it. -/
def Forward (δ : ℝ) (layers : Law (Fin (r + 1) → Layer Tw X w)) : Prop :=
  ∀ i : Fin (r + 1), i.val < r → UniversalGiven δ layers (fun T => T i) fun T (k : {k // k < i}) => T k

/-- The condition (Backward): the inverse of each layer but the first is universal given all other layers except the one just
before it. -/
def Backward (δ : ℝ) (layers : Law (Fin (r + 1) → Layer Tw X w)) : Prop :=
  ∀ i : Fin (r + 1), 0 < i.val → UniversalGiven δ layers (fun T t => (T i t).symm)
    fun T (k : {k : Fin (r + 1) // k.val + 1 < i.val ∨ i.val < k.val}) => T k

/-! ## The game

A cipher `C` makes a tweakable permutation `C k S` from a key `k` and `r` S-boxes. -/

/-- The oracle that answers `(t, true, x)` with `E t x`, and `(t, false, y)` with the preimage of `y` under `E t`. -/
def access (E : K → Perm M) : K × Bool × M → M := fun q => bothWays (E q.1) q.2

/-- A query goes to the cipher, with a user and a tweak, or to one of the S-boxes. The `Bool` is its direction. -/
abbrev Query (users : ℕ) (Tw M : Type) (r : ℕ) (X : Type) : Type := ((Fin users × Tw) × Bool × M) ⊕ (Fin r × Bool × X)

/-- The distinguisher makes at most `q` cipher queries in total, and at most `p` queries to each S-box. -/
def Budget {users : ℕ} (D : QueryAlg (Query users Tw M r X) R Bool) (q p : ℕ) : Prop :=
  D.CostsAtMost (Sum.elim (fun _ => 1) fun _ => 0) q ∧
    ∀ i, D.CostsAtMost (Sum.elim (fun _ => 0) fun lookup => if lookup.1 = i then 1 else 0) p

variable [Finite X] [Finite Tw] [Finite M]

/-- The users have independent keys and share uniformly random S-boxes. -/
def realWorld (keys : Law K) (C : K → (Fin r → Perm X) → Tweakable Tw M) (users : ℕ) :
    Law (Query users Tw M r X → M ⊕ X) := do
  let key ← keys.iid (Fin users)
  let S ← unif (Fin r → Perm X)
  return Sum.map (access fun (user, t) => C (key user) S t) (access S)

/-- Each user has an independent uniform permutation for each tweak, unrelated to the S-boxes. -/
def idealWorld (users : ℕ) : Law (Query users Tw M r X → M ⊕ X) := do
  let E ← unif (Fin users × Tw → Perm M)
  let S ← unif (Fin r → Perm X)
  return Sum.map (access E) (access S)

/-- Definition 5.2: Adv^mu(q, p) ≤ `bound`. The distinguisher is adaptive, and only its queries are counted. -/
def Secure (keys : Law K) (C : K → (Fin r → Perm X) → Tweakable Tw M) (q p : ℕ) (bound : ℝ) : Prop :=
  ∀ (users : ℕ) (D : QueryAlg (Query users Tw M r X) (M ⊕ X) Bool), Budget D q p →
    D.advantage (realWorld keys C users) (idealWorld users) ≤ bound

/-- The S-boxes contain the listed entries. -/
def Contains (S : Fin r → Perm X) (entries : Fin r → Finset (X × X)) : Prop := ∀ i, ∀ e ∈ entries i, S i e.1 = e.2

/-- For each listed triple `(t, x, y)`, the cipher maps `x` to `y` under the tweak `t`. -/
def Connects (E : Tweakable Tw M) (triples : Finset (Tw × M × M)) : Prop := ∀ e ∈ triples, E e.1 e.2.1 = e.2.2

/-- Point-wise proximity: every `(q, p)`-transcript has p_re ≥ (1 - `bound`) p_id (Definition 5.3). Transcripts that contradict
themselves need not be excluded, since they have p_id = 0. -/
def PointwiseClose (keys : Law K) (C : K → (Fin r → Perm X) → Tweakable Tw M) (q p : ℕ) (bound : ℝ) : Prop :=
  ∀ (entries : Fin r → Finset (X × X)) (triples : Finset (Tw × M × M)), (∀ i, (entries i).card ≤ p) → triples.card ≤ q →
    (1 - bound : ℝ) * (((unif (Tweakable Tw M)).prod (unif _)).pr fun (E, S) => Contains S entries ∧ Connects E triples) ≤
      (keys.prod (unif _)).pr fun (k, S) => Contains S entries ∧ Connects (C k S) triples

/-- An entry of Table 1. Take `w` blocks with N = 2¹²⁸ values each, and independent δ-super blockwise universal layers with
δ = (w + 1)/(N - w). Then `r` rounds keep the advantage at most 1/2 as long as `p = q` and log₂ `q` is at most `level`. -/
def Reaches (w r : ℕ) (level : ℝ) : Prop :=
  ∀ (X Tw : Type) [Finite X] [Finite Tw] (layer : Fin (r + 1) → Law (Layer Tw X w)) (q : ℕ), Nat.card X = 2 ^ 128 →
    (∀ i, SuperUniversal ((w + 1) / (2 ^ 128 - w)) (layer i)) → q ≤ (2 : ℝ) ^ level → Secure (Law.pi layer) network q q (1 / 2)

/-! ## Ciphers on one block

`Str n` is {0,1}ⁿ, and its addition is XOR. -/

/-- A family of hash functions is `δ`-almost XOR-universal. -/
def XorUniversal (δ : ℝ) (H : Law (Tw → Str n)) : Prop := ∀ t t' c, t ≠ t' → (H.pr fun h => h t + h t' = c) ≤ δ

/-- A family of hash functions is `δ`-almost uniform. -/
def AlmostUniform (δ : ℝ) (H : Law (Tw → Str n)) : Prop := ∀ t c, (H.pr fun h => h t = c) ≤ δ

/-- Equation (11.1). With public S-boxes this is tweakable Even–Mansour, and with secret ones it is cascaded LRW2. -/
def cascade (h : Fin r → Tw → Str n) (S : Fin r → Perm (Str n)) : Tweakable Tw (Str n) :=
  fun t => inOrder fun i => Equiv.addRight (h i t) * S i * Equiv.addRight (h i t)

/-- Cascaded LRW1 adds the bare tweak between each permutation and the next. -/
def cascadedLRW1 (P : Fin (r + 1) → Perm (Str n)) : Tweakable (Str n) (Str n) :=
  fun t => inOrder (fun i : Fin r => P i.succ * Equiv.addRight t) * P 0

/-! ## A block cipher in place of the S-boxes

The reduction to the security of the block cipher is written out, so that one can see what it costs on any machine. Here only its
queries are counted, and it draws its uniform permutations whole. The next section is for a version that samples them lazily and
has its running time counted too. -/

/-- The advantage of a randomized distinguisher. -/
def randomizedAdvantage (D : Law (QueryAlg Q R Bool)) (μ ν : Law (Q → R)) : ℝ :=
  |(D.ex fun A => μ.pr (A.run · = true)) - D.ex fun A => ν.pr (A.run · = true)|

/-- A program that answers a cipher query by looking up entries of the S-boxes. -/
abbrev Program (Tw M : Type) (r : ℕ) (X : Type) : Type := Tw × Bool × M → QueryAlg (Fin r × Bool × X) X M

/-- Ask `w` queries. -/
def queryAll : {w : ℕ} → (Fin w → Q) → QueryAlg Q R (Fin w → R)
  | 0, _ => return Fin.elim0
  | _ + 1, q => return Fin.cons (← query (q 0)) (← queryAll fun a => q a.succ)

/-- Encryption and decryption with `network T`. -/
def networkProgram (T : Fin (r + 1) → Layer Tw X w) : Program Tw (Fin w → X) r X
  | (t, true, x) =>
    (List.finRange r).foldlM (fun u i => T i.succ t <$> queryAll fun a => (i, true, u a)) (T 0 t x)
  | (t, false, y) =>
    (T 0 t).symm <$> (List.finRange r).reverse.foldlM (fun u i => queryAll fun a => (i, false, (T i.succ t).symm u a)) y

/-- Encryption and decryption with `cascade h`. -/
def cascadeProgram (h : Fin r → Tw → Str n) : Program Tw (Str n) r (Str n)
  | (t, forward, x) => (if forward then List.finRange r else (List.finRange r).reverse).foldlM
      (fun u i => (· + h i t) <$> query (i, forward, u + h i t)) x

/-- The oracle for one user of the cipher `C`, whose S-boxes are the block cipher `E` under `r` independent secret keys. -/
def withBlockCipher (keys : Law K) (C : K → (Fin r → Perm X) → Tweakable Tw M) (E : Law (Perm X)) :
    Law (Tw × Bool × M → M) := do
  return access (C (← keys) (← E.iid (Fin r)))

/-- The reduction for round `i` runs `D` once and answers its queries with the program. It uses its own oracle as S-box `i`,
uniform permutations in the rounds before, and the block cipher under keys of its own in the rounds after. -/
def reduction (keys : Law K) (program : K → Program Tw M r X) (E : Law (Perm X)) (D : Law (QueryAlg (Tw × Bool × M) M Bool))
    (i : Fin r) : Law (QueryAlg (Bool × X) X Bool) := do
  let A ← D
  let key ← keys
  let S ← Law.pi fun k : Fin r => if k < i then unif (Perm X) else E
  return (A.subst (program key)).subst fun lookup => if lookup.1 = i then query lookup.2 else ret (access S lookup)

/-- The strong pseudorandom permutation advantage of the randomized algorithm `B` against the block cipher `E`. -/
def sprpAdvantage (E : Law (Perm X)) (B : Law (QueryAlg (Bool × X) X Bool)) : ℝ :=
  randomizedAdvantage B (E.map bothWays) (idealPermutation X)

/-! ## Running time

Time is the size of a Boolean circuit. `HasCirc f s` says that at most `s` gates of fan-in two compute `f`. The shared library's
circuits with an oracle have one budget for gates and queries, and the paper has two. `Time/Circuits` converts between the notions. -/

open Complexity

/-- A circuit with at most `q` queries and `t` gates computes the value `v O` from the oracle `O`. It starts with nothing. In each step
it applies some gates to what it holds, or, using no gates, replaces a query that it holds by the answer. -/
inductive Within [Bits Q] [Bits R] : ℕ → ℕ → ∀ {Y : Type} [Bits Y], ((Q → R) → Y) → Prop
  | start {q t} : Within q t fun _ => ()
  | gates {q t s} {Y Z : Type} [Bits Y] [Bits Z] {v : (Q → R) → Y} {f : Y → Z} :
      Within q t v → HasCirc f s → Within q (t + s) fun O => f (v O)
  | query {q t} {Y : Type} [Bits Y] {v : (Q → R) → Y × Q} : Within q t v → Within (q + 1) t fun O => ((v O).1, O (v O).2)

/-- No circuit with `q` queries and `t` gates tells the two oracles apart with advantage above `bound`. Coins would not help it, since
the best ones can be wired in. -/
def TimedIndist [Bits Q] [Bits R] (q t : ℕ) (bound : ℝ) (μ ν : Law (Q → R)) : Prop :=
  ∀ D : (Q → R) → Bool, Within q t D → |μ.pr (D · = true) - ν.pr (D · = true)| ≤ bound

/-- A number of gates that is enough to answer `q` queries to the network, with some of its block ciphers replaced by lazily sampled
permutations. A layer takes `ℓ` gates and the block cipher `e`, each with its key wired in and the direction as an input.

For each query this allows twice for `r + 1` layers and `r w` lookups, and for each lookup both for the block cipher and for a pass
over the O(w q) entries sampled so far. Those passes make it quadratic in `q`. -/
def overhead (n w r q ℓ e : ℕ) : ℕ := 2 * q * ((r + 1) * ℓ + r * w * (e + 56 * n * w * q))

end TweakableRounds
