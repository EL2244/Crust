import ThreeXors.GeneralTheorem.Parameters.MonotonicityOfHypotheses
import ThreeXors.Pads.Tree.MonotonicityOfPads
import ThreeXors.Pads.TwoPartDecomposition.DecompositionAndItsSteps
import ThreeXors.Statements.AnyPredicate
import ThreeXors.ThreeObjects.InvertingToDistinguishing.RandomLocalFunctions

/-! # Public keys from noisy parities: the definitions and the plan

This folder serves other notes, and the main theorem does not need it. It shows that pseudorandom noisy parities, the
decision form of sparse LPN, give the three things that the general theorem asks for: pads, a shallow weak pseudorandom
function and a hard hint problem. The first two come from noisy samples of any predicate.

The key has 2^u bits. The noise rate is a/(b + 1) with 2a ≤ b, so the bias is at least 1/(b + 1). A *word* is a short
string of bits. The plan has eight steps, and this file states the first seven.

1. Translate the assumption, and lower its advantage from 1/4 to 1/u².
2. Make the errors rare. Many keys under one hypergraph give pseudorandom words, each of which is almost always a
   function of the noiseless outputs.
3. Compose this generator with itself. This gives a long pseudorandom table of functions of lookups, with rare errors.
4. Decompose the table into a part for the players and a part for the referee, and shrink the second in rounds.
5. Split both parts, and the errors, at the cuts of the tree. This gives pads.
6. Correct the errors by majority votes. This gives the weak pseudorandom function.
7. Encrypt labels with noisy parities. This makes the hint problem hard.
8. Apply the general theorem. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyParity
open Pke Finset Pke.Keys Pke.WeakPrfs.Lin Classical

/-! ## Noisy samples -/

/-- The noise bit that the coin c gives. For a uniform coin and a ≤ b + 1, it is 1 with probability a/(b + 1). -/
def nz {b : ℕ} (a : ℕ) (c : Fin (b + 1)) : F2 := if c.1 < a then 1 else 0

/-- The XOR of k bits, as a predicate. -/
def xr (k : ℕ) : V k → F2 := fun w => ∑ j, w j

/-- The first input bit, added to the predicate Q of the other k bits. -/
def xorFirstBit {k : ℕ} (Q : V k → F2) : V (k + 1) → F2 := fun w => Q (fun i => w i.succ) + w 0

/-- The noisy samples under the key x. Sample i applies P to the key bits at the positions `pl i`, and adds the noise
bit of the coin `co i`. -/
def lab {k u b : ℕ} {I : Type} (P : V k → F2) (a : ℕ) (pl : I → Fin k → V u) (x : V u → F2) (co : I → Fin (b + 1)) :
    I → F2 :=
  fun i => P (fun j => x (pl i j)) + nz a (co i)

/-- A uniform public string and the noisy samples on its hypergraph `place` are together pseudorandom, against size s
and with advantage ε. -/
def NoisySamplesPseudorandom {k u : ℕ} {W I : Type} [Bits W] [Finite W] [Nonempty W] [Finite I] (P : V k → F2) (a b : ℕ)
    (place : W → I → Fin k → V u) (s : ℕ) (ε : ℝ) : Prop :=
  Pseudorandom s ε fun ω : W × (V u → F2) × (I → Fin (b + 1)) => (ω.1, lab P a (place ω.1) ω.2.1 ω.2.2)

/-- There is a noisy local generator from 2^u key bits to 2^m samples of P, pseudorandom against size s with advantage
ε. A circuit of size c computes its hypergraph from a uniform public string. -/
def Src {k : ℕ} (P : V k → F2) (a b u m s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (place : W → V m → Fin k → V u),
    HasCirc place c ∧ NoisySamplesPseudorandom P a b place s ε

/-- Noisy samples of P on a uniform public hypergraph, one for each element of I, are pseudorandom against size s with
advantage ε. -/
def Uni {k : ℕ} (P : V k → F2) (a b u : ℕ) (I : Type) [Finite I] (s : ℕ) (ε : ℝ) : Prop :=
  NoisySamplesPseudorandom P a b (fun w : I → Fin k → V u => w) s ε

/-! ## Step 1: translating the assumption and lowering its advantage -/

/-- The assumption on noisy parities, which speaks of single strings of bits, gives `Uni` with the same size and
advantage. -/
def ParityAssumptionTranslates : Prop :=
  ∀ k d a b L, ParitiesPseudorandom k d a (b + 1) L →
    ∃ N, ∀ u ≥ N, ∀ j, L u j → Uni (xr k) a b u (Fin (2 ^ (u + u / d))) (2 ^ j) (1 / 4)

/-- The assumption on noisy local generators gives `Src`. The circuit for the hypergraph grows a little, since it must
now write positions in binary. -/
def GeneratorAssumptionTranslates : Prop :=
  ∀ k d a b c e (P : V k → F2) L, 0 < d → NoisyGenerator P d a (b + 1) c e L →
    ∃ N, ∀ u ≥ N, ∀ j, L u j → Src P a b u (u + u / d) (2 ^ j) (2 ^ ((c + 6) * u)) (1 / ((e * u : ℕ) : ℝ))

/-- Samples may be dropped at no cost, both on a uniform hypergraph and on one that a circuit computes. -/
def FewerSamplesStayPseudorandom : Prop :=
  (∀ k (P : V k → F2) a b u (I I' : Type) [Fintype I] [Fintype I'] s ε,
    Fintype.card I' ≤ Fintype.card I → Uni P a b u I s ε → Uni P a b u I' s ε) ∧
  ∀ k (P : V k → F2) a b u m m' s c ε, m' ≤ m → Src P a b u m s c ε → Src P a b u m' s c ε

/-- The advantage against noisy parities falls from 1/4 to 1/u², at the price of a slightly smaller stretch and a
polynomial factor in the size. -/
def FewerParitiesLowerAdvantage : Prop :=
  ∃ C, ∀ k d, 0 < d → ∃ N, ∀ u ≥ N, ∀ a b i,
    Uni (xr k) a b u (Fin (2 ^ (u + u / d))) (2 ^ (i + C * u)) (1 / 4) →
    Uni (xr k) a b u (V (u + u / (d + 1))) (2 ^ i) (1 / (u : ℝ) ^ 2)

/-! ## Step 2: making the errors rare -/

/-- A walk in h steps from a uniform word of h' bits to a word that is nearly determined by a string v of h bits. The
word after t steps is `draw t v`, with coins in Θ.

Step t is `big t`, which sees the first t bits of v and one more bit. If that bit is uniform, it samples the word after
t steps. If it is the next bit of v plus noise, it samples the word after t + 1 steps. So telling two steps apart means
telling noisy bits from uniform ones. For uniform v, the last word is `D v` except with probability 2^-z. -/
def Walk (a b h h' z : ℕ) : Prop :=
  ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ)
    (draw : ℕ → V h → Θ → V h') (big : ℕ → V h → F2 → Θ → V h') (D : V h → V h'),
    (∀ v, law (draw 0 v) = unif (V h')) ∧
    (∀ t v v', (∀ i : Fin h, i.1 < t → v i = v' i) → big t v = big t v') ∧
    (∀ (t : Fin h) v, (law fun q : F2 × Θ => big t v q.1 q.2) = law (draw t v)) ∧
    (∀ (t : Fin h) v, (law fun q : Fin (b + 1) × Θ => big t v (v t + nz a q.1) q.2) = law (draw (t + 1) v)) ∧
    ((unif (V h × Θ)).pr fun q => draw h q.1 q.2 ≠ D q.1) ≤ 1 / 2 ^ z

/-- A walk to words of h' bits, with error 2^-z, takes O((b + 1)² (h' + z)) steps. -/
def WalkExists : Prop := ∃ c, 0 < c ∧ ∀ a b h h' z, 2 * a ≤ b → c * (b + 1) ^ 2 * (h' + z) ≤ h → Walk a b h h' z

/-- The predicate applied bit by bit to k words, plus the word `sh`. A uniform `sh` makes the result uniform, even if P
is not balanced. -/
def mix {k h : ℕ} (P : V k → F2) (sh : V h) (ws : Fin k → V h) : V h := fun t => sh t + P fun j => ws j t

/-- There is a sampler `draw`, from words of h bits to words of h' bits, that turns noise of constant rate into rare
errors.

On a uniform input it agrees with a function D except with probability 2^-z. Take any pseudorandom noisy samples, put a
word in the place of each key bit, and apply the sampler to the noiseless outputs. The result is pseudorandom, with h
times the advantage. -/
def HasWordSampler (a b h h' z : ℕ) : Prop :=
  ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ) (draw : V h → Θ → V h') (D : V h → V h'),
    ((unif (V h × Θ)).pr fun q => draw q.1 q.2 ≠ D q.1) ≤ 1 / 2 ^ z ∧
    ∀ (k u : ℕ) (P : V k → F2) (W I : Type) [Bits W] [Finite W] [Nonempty W] [Fintype I]
      (place : W → I → Fin k → V u) (s s' c τ : ℕ) (ε : ℝ),
      HasCirc place c → Fintype.card I ≤ 2 ^ τ → u ≤ τ → k ≤ τ → h ≤ τ → h' ≤ τ → s' + c + 2 ^ (8 * τ + 8) ≤ s →
      NoisySamplesPseudorandom P a b place s ε →
      Pseudorandom s' (h * ε) fun ω : W × (V u → V h) × V h × (I → Θ) =>
        (ω.1, fun i => draw (mix P ω.2.2.1 fun j => ω.2.1 (place ω.1 i j)) (ω.2.2.2 i))

/-- The end of a walk is such a sampler. -/
def WalkGivesWordSampler : Prop := ∀ a b h h' z, Walk a b h h' z → HasWordSampler a b h h' z

/-! ## Step 3: composition -/

/-- What composing generators gives: a table G of h'-bit words on n address bits, pseudorandom together with its public
string. The seed is a table of h-bit words on `lo` address bits, and S holds further secret coins.

Each entry agrees, except with probability δ, with a function Φ of the seed words at up to K public pointers, and Φ
depends neither on the public string nor on the address. Circuits of size c compute the pointers, and the table for each
fixed secret, from the public string. -/
def HasWordTable (n lo K h h' s c : ℕ) (δ ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W)
    (Sl : Type) (_ : Fintype Sl) (S : Type) (_ : Finite S) (_ : Nonempty S)
    (ptr : W → V n → Sl → V lo) (G : W → (V lo → V h) → S → V n → V h') (Φ : S → (Sl → V h) → V h'),
    Fintype.card Sl ≤ K ∧
    Pseudorandom s ε (fun ω : W × (V lo → V h) × S => (ω.1, G ω.1 ω.2.1 ω.2.2)) ∧
    (∀ y σ, HasCirc (fun w => G w y σ) c) ∧ HasCirc ptr c ∧
    ∀ w x, ((unif ((V lo → V h) × S)).pr fun ω => G w ω.1 ω.2 x ≠ Φ ω.2 fun q => ω.1 (ptr w x q)) ≤ δ

/-- One level of composition uses a table of 2^u words as the key of a generator with 2^m outputs. The number of lookups
and the probability of an error are multiplied by the locality k, and the sampler adds 2^-z to the second. -/
def WordTableExtends : Prop :=
  ∀ (k : ℕ) (P : V k → F2) (a b u m lo K h h₁ h₂ z s s' τ γ : ℕ) (δ ε ε₀ : ℝ),
    m ≤ τ → u ≤ τ → lo ≤ τ → k ≤ τ → h₁ ≤ τ → h₂ ≤ τ → K ≤ 2 ^ τ → 8 * τ + 8 ≤ γ → s' + 2 ^ (γ + 2) ≤ s →
    HasWordSampler a b h₁ h₂ z → HasWordTable u lo K h h₁ s (2 ^ γ) δ ε → Src P a b u m s (2 ^ γ) ε₀ →
    HasWordTable m lo (k * K) h h₂ s' (2 ^ (γ + 2)) (k * δ + 1 / 2 ^ z) (ε + h₁ * ε₀)

/-- One row of a lookup matrix, with rare errors. It is a table T of bits on n address bits, pseudorandom together with
its public string w.

Except with probability 2^-z over the secret y, an entry is an XOR of ν sums, each of R products of K lookups. The
pointers have `lo` bits and do not depend on the secret. The tables S that are looked up depend neither on w nor on the
address. Circuits of size c compute the pointers, and T for each fixed secret, from w. -/
def Cell (n lo K R ν z s c : ℕ) (ε : ℝ) : Prop :=
  ∃ (W : Type) (_ : Bits W) (_ : Finite W) (_ : Nonempty W) (Y : Type) (_ : Finite Y) (_ : Nonempty Y)
    (ptr : W → Fin ν → V n → Fin K → V lo) (T : W → Y → V n → F2) (S : Y → Fin ν → Fin R → Fin K → V lo → F2),
    HasCirc ptr c ∧ (∀ y, HasCirc (fun w => T w y) c) ∧ Pseudorandom s ε (fun ω : W × Y => (ω.1, T ω.1 ω.2)) ∧
    ∀ w x, ((unif Y).pr fun y => T w y x ≠ ∑ i, ∑ t, ∏ a, S y i t a (ptr w i x a)) ≤ 1 / 2 ^ z

/-- There is a noisy local generator, with stretch exponent about 1 + 1/d and secure against size 2^K, for every key
length 2^u with lo ≤ u ≤ hi. -/
def NoisyGeneratorsBetween {k : ℕ} (P : V k → F2) (a b d c lo hi K : ℕ) (ε : ℝ) : Prop :=
  ∀ u, lo ≤ u → u ≤ hi → Src P a b u (u + u / d) (2 ^ K) (2 ^ (c * u)) ε

/-- Composing noisy generators gives a `Cell` whose addresses are up to 2^l times as long as its pointers, with
G = 2^O(l + 1) lookups. The sum of 2^q copies has advantage 2^-E. For errors of probability 2^-z, the generators need
advantage at most 1/(G (z + q)). -/
def CompositionGivesLookups : Prop :=
  ∀ k d b, 0 < d → ∃ x, 0 < x ∧ ∀ (P : V k → F2) (a c n lo l z q E K K' G : ℕ) (ε : ℝ),
    2 * a ≤ b → G = 2 ^ (x * (l + 1)) → x ≤ lo → lo ≤ n → n ≤ lo * 2 ^ l → 1 ≤ z → E + n + q + 3 ≤ 2 ^ q →
    (G * (z + q) : ℕ) * ε ≤ 1 → K' + (x + c) * (E + n + q) + G * (z + q) ≤ K →
    NoisyGeneratorsBetween P a b d c lo n K ε →
    Cell n lo G (2 ^ (G * (z + q))) (2 ^ q) z (2 ^ K') (2 ^ ((x + c) * (n + q) + G * (z + q))) (1 / 2 ^ E)

/-! ## Step 4: a table in two parts, by rounds -/

/-- The invariant of the rounds: a pseudorandom table in two parts, up to rare errors.

An entry of F has an address x of N bits, and a block of f bits for each of at most P players. Up to 2^M rows, which
share the string w and have independent secrets, are jointly pseudorandom. Except with probability 2^-z over the secret,
an entry is the sum of two parts. The players' part has at most 2^La₁ products, in which the factor of each player
ignores that player's block. The referee's part has at most 2^La₂ products, in which E ignores the secret and `Wt`
ignores the address. -/
def NoisyTwoPart (N f P La₁ La₂ z s M : ℕ) (ε : ℝ) : Prop :=
  ∃ (Pl : Type) (_ : Fintype Pl) (_ : Nonempty Pl) (W : Type) (_ : Finite W) (_ : Nonempty W)
    (Sec : Type) (_ : Finite Sec) (_ : Nonempty Sec) (J₁ : Type) (_ : Fintype J₁) (J₂ : Type) (_ : Fintype J₂)
    (F : W → Sec → V N → (Pl → V f) → F2) (h : W → Sec → J₁ → Pl → V N → (Pl → V f) → F2)
    (E : W → J₂ → V N → (Pl → V f) → F2) (Wt : W → Sec → J₂ → (Pl → V f) → F2),
    Fintype.card Pl ≤ P ∧ Fintype.card J₁ ≤ 2 ^ La₁ ∧ Fintype.card J₂ ≤ 2 ^ La₂ ∧
    (∀ (O : Type) [Fintype O], Fintype.card O ≤ 2 ^ M →
      Pseudorandom s ε fun (ω : W × (O → Sec)) (p : V N × (Pl → V f) × O) => F ω.1 (ω.2 p.2.2) p.1 p.2.1) ∧
    (∀ w σ j l x y y', (∀ l', l' ≠ l → y l' = y' l') → h w σ j l x y = h w σ j l x y') ∧
    ∀ w x y, ((unif Sec).pr fun σ => F w σ x y ≠ ∑ j, ∏ l, h w σ j l x y + ∑ j, E w j x y * Wt w σ j y) ≤ 1 / 2 ^ z

/-- The invariant holds trivially if the referee may have one product for each address. Also, all its bounds may be
weakened. -/
def NoisyTwoPartBaseAndMono : Prop :=
  (∀ N f z s M, NoisyTwoPart N f 1 0 N z s M 0) ∧
  ∀ N f P P' La₁ La₁' La₂ La₂' z z' s s' M M' ε ε',
    P ≤ P' → La₁ ≤ La₁' → La₂ ≤ La₂' → z' ≤ z → s' ≤ s → M' ≤ M → ε ≤ ε' →
    NoisyTwoPart N f P La₁ La₂ z s M ε → NoisyTwoPart N f P' La₁' La₂' z' s' M' ε'

/-- A two-part decomposition that names its digest ζ, as in Lemma 17.18(a). Every function of K lookups is a sum of 2^A
terms for the referee and 2^B products over T players.

A term for the referee is a fixed coefficient E, times a factor that sees the pointers only through the digest, which
has m bits. In a product over the players, each factor ignores the block of its player. Pointers and blocks have f
bits. -/
def DecomposesWithDigest (K f T m A B : ℕ) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (Z : Type) (_ : Fintype Z)
    (ζ : (Fin K → V f) → (L → V f) → Z) (E : Fin (2 ^ A) → (Fin K → V f) → (L → V f) → F2),
    Fintype.card L = T ∧ Fintype.card Z ≤ 2 ^ m ∧
    ∀ (Φ : (Fin K → F2) → F2) (S : V f → (L → V f) → F2),
      ∃ (W : Fin (2 ^ A) → Z → (L → V f) → F2) (h : Fin (2 ^ B) → L → (Fin K → V f) → (L → V f) → F2),
        (∀ ι i p y y', (∀ j, j ≠ i → y j = y' j) → h ι i p y = h ι i p y') ∧
        ∀ p y, Φ (fun a => S (p a) y) = (∑ r, E r p y * W r (ζ p y) y) + ∑ ι, ∏ i, h ι i p y

/-- A form of Lemma 17.18(a). A digest that serves each single lookup gives a decomposition of every function of K < 2^Q
lookups, with about Q + 1 times as many players and bits of digest. -/
def DigestDecomposesLookups : Prop :=
  ∀ K f T m a b Q A B, 0 < T → K < 2 ^ Q → LookupMatrices.FMerge K f T m (2 ^ a) (2 ^ b) →
    (Q + 1) * K * (a + Q + 1) ≤ A → Q + (Q + 1) * K * (a + Q + 1) + K * (b + T + 3) ≤ B →
    DecomposesWithDigest K f ((Q + 1) * T + 1) ((Q + 1) * m) A B

/-- One round. A table in two parts on N' address bits gives one on N address bits, if a digest and the index of a
referee's term fit in N' bits. There are T more players, and the referee has no more products than before. -/
def RoundLengthensAddress : Prop :=
  ∀ (N N' lo K κ ρ q f lam T m A Bq P La₁ La₂ z s s₁ γ M B : ℕ) (ε ε₁ : ℝ),
    K ≤ 2 ^ κ → lo + κ ≤ lam → f ≤ lam → DecomposesWithDigest K lam T m A Bq → m + q + A ≤ N' → ρ + Bq ≤ La₁ →
    N + N' + q + A + γ + K * lam + (T + P) * f + M + 8 ≤ B → s + 2 ^ (4 * B) ≤ s₁ →
    Cell N lo K (2 ^ ρ) (2 ^ q) (z + 1) s₁ (2 ^ γ) ε₁ →
    NoisyTwoPart N' f P La₁ La₂ (z + q + A + 1) s₁ (M + T * f) ε →
    NoisyTwoPart N f (T + P) (La₁ + q + A + 1) La₂ z s M (ε + 2 ^ B * ε₁)

/-! ## Step 5: pads -/

/-- Rare errors cost only one product. Let each table of an array have at most 2^La ones on every subcube in the
directions G, where G has enough columns. Set the coordinates in D₀ to zero. Then the array is a single product at any
cut S of Y, modulo tables that are blind to D₀ and to t columns of G. -/
def SparseErrorsSplit : Prop :=
  ∀ (X A B : Type) [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
    (La a t K : ℕ) (Y G D₀ S : Finset X) (col : X → Fin K),
    Disjoint Y G → Fintype.card A * Fintype.card B ≤ 2 ^ a → 16 * (La + a + #Y + t + 3) ≤ K →
    ∀ T : A → B → Table X,
      (∀ al be (o : X → F2), #(univ.filter fun x : X → F2 => (∀ c ∉ G, x c = o c) ∧ T al be x = 1) ≤ 2 ^ La) →
      ∃ (P : A → Table X) (Q : B → Table X), (∀ al, P al ∈ Bl (D₀ ∪ (Y \ S))) ∧ (∀ be, Q be ∈ Bl (D₀ ∪ (Y ∩ S))) ∧
        ∀ al be, (fun x => T al be (zeroOn D₀ x)) + P al * Q be ∈
          Keys.Node.thin D₀ (fun _ : Unit => G) (fun _ => col) t

/-- The counterpart of Proposition 18.25 with errors. Tables in two parts give pads, if they exist for every error bound
2^-z and block length f up to n + 1, with 2^(t(z + u)) products for the players and 2^(t(f + u)) for the referee. -/
def NoisyTwoPartGivesPads : Prop :=
  ∀ (Pl : Type) [Fintype Pl] [Nonempty Pl] (n g u P t cost terms L L' : ℕ),
    Halving.Players (Fin P) Pl cost terms → 2 ≤ g → Fintype.card Pl ≤ g ^ 2 →
    cost * (P + 1) ≤ g ^ g → t + 2 ≤ g ^ g → terms ≤ u → P ≤ u → n + L + 2 ≤ L' → 2 * n + L' ≤ 2 ^ u →
    (∀ z f, 1 ≤ z → z ≤ n + 1 → 1 ≤ f → f ≤ n + 1 →
      NoisyTwoPart n f P (t * (z + u)) (t * (f + u)) z (2 ^ L') (2 * n) (lv L')) →
    LookupMatrices.HasPads n g u L

/-! ## Step 6: the weak pseudorandom function -/

/-- A `Cell` with up to 2^κ lookups gives a weak pseudorandom function with O(κ + α + 1) layers of quadratic
polynomials. Here 2^(α + 1) - 1 votes are enough to correct the errors at all addresses. -/
def DecSt : Prop :=
  ∃ c, ∀ n lo K κ ρ q ζ α σ γ L L', K ≤ 2 ^ κ → 4 * n + 5 ≤ ζ * 2 ^ α →
    lo ≤ σ → κ ≤ σ → ρ ≤ σ → q ≤ σ → 2 ^ (α + 1) ≤ σ → L + 1 ≤ 2 ^ σ → L + γ + c * (n + σ) ≤ L' →
    Cell (4 * n + 3) lo K (2 ^ ρ) (2 ^ q) (ζ + 2) (2 ^ L') (2 ^ γ) (1 / 2 ^ L') →
    HasWeakPrf n (c * (κ + α + 1) * σ) (c * (κ + α + 1)) L

/-! ## Step 7: the hint problem -/

/-- Given M noisy samples at uniform positions, a circuit of size s that outputs two candidates includes the key with
probability at most 1/4. -/
def KeyHardToList {k : ℕ} (P : V k → F2) (a b u M s : ℕ) : Prop :=
  AnyPredicate.Hid
    (fun ω : (Fin M → Fin k → V u) × (V u → F2) × (Fin M → Fin (b + 1)) => (ω.1, lab P a ω.1 ω.2.1 ω.2.2))
    (fun ω => ω.2.1) 1 s (1 / 4)

/-- If Ω((b + 1)²) samples for each key bit are pseudorandom, then the key is hard to list, and the predicate has at
least one input. -/
def PseudorandomSamplesHideKey : Prop :=
  ∃ c, ∀ (k : ℕ) (P : V k → F2) (a b u M s τ : ℕ),
    2 * a ≤ b → u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → c * (b + 1) ^ 2 * 2 ^ u ≤ M →
    Uni P a b u (Fin M) (s + 2 ^ (c * τ + c)) (1 / 8) → 0 < k ∧ KeyHardToList P a b u M s

/-- The key is hard to list from sorted samples. Each sample adds one key bit to Q, and there are exactly G samples for
each position of that bit. Two candidates include the key with probability at most 3/8. -/
def KeyHardToListSorted {k : ℕ} (Q : V k → F2) (a b u G s : ℕ) : Prop :=
  AnyPredicate.Hid
    (fun ω : (V u × Fin G → Fin k → V u) × (V u → F2) × (V u × Fin G → Fin (b + 1)) =>
      (ω.1, fun r => lab Q a ω.1 ω.2.1 ω.2.2 r + ω.2.1 r.1))
    (fun ω => ω.2.1) 1 s (3 / 8)

/-- The key stays hard to list when the samples are sorted. The reduction uses B times as many samples as it keeps,
where B is about the logarithm of the number kept. -/
def SortedSamplesHideKey : Prop :=
  ∃ c, ∀ (k : ℕ) (Q : V k → F2) (a b u G B M s τ : ℕ),
    u ≤ τ → k ≤ τ → M ≤ 2 ^ τ → G * (2 ^ u * B) ≤ M → 8 * (2 ^ u * G) ≤ 2 ^ B →
    KeyHardToList (xorFirstBit Q) a b u M (s + 2 ^ (c * τ + c)) → KeyHardToListSorted Q a b u G s

/-- The counterpart of Lemma 16.3 with noise. Sorted samples that hide the key give a hard planted distribution, with
2^u hidden bits and labels indexed by J. Up to R samples encrypt each bit of a label. -/
def NoisySamplesGiveLabels : Prop :=
  ∃ c, ∀ (J : Type) [Fintype J] (k : ℕ) (Q : V k → F2) (a b u R G s τ : ℕ),
    2 * a ≤ b → 1 ≤ u → u ≤ τ → k ≤ τ → 2 ^ u * G ≤ 2 ^ τ → 2 * Fintype.card J * R ≤ G → c * (b + 1) ^ 2 * (τ + 1) ≤ R →
    KeyHardToListSorted Q a b u G (2 * s + 2 ^ (c * τ + c)) → AnyPredicate.Lock (2 ^ u) J (2 ^ (c * τ + c)) s

/-- Pseudorandom noisy samples and a sampler with one output bit give a length-doubling generator with a public index
and advantage 2^-E. Its seed has ν parts, each with 2^u + 1 words of h bits. -/
def NoisySamplesGiveGenerator : Prop :=
  ∃ c, ∀ (k : ℕ) (P : V k → F2) (a b u h z ν l μ τ E K K' : ℕ) (ε : ℝ),
    l = ν * (h * (2 ^ u + 1)) → 2 * l ≤ 2 ^ μ → μ + 3 ≤ z → μ ≤ τ → u ≤ τ → k ≤ τ → 1 ≤ h → h ≤ τ →
    E + μ + 3 ≤ ν → K' + 6 * E + c * τ + c ≤ K → h * ε ≤ 1 / 8 →
    HasWordSampler a b h 1 z → Uni P a b u (Fin (2 * l)) (2 ^ K) ε →
    LongLabels.Gen l (2 * l) (2 ^ (c * τ + c)) (2 ^ K') (1 / 2 ^ E)

/-- The hint problem with 2^y hidden bits is hard for size 2^κ, if noisy parities are pseudorandom against size
2^O(κ + y) at all key lengths from 2^z on. Here z is at most a constant fraction of y. -/
def ParitiesMakeHintHard : Prop :=
  ∀ k d b, 0 < d → ∃ F z₀, 0 < F ∧ ∀ a z y κ, 2 * a ≤ b → z₀ ≤ z → F * z ≤ y → F * (κ + y) ≤ 2 ^ z →
    (∀ u, z ≤ u → Uni (xr k) a b u (V (u + u / d)) (2 ^ (F * (κ + y))) (1 / (u : ℝ) ^ 2)) →
    ¬ThreeXors.HintSolved (2 ^ y) ((2 ^ y) ^ 3) (2 ^ κ)

/-! ## Simple facts -/

theorem Src.mono {k : ℕ} {P : V k → F2} {a b u m s s' c c' : ℕ} {ε ε' : ℝ} (h : Src P a b u m s c ε)
    (hs : s' ≤ s) (hc : c ≤ c') (he : ε ≤ ε') : Src P a b u m s' c' ε' := by
  obtain ⟨W, i1, i2, i3, place, a1, a2⟩ := h
  exact ⟨W, i1, i2, i3, place, a1.mono hc, Pseudorandom.mono a2 hs he⟩

theorem Uni.mono {k : ℕ} {P : V k → F2} {a b u s s' : ℕ} {I : Type} [Finite I] {ε ε' : ℝ} (h : Uni P a b u I s ε)
    (hs : s' ≤ s) (he : ε ≤ ε') : Uni P a b u I s' ε' :=
  Pseudorandom.mono h hs he

/-- A uniform hypergraph can serve as its own public string. -/
theorem Uni.src {k : ℕ} {P : V k → F2} {a b u m s c : ℕ} {ε : ℝ} (h : Uni P a b u (V m) s ε) : Src P a b u m s c ε :=
  ⟨_, inferInstance, inferInstance, inferInstance, fun w => w, IsProj.id.hasCirc, h⟩

theorem Cell.mono {n lo K R ν z s s' c c' : ℕ} {ε ε' : ℝ} (h : Cell n lo K R ν z s c ε) (hs : s' ≤ s) (hc : c ≤ c')
    (he : ε ≤ ε') : Cell n lo K R ν z s' c' ε' := by
  obtain ⟨W, i1, i2, i3, Y, i4, i5, ptr, T, S, a1, a2, a3, a4⟩ := h
  exact ⟨W, i1, i2, i3, Y, i4, i5, ptr, T, S, a1.mono hc, fun y => (a2 y).mono hc, a3.mono hs he, a4⟩

/-- A parity of k + 1 bits adds its first bit to a parity of k bits, which is the shape that the labels need. -/
theorem xr_succ (k : ℕ) : xr (k + 1) = xorFirstBit (xr k) := funext fun w => (Fin.sum_univ_succ w).trans (add_comm _ _)

end NoisyParity
