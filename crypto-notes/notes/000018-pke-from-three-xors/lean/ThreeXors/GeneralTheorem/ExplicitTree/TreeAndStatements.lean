import ThreeXors.AnyPredicate.NoisyParities.NoisySamplesAndSteps
import ThreeXors.Compression.RunningTime.BaseDataOfNoise
import ThreeXors.GeneralTheorem.ExplicitTree.MonotonicityOfHardness
import ThreeXors.GeneralTheorem.Parameters.FamiliesOfSizedTrees
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.IndependentFactors.QuadraticGenerator.WeakeningHypotheses
import ThreeXors.Pads.TwoPartDecomposition.LowDegreeModuloProducts
import ThreeXors.Statements.GeneralTheorem

/-! # The paper's tree, and the steps of Theorem 29.11

This file defines the tree of Construction 18.13, its pads, and the hypothesis H(z; L) of Definition 29.5. It then
states the steps from this hypothesis to encryption and obfuscation, in the order of Section 29, and the conditions for
pads of Section 18.6. The other files of this folder prove them. The notation for polynomial-time families is explained
in `Parameters/StatementsAtScales`.

The statements on LPN at the end serve another paper, and the theorems of this one do not need them. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Finset Notions Pke.Keys Pke.BiasedNoise Pke.BiasedNoise.Node Pke.IndependentFactors Pke.Split Unif Time
  Pke.WeakPrfs Pke.WeakPrfs.Lin Pke.Schemes

/-! ## The tree and its pads -/

/-- The shape of the tree of Construction 18.13. There are 2 (κ + 1) tiers, a node leaves five segments of each tier
unused, and a step picks z columns. -/
def shape (κ : ℕ) {ω z : ℕ} (hω : 0 < ω) (hz : 0 < z) : Shape where
  half := κ + 1
  h := 5
  steps := Generic.steps κ
  t := z
  cols φ := Generic.columns κ ω z (φ.1 * (Generic.steps κ + 5) + φ.2)
  steps_pos := Nat.succ_pos _
  t_pos := hz
  t_le _ := Nat.le_mul_of_pos_right _ (by positivity)

/-- The segment of each coordinate. The segments are consecutive intervals, and the last one takes all remaining
coordinates. -/
def floor (κ : ℕ) {ω z : ℕ} (hω : 0 < ω) (hz : 0 < z) (n : ℕ) : Fin n → (shape κ hω hz).Floor :=
  fun x => Shape.floorOf _ κ.succ_pos (fun r => z * Generic.start κ ω r) x

/-- Definition 18.10: the mask system T has (s, ε)-pads of width `idx`. As in the paper, the key is uniform in an
arbitrary finite set. The reductions use `PadTree.Holds`, in which it is a string of bits. -/
def HoldsK {X : Type} [DecidableEq X] [Fintype X] (T : PadTree X) (idx s : ℕ) (ε : ℝ) : Prop :=
  ∀ (D : Finset X) (S : T.Node → Finset X),
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (P Q : Ω → T.Node → V idx → Table X),
    (∀ k y a, P k y a ∈ Bl (T.win D S y 0)) ∧ (∀ k y b, Q k y b ∈ Bl (T.win D S y 1)) ∧
    (law fun (p : Ω × (V idx × V idx → T.mask D)) (i : V idx × V idx) =>
      (p.2 i : Table X) + ∑ y, P p.1 y i.1 * Q p.1 y i.2)
      ≈[s, ε] law fun (t : V idx × V idx → Bl D) (i : V idx × V idx) => (t i : Table X)

/-- The tree has (s, ε)-pads (Section 18.6): for all labels and columns, each truncated tree with ω products at a node
has pads of width 4ℓ, where ℓ = ω² z. -/
def PadsI (κ ω z n s : ℕ) (ε : ℝ) : Prop :=
  ∀ (hω : 0 < ω) (hz : 0 < z) {C : Codes} (label : Fin n → C.Label)
    (col : Fin n → (shape κ hω hz).Node → ∀ φ, Fin ((shape κ hω hz).cols φ)),
  ∀ d ≤ (Shape.system (floor κ hω hz n) label col).last,
    HoldsK ((Shape.system (floor κ hω hz n) label col).padTree (Fin ω) d 0) (4 * (ω * (ω * z))) s ε

theorem PadsI.mono {κ ω z n s s' : ℕ} {ε ε' : ℝ} (h : PadsI κ ω z n s ε) (hs : s' ≤ s) (hε : ε ≤ ε') :
    PadsI κ ω z n s' ε' := fun hω hz _ label col d hd D S =>
  let ⟨Ω, i, j, P, Q, hP, hQ, hides⟩ := h hω hz label col d hd D S
  ⟨Ω, i, j, P, Q, hP, hQ, Indist.mono hides hs hε⟩

/-- Definition 29.5: the hypothesis H(z; L) in the setting (W, j), which consists of (Pads), (Shallow) and (Hint). -/
def HypI (κ W j z L : ℕ) : Prop :=
  PadsI κ (2 ^ j) z (Generic.U κ j * z) (2 ^ L) (lv L) ∧
  HasWeakPrf (Generic.U κ j * z) (W * z) W L ∧
  HintHardAt ((W + 1) * z) L

theorem HypI.mono {κ W j z L L' : ℕ} (h : HypI κ W j z L) (le : L' ≤ L) : HypI κ W j z L' :=
  ⟨h.1.mono (Nat.pow_le_pow_right two_pos le) (lv_le le), h.2.1.mono le, h.2.2.mono le⟩

/-- The tree fits on n coordinates, as in Theorem 18.14. Below, u = ω z and ℓ = ω u. -/
structure Fit (κ : ℕ) {ω z : ℕ} (hω : 0 < ω) (hz : 0 < z) (n : ℕ) : Prop where
  segments : Generic.segments κ ≤ ω
  /-- Part (a): 24 ℓ ≤ n. -/
  short : 24 * (ω * (ω * z)) ≤ n
  /-- Part (a): there are at most 2^u nodes. -/
  card_node : Fintype.card (shape κ hω hz).Node ≤ 2 ^ (ω * z)
  cols : ∀ φ, (shape κ hω hz).cols φ ≤ n
  /-- Part (e): a segment has many more columns than there are coordinates in the segments below it. -/
  wide : ∀ φ, ω * (10 * (ω * (ω * z)) + #{x | (shape κ hω hz).rank (floor κ hω hz n x) < (shape κ hω hz).rank φ}) ≤
    (shape κ hω hz).cols φ
  /-- A segment with z y columns has at least 24 ℓ y^κ coordinates, so that the columns of κ steps will overlap. -/
  big : ∀ φ, 24 * (ω * (ω * z)) * (shape κ hω hz).cols φ ^ κ ≤ #{x | floor κ hω hz n x = φ} * z ^ κ

/-- Theorem 18.14(a) and (e): if ω = 2^j is large enough, the tree fits on any n ≥ ω^E z coordinates. -/
def TreeFitsCoordinates : Prop := ∀ κ j z n (hz : 0 < z), 0 < κ →
  Generic.segments κ * (Generic.segments κ + Generic.E κ * j + 2) ≤ 2 ^ j →
  Generic.U κ j * z ≤ n → Fit κ (Nat.two_pow_pos j) hz n

/-! ## One scale -/

/-- The numbers of a tree that fits on n coordinates: the ratio ω and the scale z of Definition 29.3. Here `ka` is the
paper's κ, and the constant m bounds the numbers of regions and parts in the signature. -/
structure Base (ka m : ℕ) : Type where
  (ω z n : ℕ)
  ωp : 0 < ω
  zp : 0 < z
  le : m ≤ ω
  fit : Fit ka ωp zp n

variable {ka m : ℕ}

/-- The shape of the tree: its tiers, segments and columns. -/
abbrev Base.τ (B : Base ka m) : Shape := shape ka B.ωp B.zp

/-- The segment of each coordinate. -/
abbrev Base.floor (B : Base ka m) : Fin B.n → B.τ.Floor := GeneralProof.floor ka B.ωp B.zp B.n

/-- The paper's u = ω z. There are at most 2^u nodes. -/
abbrev Base.u (B : Base ka m) : ℕ := B.ω * B.z
instance (B : Base ka m) : Nonempty (Fin B.ω) := ⟨⟨0, B.ωp⟩⟩

/-- The numbers of the tree, and the length 2^n of a table, are computable in polynomial time. -/
structure UBase {α : Type} (e : α → Unif.Tree) (B : α → Base ka m) : Prop where
  ω : PTime e fun a => (B a).ω
  z : PTime e fun a => (B a).z
  /-- The number of points of a table. -/
  points : PTime e fun a => 2 ^ (B a).n

/-- For every choice of labels and columns, at level L: the truncated trees have pads, their row schemes are secure, and
so is the quadratic generator at every cut. These are the first two conditions for hard data in Definition 27.19. Here k
stands for the paper's k₀, and `lam` is the length of a pad's key at one node. -/
def Base.Laws (B : Base ka m) (k lam L : ℕ) : Prop :=
  ∀ {C : Codes} (label : Fin B.n → C.Label) (col : Fin B.n → B.τ.Node → ∀ φ, Fin (B.τ.cols φ)),
  PadsAndRows (Shape.system B.floor label col) (Fin B.ω) (Fin (2 ^ B.u)) (Fin (2 ^ (8 * B.u))) lam (4 * (k * B.u))
    (2 ^ L) (lv L) ∧
  ∀ {Src : Type} {b : ℕ} (top : (shapeLevels B.floor label col).B = b + 1)
    (Φ : Quad.Frame B.τ.Node (Fin B.ω) (Fin (2 ^ B.u)) (Fin (2 ^ (8 * B.u))) C b) (Sr : Sources C b Src),
    Φ.len ≤ k → Fintype.card C.Chunk ≤ 2 ^ B.u →
      (Sr.cutLaw Φ lam (shapeLevels B.floor label col) top).Holds (2 ^ L) (lv L)

/-- A form of Lemma 29.6, without its clause on the circuit pair. (Pads), (Shallow) and (Hint) at level 9 L give
`Base.Laws` at level L, provided that L ≥ K n. -/
def HypothesisGivesHardData : Prop := ∃ K k₀ y₀ : ℕ, ∀ {ka m k w D y L : ℕ} (B : Base ka m),
  0 < k → k ≤ m → y₀ ≤ y → w ≤ y → k₀ * y ≤ B.u → 22 * (w + 6) ≤ B.u → K * B.n ≤ L →
  PadsI ka B.ω B.z B.n (2 ^ (9 * L)) (lv (9 * L)) → HasWeakPrf B.n w D (9 * L) → HintHardAt y (9 * L) →
  ∃ lam, B.Laws k lam L

/-- A form of part (i) of Proposition 29.10. A public random string gives a noisy encoding with bias 2^-p that saves a
factor 2^ℓ, and it is secure if the data are hard. The first three conditions on the numbers are those for public data
(Definition 27.19), where the circuit pair Γ has size M and total depth D. The last two pay for the step from the noise
system to the encoding. -/
def HardDataGiveEncoding : Prop := ∃ k c : ℕ, 0 < k ∧
  ∀ {m : ℕ} {α : Type} {e : α → Unif.Tree} {B : α → Base Sig.ka m} {D M J p ℓ L L' lam : α → ℕ}
    {Γ : α → Pass.Circuits (Sig.R + 2)},
  k ≤ m → UBase e B → PTime e D → PTime e J → PTime e (fun a => 2 ^ p a) → Pass.UCircuits e Γ →
  (∀ a, c * (D a + 1) ≤ (B a).u ∧ (M a + D a + 2) ^ (c * (D a + 1)) ≤ 2 ^ (B a).u ∧ (Γ a).Fits (M a) (D a) ∧
    30 * (c * (B a).u * (D a + 1) + 1) ≤ p a ∧ 30 * (c * (B a).u * (D a + 1) + 1) + ℓ a ≤ (B a).ω * (B a).u) →
  ∃ Y, PBound e Y ∧ HasNoisyEncoding e (fun a => (B a).n) p ℓ J L fun a =>
    (c * (B a).n ≤ L' a ∧ (B a).Laws k (lam a) (3 * L' a) ∧
      HardCircuit (Γ a) (4 ^ (B a).n) (2 ^ (3 * L' a)) (lv (3 * L' a))) ∧
    (2 ^ L a + 1) * Y a ≤ 2 ^ L' a

/-- A form of part (ii) of Proposition 29.10. A public random string gives a generator that stretches by one bit, and it
is pseudorandom if the data are hard. -/
def HardDataGiveGenerator : Prop := ∀ {ka k m : ℕ} [NeZero k],
  42 ≤ ka → ka * 5 < k → Sig.c₀ (2 * ka + 1) < k → Sig.frameLen (2 * ka + 1) 24 ≤ k → k ≤ m →
  ∀ {α : Type} {e : α → Unif.Tree} {B : α → Base ka m} {J L L' lam : α → ℕ},
  UBase e B → PTime e J → (∀ a, 2 * k + 2 ≤ (B a).u) → (∀ a, L a ≤ L' a) →
  HasGenerator e J L fun a => (B a).Laws k (lam a) (L' a)

/-- The paper's U = ω^E for ω = 2^j, with the κ that the reductions need. At the scale z there are U z coordinates. -/
abbrev U (j : ℕ) : ℕ := Generic.U Sig.ka j

/-- **One scale,** a form of Proposition 29.10. One family of encodings and generators serves all settings, and H(z; F
L) makes them secure at any level L ≥ F n. If c₀ is large enough, the exponent ℓ = Λ z of the saving exceeds any given
multiple `kk` of the exponent p = P z of the bias. -/
def OneScaleForAllSettings : Prop := ∃ (α : Type) (par : α → Unif.Tree) (z J n p ℓ L : α → ℕ) (ok : α → Prop) (F : ℕ),
  HasNoisyEncoding (code par z J n) n p ℓ J L ok ∧ HasGenerator (code par z J n) J L ok ∧
  ∀ kk, ∃ c₀, Generic.Large Sig.ka c₀ ∧ ∀ W j, Generic.Setting c₀ W j → ∃ P Λ, kk * (P + 1) ≤ Λ ∧ ∀ z' ≥ c₀, ∀ J' L',
    ∃ a, par a = Coded.enc (W, 2 ^ j) ∧ z a = z' ∧ J a = J' ∧ n a = U j * z' ∧ p a = P * z' ∧ ℓ a = Λ * z' ∧ L a = L' ∧
      (J' ≤ 2 ^ (U j * z') → F * (U j * z') ≤ L' → HypI Sig.ka W j z' (F * L') → ok a)

/-! ## Two scales

An index is a triple (W, j, m). -/

/-- The index (W, j, m) is one of those in Theorem 29.11: (W, j) is a setting and m ≥ c₀. -/
def Ok (c₀ : ℕ) (i : ℕ × ℕ × ℕ) : Prop := Generic.Setting c₀ i.1 i.2.1 ∧ c₀ ≤ i.2.2

/-- The number n₁ = U² m of coordinates at the larger scale U m. -/
def top (i : ℕ × ℕ × ℕ) : ℕ := U i.2.1 ^ 2 * i.2.2

/-- The numbers W, j and m that the algorithms are given. -/
def args (i : ℕ × ℕ × ℕ) : List ℕ := [i.1, i.2.1, i.2.2]

/-- The paper's H*(m; L): the hypothesis holds at both scales m and U m. -/
def Both (i : ℕ × ℕ × ℕ) (L : ℕ) : Prop := HypI Sig.ka i.1 i.2.1 i.2.2 L ∧ HypI Sig.ka i.1 i.2.1 (U i.2.1 * i.2.2) L

/-- What the algorithms are given for an index that satisfies `Ok`: its numbers, and 2^n in unary, so that they have
time polynomial in 2^n. -/
def inp {ι : Type} (Ok : ι → Prop) (args : ι → List ℕ) (n : ι → ℕ) (i : {i // Ok i}) : Unif.Tree :=
  Coded.enc (args i.1, 2 ^ n i.1)

/-- **Two scales.** One public random string of w bits gives a noisy encoding X for long tables and a generator G on
short ones, if it passes the test Q. The four groups of conditions say the following.
1. The test and X take time polynomial in the length of a table, and G takes much less (`small`).
2. All strings but a fraction 2^-J pass the test.
3. The seed of G has at least J bits. X is correct, with bias 2^-p, and saves a factor 2^ℓ. If `ok` holds, then X and G
are secure at level L.
4. For large c₀, each (W, j, m) has an index φ at which the saving exceeds the power `kk` of the short code. There H*
implies `ok`, and L is high enough for the `best` level β at which H* holds. -/
def TwoScalesForAllSettings : Prop := ∃ (γ : Type) (e : γ → Unif.Tree) (n p ℓ J L w : γ → ℕ) (ok : γ → Prop)
  (Q : (Σ a, V (w a)) → Prop) (n₁ n₂ d σ N c : {x // Q x} → ℕ) (Ω K K' A R : Spaces {x // Q x})
  (X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x))
  (G : ∀ x, V (N x) → V (N x) × F2) (small : {x // Q x} → Unif.Tree) (k : ℕ),
  -- 1. Running time.
  (PTime e w ∧ PTime e (fun a => 2 ^ n a) ∧ PDec (ext e fun a => V (w a)) Q ∧
    UTables (sub (ext e fun a => V (w a)) Q) X σ ∧
    PTree (sub (ext e fun a => V (w a)) Q) small ∧ PTime small n₁ ∧ PTime small n₂ ∧ PTime small (fun x => n x.1.1) ∧
    PTime small (fun x => 2 ^ p x.1.1) ∧ PTime small (fun x => J x.1.1) ∧ UStep small G c) ∧
  -- 2. The test.
  (∀ a, Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) ∧
  -- 3. Correctness, compression and security.
  (∀ x : {x // Q x}, J x.1.1 ≤ N x ∧ (X x).Correct (2 ^ p x.1.1) (1 / 2 ^ p x.1.1) ∧ 0 < σ x ∧
    σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ x.1.1 ≤ 2 ^ (n₁ x + n₂ x) ∧
    (ok x.1.1 → (X x).Secure (2 ^ L x.1.1) (lv (L x.1.1)) ∧ Pseudorandom (2 ^ L x.1.1) (lv (L x.1.1)) (G x))) ∧
  -- 4. The constants.
  ∀ kk, ∃ (c₀ a : ℕ) (φ : {i // Ok c₀ i} → γ) (best : {i // Ok c₀ i} → ℕ), Generic.Large Sig.ka c₀ ∧
    PTree (inp (Ok c₀) args top) (fun i => e (φ i)) ∧
    ∀ i, 2 ^ i.1.2.2 + 8 ≤ J (φ i) ∧ n (φ i) = top i.1 ∧ kk * (best i + n (φ i)) ≤ L (φ i) ∧
      (∀ y : V (w (φ i)), (ext e (fun a => V (w a)) ⟨φ i, y⟩).size + 2 ^ (i.1.2.2 + 4) ≤ 2 ^ (k * n (φ i))) ∧
      (∀ y (h : Q ⟨φ i, y⟩), ((small ⟨⟨φ i, y⟩, h⟩).size + 2 ^ (i.1.2.2 + 4)) ^ kk ≤ 2 ^ ℓ (φ i)) ∧
      ∀ β, Both i.1 (a * (β + top i.1)) → ok (φ i) ∧ β ≤ best i

/-! ## Families of schemes and obfuscators -/

/-- Part (a) of Theorem 29.11, before the lengths are padded. There is a polynomial-time family of schemes in which all
keys but a fraction 2^(-2^m) are correct. If `H i β` holds, attackers of size 2^β have advantage at most 2^-β + 2^-(2^m
+ 1) in the chosen-ciphertext game. -/
def EncI {ι : Type} (e : ι → Unif.Tree) (m : ι → ℕ) (H : ι → ℕ → Prop) : Prop := ExistsUCca e fun i _ _ _ _ E =>
  E.Correct (lv (2 ^ m i)) ∧ ∀ β, H i β → E.Secure (2 ^ β) (lv β + lv (2 ^ m i + 1))

/-- Part (b) of Theorem 29.11, before the lengths are padded. There is a polynomial-time family of obfuscators for l, t
≤ 2^m. All common random strings but a fraction 2^(-2^m) give one that is perfectly correct, and that has advantage 2^(l
- β) against size 2^β for every β with `H i β`. -/
def ObfI {ι : Type} (e : ι → Unif.Tree) (m : ι → ℕ) (H : ι → ℕ → Prop) : Prop :=
  ExistsUPub (fun q : ι × ℕ × ℕ => Unif.Tree.node (e q.1) (Coded.enc q.2)) (fun q => q.2.1) (fun q => q.2.2)
    fun q w _ _ O => q.2.1 ≤ 2 ^ m q.1 → q.2.2 ≤ 2 ^ m q.1 →
      ((unif (V w)).pr fun y => ¬((O y).Errs 0 ∧ ∀ β, H q.1 β → (O y).Hides (2 ^ β) (2 ^ q.2.1 * lv β))) ≤
        lv (2 ^ m q.1)

/-- Theorem 29.11 for the constants c₀ and a, in terms of polynomial-time families. The hypothesis for level β is H*(m;
a (β + n₁)). -/
def GeneralSchemes (c₀ a : ℕ) : Prop := Generic.Large Sig.ka c₀ ∧
  EncI (inp (Ok c₀) args top) (fun i => i.1.2.2) (fun i β => Both i.1 (a * (β + top i.1))) ∧
  ObfI (inp (Ok c₀) args top) (fun i => i.1.2.2) fun i β => Both i.1 (a * (β + top i.1))

/-- The schemes and obfuscators of Theorem 29.11 exist for some constants. -/
def GeneralSchemesExist : Prop := ∃ c₀ a, GeneralSchemes c₀ a

/-- Polynomial-time families of schemes and obfuscators can be padded to the one length 2^(a₀ n), and each of their maps
is then run by one machine. This costs O(n) in the level. -/
def FamiliesRunOnMachines : Prop :=
  ∀ (ι : Type) (Ok : ι → Prop) (args : ι → List ℕ) (n m : ι → ℕ) (H : ι → ℕ → Prop) (k : ℕ),
  (∀ i, Ok i → 0 < n i ∧ m i ≤ n i ∧ (args i).length = k ∧ ∀ x ∈ args i, x ≤ 2 ^ n i) →
  EncI (inp Ok args n) (fun i => m i.1) (fun i => H i.1) → ObfI (inp Ok args n) (fun i => m i.1) (fun i => H i.1) →
  ∃ a₀ b, Generic.Objects Ok args a₀ n m fun i β => H i (β + b * n i)

/-- Proposition 29.12. In a fixed setting, the hypothesis at all polynomial levels, or at a subexponential one, gives
the conclusions of Theorem 11.1 or 11.2. -/
def FixedSettingGivesConclusions : Prop := ∀ c₀ a, GeneralSchemes c₀ a → ∀ W j, Generic.Setting c₀ W j →
  Generic.Gives (HypI Sig.ka W j)

/-- If the security parameter t determines an index φ t in polynomial time, then a family of schemes gives one
polynomial-time scheme. This costs O(log t) in the level. -/
def OneSchemeAlongIndices : Prop := ∀ (ι : Type) (e : ι → Unif.Tree) (m : ι → ℕ) (H : ι → ℕ → Prop) (φ : ℕ → ι),
  EncI e m H → PTree (Coded.enc : ℕ → Unif.Tree) (fun t => e (φ t)) →
  ∃ (S : ℕ → ThreeXors.Scheme) (c N : ℕ), ThreeXors.PolyTime _ _ (fun t => (S t).key) ∧
    ThreeXors.PolyTime _ _ (fun t => (S t).enc) ∧ ThreeXors.PolyTime _ _ (fun t => (S t).dec) ∧
    ∀ t ≥ N, ∀ β ≤ 2 ^ m (φ t), H (φ t) (β + c * t.log2) → (S t).CCA (2 ^ β)

/-! ## Translation from the working definitions -/

/-- The definition of pads with lists, `Generic.Pads`, agrees with the one with subspaces and distributions. -/
def PadsIff : Prop := ∀ (κ ω z n s : ℕ) (ε : ℚ), 0 < ω → 0 < z → (Generic.Pads κ ω z n s ε ↔ PadsI κ ω z n s ε)

/-- (Shallow), as the working definitions state it, implies the form that the reductions use. -/
def ShallowWeakPrfTranslates : Prop := ∀ n w D L, Generic.ShallowWeakPrf n w D L → HasWeakPrf n w D L

/-! ## Sufficient conditions for pads -/

/-- Proposition 18.25. If for all rules D and Z there is a pseudorandom array whose tables are two-part forms for them,
then the tree has pads, with a loss 2^u. The type L indexes the T sets of the rule D. -/
def TwoPartFormsGivePads : Prop := ∀ (κ j z n τ Λ s : ℕ) (ε : ℝ) (L : Type) [Fintype L],
  Generic.Room κ j z n (Fintype.card L) τ Λ →
  (∀ (G : Fin 4 → Finset (Fin n)) (D : L → V n → Finset (Fin n)) (Z : Fin 2 → V n → Finset (Fin n)),
    (Pairwise fun a b => Disjoint (G a) (G b)) → IsRule (G 0) (G 1) D → IsRule (G 2) (G 3) Z →
    ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω)
      (F : Ω → V (4 * (2 ^ j * (2 ^ j * z))) × V (4 * (2 ^ j * (2 ^ j * z))) → Table (Fin n)),
      Pseudorandom s ε F ∧ ∀ k i, LocalGenerators.TwoForm D Z Λ (τ * (#(G 1) + 2 ^ j * z)) (F k i)) →
  PadsI κ (2 ^ j) z n s (2 ^ (2 ^ j * z) * ε)

/-- Proposition 18.26. If for each block length f there is a pseudorandom matrix θ that satisfies the identity (18.5)
for every placement p, then the tree has pads, with a loss 2^u. -/
def TwoPartIdentityGivesPads : Prop := ∀ (κ j z n T τ Λ b s : ℕ) (ε : ℝ),
  Generic.Room κ j z n T (τ + 1) Λ → b ≤ 2 ^ j * z →
  (∀ f, b ≤ f → f ≤ 2 * n → ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (θ : Ω → V n × V n × V n → F2),
    Pseudorandom s ε θ ∧
    ∀ k (p : Fin n → Option (Fin T × Fin f)), (∀ ξ ξ' i i' c, p ξ = some (i, c) → p ξ' = some (i', c) → ξ = ξ') → ∀ a,
      ∃ e : Fin (2 ^ (τ * f + 2 ^ j * z)) → V n → (Fin T → V f) → F2, ∀ o : V n,
      ∃ (W : Fin (2 ^ (τ * f + 2 ^ j * z)) → (Fin T → V f) → F2) (h : Fin (2 ^ Λ) → Fin T → V n → (Fin T → V f) → F2),
        (∀ ι i x y y', (∀ i', i' ≠ i → y i' = y' i') → h ι i x y = h ι i x y') ∧
        ∀ x y, θ k (a, Generic.place p o y, x) = (∑ c, e c x y * W c y) + ∑ ι, ∏ i, h ι i x y) →
  PadsI κ (2 ^ j) z n s (2 ^ (2 ^ j * z) * ε)

/-! ## Learning parity with noise

The noise rate is a/(b + 1). These steps are proved in `StandardLpn`. -/

/-- LPN in dimension D with Q samples and noise rate a/(b + 1) is hard at level L. -/
def LpnHardAt (D Q a b L : ℕ) : Prop :=
  Pseudorandom (2 ^ L) (lv L) fun ω : (Fin Q → V D) × V D × (Fin Q → Fin (b + 1)) =>
    (ω.1, fun i => ∑ l, ω.1 i l * ω.2.1 l + NoisyParity.nz a (ω.2.2 i))

/-- Hardness of LPN, as the working definitions state it, implies `LpnHardAt`. That persists for fewer samples and at
lower levels. -/
def LpnTranslatesAndWeakens : Prop := (∀ D Q a b L, StandardLpn.Hard D Q a (b + 1) L → LpnHardAt D Q a b L) ∧
  ∀ D Q Q' a b L L', Q' ≤ Q → L' ≤ L → LpnHardAt D Q a b L → LpnHardAt D Q' a b L'

/-- Some 2^(2n) × 2^n matrix is pseudorandom at level L and is the sum of a matrix of rank at most 2^α and a sparse
matrix N. Sparse means that any k entries in one column of N are all 1 with probability at most 2^(-ζ k). -/
def HasLowRankPlusSparse (n α ζ L : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Finite Ω) (_ : Nonempty Ω) (I : Type) (_ : Fintype I) (e : Ω → I → V n → F2)
    (v : Ω → I → V n × V n → F2) (N : Ω → V n × V n → V n → F2),
  Fintype.card I ≤ 2 ^ α ∧
  Pseudorandom (2 ^ L) (lv L) (fun ω (q : (V n × V n) × V n) => ∑ c, e ω c q.2 * v ω c q.1 + N ω q.1 q.2) ∧
  ∀ ξ (Y : Finset (V n × V n)), ((unif Ω).pr fun ω => ∀ r ∈ Y, N ω r ξ = 1) ≤ 1 / 2 ^ (ζ * #Y)

/-- The tree has pads if, for each block length f, some pseudorandom matrix is the sum of one of rank 2^(τ f + u) and
one of density 2^-(f + 1). -/
def LowRankPlusSparseGivesPads : Prop := ∀ κ j z n τ Λ f₀ L,
  Generic.Room κ j z n 2 (τ + 1) Λ → f₀ ≤ 2 ^ j * z → L + 5 * n ≤ 2 ^ Λ →
  (∀ f, f₀ ≤ f → f ≤ 2 * n → HasLowRankPlusSparse n (τ * f + 2 ^ j * z) (f + 1) (L + 2 ^ j * z + 1)) →
  PadsI κ (2 ^ j) z n (2 ^ L) (lv L)

/-- LPN in dimension 2^x with noise rate at most 2^-ζ gives such a matrix, with rank 2^x and density 2^-ζ. -/
def LowRateGivesLowRankPlusSparse : Prop := ∀ n x ζ D a b L L', D ≤ 2 ^ x → a * 2 ^ ζ ≤ b + 1 → L + x + 2 * n + 4 ≤ L' →
  LpnHardAt D (2 ^ n) a b L' → HasLowRankPlusSparse n x ζ L

/-- LPN in dimension 2^x with any noise rate below 1/2 gives such a matrix with density 2^-ζ. The rank is 2^(h (x + 1)),
where h is of the order of ζ divided by the square of the bias of the noise. -/
def AnyRateGivesLowRankPlusSparse : Prop := ∃ c, ∀ n x ζ h η D a b L L',
  D ≤ 2 ^ x → 1 ≤ x → 2 * a ≤ b → c * (ζ + 1) * (b + 1) ^ 2 ≤ h * (b + 1 - 2 * a) ^ 2 → h ≤ 2 ^ η →
  L + x + 2 * n + η + c ≤ L' → LpnHardAt D (2 ^ n) a b L' →
  HasLowRankPlusSparse n (h * (x + 1)) ζ L

/-- More than half of 2J + 1 noise bits are 1 with probability at most 2^-T. -/
def MajorityRarelyErrs (a b J T : ℕ) : Prop :=
  ((unif (Fin (2 * J + 1) → Fin (b + 1))).pr fun c => J < #{i | NoisyParity.nz a (c i) = 1}) ≤ 1 / 2 ^ T

/-- For the majority to err with probability at most 2^-T, it suffices that J is of the order of T divided by the square
of the bias. For a noise rate of at most 2^-ζ, the order T/ζ suffices. -/
def MajorityErrorBounds : Prop :=
  ∃ c, ∀ a b J T, (2 * a ≤ b → c * T * (b + 1) ^ 2 ≤ J * (b + 1 - 2 * a) ^ 2 → MajorityRarelyErrs a b J T) ∧
  ∀ ζ, a * 2 ^ ζ ≤ b + 1 → 4 ≤ ζ → c * T ≤ J * ζ → MajorityRarelyErrs a b J T

/-- LPN gives (Shallow), with depth O(log J), if a majority of 2J + 1 noise bits errs with probability at most 2^-(4n +
5). -/
def LpnGivesShallowWeakPrf : Prop := ∃ c, ∀ n D a b J ρ σ L,
  J + 1 = 2 ^ ρ → MajorityRarelyErrs a b J (4 * n + 5) → D ≤ 2 ^ σ → L + 1 ≤ 2 ^ σ → ρ < σ →
  LpnHardAt D (2 ^ (4 * n + 3)) a b (L + ρ + c) → HasWeakPrf n (c * (ρ + 1) * σ) (c * (ρ + 1)) L

/-- LPN gives (Hint) at level L, if a majority of 2J + 1 noise bits errs with probability at most 2^-(L + 2y + 2), and
2^y exceeds a fixed power of J times the dimension. -/
def LpnGivesHardHint : Prop := ∃ c, ∀ y x D a b J ρ L,
  J + 1 = 2 ^ ρ → MajorityRarelyErrs a b J (L + 2 * y + 2) → D ≤ 2 ^ x → c * (ρ + x + 1) ≤ y →
  LpnHardAt D (2 ^ (2 * y)) a b (L + c) → HintHardAt y L

end Pke.GeneralProof
