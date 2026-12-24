import ConcreteGap.Circuit.Run
import ConcreteGap.Circuit.Code
import ConcreteGap.Circuit.Order
import ConcreteGap.Circuit.Visit
import ConcreteGap.Circuit.Masks
import ConcreteGap.Circuit.Hash
import ConcreteGap.Circuit.Compaction

/-!
# The size of the protocol

The gates of both parties, step by step. The term that matters is `passCost`, about `1.6 q` for each party.
-/

namespace ConcreteGap.Parameters
open Complexity Circuit Layout Finset

variable (p : Parameters)

/-- The gates with which `X` chooses its positions in a bucket of the class `y`. -/
def bucketCost (X : Party) (y : List F2) : ℕ :=
  if X = alice then p.a * (4 * #{j ∈ range p.K | p.word j = y} + quadraticCost p.a)
  else (p.a + 1) * (p.a * (3 * p.a + 1)) + p.a * 2 ^ p.a

/-- The gates with which `X` chooses all positions and sends them to the rows. -/
def positionsCost (X : Party) : ℕ :=
  treeSum p.forks (fun y => p.columns / 2 ^ (y.length + 1) * (2 ^ p.a * (4 * p.a)))
    (fun y => p.columns / 2 ^ y.length * p.bucketCost X y) (p.depth 0) []

/-- The gates with which one party reads a symbol of each row. -/
def passCost : ℕ := p.columns * (2 ^ p.a * (p.code.sums.length + p.lam * p.code.gates))

/-- The gates with which one party deals its symbols. -/
def dealCost : ℕ :=
  treeSum p.forks (fun y => p.columns / 2 ^ (y.length + 1) * (2 ^ p.a * (4 * (p.lam + y.length)))) (fun _ => 0) (p.depth 0) []

/-- All gates before the first stage. -/
def preparationCost : ℕ :=
  ∑ y ∈ p.classes, p.columns / 2 ^ y.length * drawCost p.a p.W +
    p.positionsCost alice + p.positionsCost bob + 2 * (p.passCost + p.dealCost)

/-- The gates of both parties in one visit, until the label is told. -/
def openingCost (j : ℕ) : ℕ :=
  2 * (decoderCost p.a + 2 * 2 ^ p.a * (p.lam + p.depth j)) +
    2 * ((p.hullSize (p.word j) j - 1) * (10 * p.a + 2)) + 3 * (p.hullSize (p.word j) j * (4 * p.a + 2)) +
    p.a * (3 * p.a + 11) + (p.label j).length * (2 * p.a + 9)

/-- The gates with which one party decides whether the `n`-th switch of a visit is spent. -/
def spentCost (j n : ℕ) : ℕ :=
  ∑ k ∈ range j, if meet (p.word k) (p.word j) = n then crossCost p.toLayout p.a k j + 1 else 0

/-- The gates of both parties in one visit. -/
def visitCost (j : ℕ) : ℕ := p.openingCost j + ∑ n ∈ range (p.depth j), (2 * p.spentCost j n + 18) + 2

/-- The gates with which one party computes the masks of a stage. -/
def masksCost (j : ℕ) : ℕ := maskCost (p.stage j).maskField (p.stage j).θ (p.talkLength j) (p.buckets j)

/-- The gates with which one party turns the symbols of a stage into the next seed. -/
def digestCost (j : ℕ) : ℕ :=
  compactCost (p.windows j) (p.stage j).μ (p.stage j).κ p.lam +
    hashCost (p.stage j).hash (p.arrayLength j) (p.seedLength (j + 1)) + p.samplerLength (j + 1)

/-- The gates of both parties in one stage. -/
def stageCost (j : ℕ) : ℕ := p.buckets j * p.visitCost j + 2 * (p.masksCost j + p.digestCost j)

/-- All coins and gates. -/
noncomputable def size : ℕ := p.coinCount + (p.preparationCost + ∑ j ∈ range p.K, p.stageCost j)

/-- What the wiring needs: the classes are all leaves of the tree of switches, and the deeper ones come first. -/
def _root_.ConcreteGap.Layout.Wired (L : Layout) : Prop :=
  (leaves L.forks (L.depth 0) []).toFinset = L.classes ∧ ∀ j < L.K, ∀ k < j, L.depth j ≤ L.depth k

end ConcreteGap.Parameters
