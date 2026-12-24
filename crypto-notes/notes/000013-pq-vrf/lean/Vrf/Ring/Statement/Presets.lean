import Vrf.Ring.Statement.Order
import Vrf.Ring.Statement.Code
import Vrf.Ring.Statement.SharedAscon
/-! # The parameters of the code and the size of its proof (calc.py; the class Proof of ref.py) -/
noncomputable section
namespace Vrf.Ring
open Classical Fintype Vrf.Vole

/-- What is left open in the proof system: the tables of the residue masks with their field, the sizes of hashes, the seed
tree, and the number of masks for the degree check. -/
structure Frame where
  (G : Gadget) (z : Sizes) (Seed Com P : Type) (dm : ℕ) (deg : 0 < dm)
  [finS : Fintype Seed] [zeroS : Inhabited Seed] [finC : Fintype Com] [zeroC : Inhabited Com]
  (tree : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))) (cap : ℕ) (formed : Tr.Formed tree)
attribute [instance] Frame.finS Frame.zeroS Frame.finC Frame.zeroC
/-- τ groups, a challenge of b bits, the bits of work, the most seeds in an opening, and the degree d. -/
structure Preset where
  (τ b work cap d : ℕ) (groups : τ ≠ 0 := by decide) (two : 1 < d := by decide)
namespace Preset
instance (p : Preset) : NeZero p.τ := ⟨p.groups⟩
/-- The depths are as equal as possible, and the tree is that of Statement/Order.lean. The answer at `grind` holds the 128 − b
spare bits below the bits of work. -/
@[reducible] def frame (p : Preset) : Frame where
  G := Crt.even p.τ p.b
  z := { Code.sizes with num := 2 ^ (128 - p.b), den := 2 ^ (128 - p.b + p.work), pos := inferInstance }
  Seed := BitVec 128
  Com := BitVec 256
  P := ℕ
  dm := p.d - 1
  deg := Nat.sub_pos_of_lt p.two
  tree := (Order.heap _ 2, Order.heap _ 3)
  cap := p.cap
  formed := Order.formed
/-- The set of the code, for the count of bytes. -/
def code : Preset := { τ := 11, b := 121, work := 9, cap := 106, d := 9 }

/-- The fields of a proof, as bits and number: the salt, the corrections of the first group and of the others, the garbled
bits, the lines, the coefficients, the seeds, the hidden commitments, the challenge and the counter. -/
def layout (p : Preset) (direct held masks : ℕ) : List (ℕ × ℕ) :=
  [(128, 1), (direct, 1), (held, p.τ - 1), (masks, card p.frame.G.E), (128, 4), (128, p.d - 1), (128, p.cap),
    (256, p.τ), (128, 1), (32, 1)]
/-- Whole bytes, with the 40 of the value. -/
def bytes (p : Preset) (direct held masks : ℕ) (value : ℕ := 40) : ℕ :=
  (((p.layout direct held masks).map fun x => x.1 * x.2).sum + 7) / 8 + value
end Preset

/-- The tree of the code is this tree at eleven groups of 2^11 leaves. -/
def OrderPins : Prop := Code.setup.tree = (Order.heap _ 2, Order.heap _ 3)
/-- For the code a verification counts as 90,752 calls, and the prover gives up with chance at most 2^-744, after any number of calls. -/
def CodeStall : Prop := (∀ X M, Code.setup.nv X M = 90752 ∧ (Code.setup.whole X M).faker.stuck ≤ 1 / 2 ^ 1000) ∧
  ∀ q, Code.setup.stall q ≤ 1 / 2 ^ 744
/-- **The size of the proof.** -/
def ProofBytes : Prop := ∀ X M : Type,
  Preset.code.bytes (card (Wire c10)) (card (Wire c10)) (card (Code.setup.whole X M).S.Mask) = 4428

end Vrf.Ring
