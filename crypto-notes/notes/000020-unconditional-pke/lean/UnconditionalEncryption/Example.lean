import UnconditionalEncryption.Puzzles

/-!
# The execution of Figure 4

As a test of the definitions, we run the protocol on the small table of Example 11.3, and get the paper's messages and key.
-/

noncomputable section
namespace UnconditionalEncryption.Example
open Complexity

/-- Three blocks of two bits. The puzzle `(a₀, a₁)` reads the positions `a₀`, `a₁` and `a₀ + a₁`, and its solution consists of the
three bits that it reads. -/
abbrev system : PuzzleSystem 2 2 where
  m := 2
  blocks := 3
  pos a j := if ![a 0, a 1, a 0 + a 1] j = 0 then 0 else 1
  vec _ j i := flag (i = j)

abbrev protocol : Protocol := ⟨2, 2, system, system⟩

def A : system.Puzzle := ![0, 0]
def B : system.Puzzle := ![0, 1]
def C : system.Puzzle := ![1, 0]
def D : system.Puzzle := ![1, 1]

/-- Six things, in three blocks of two. -/
def inBlocks {X : Type} (x : Fin 6 → X) (p : system.Place) : X := x ⟨2 * p.1 + p.2, by have : p.1.val < 3 := p.1.2; omega⟩

def table : protocol.Table := fun c => inBlocks (inBlocks
  ![![0, 1, 1, 0, 0, 1],
    ![1, 0, 0, 1, 0, 0],
    ![1, 0, 1, 0, 0, 1],
    ![0, 1, 0, 1, 0, 1],
    ![1, 0, 0, 1, 1, 0],
    ![0, 1, 1, 0, 1, 0]] c.1) c.2

/-- Alice's puzzle for each row, and Bob's puzzle. -/
def coins : protocol.Coins := (inBlocks ![B, D, A, C, B, A], C)

/-- **Example 11.3.** Alice's hidden bits, the two messages, whose flags are 0, and the key. -/
theorem execution :
    protocol.hiddenBits table coins.1 = inBlocks ![1, 0, 0, 1, 0, 1] ∧
    (protocol.transcript table coins).1 = (inBlocks ![![0, 0], ![0, 1], ![1, 1], ![1, 0], ![1, 1], ![0, 1]], 0) ∧
    (protocol.transcript table coins).2 = (![0, 0], 0) ∧ protocol.key table coins = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end UnconditionalEncryption.Example
