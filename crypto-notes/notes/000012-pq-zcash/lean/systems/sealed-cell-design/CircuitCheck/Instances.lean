import CircuitCheck.Soundness
import SealedCellSteps.Blake3Chain
/-! The conclusion of value_sound can be met: the frame of P around each cell of the payment in Blake3Chain.lean, as a child that a first-level step admits. -/
namespace SealedCell.Check
open TowerField RowChecker Leaf Recursion
/-- the row of P in A.3: id 8, rank 0, no child and no accumulator -/
def rowP : Entry := ⟨8, 0, 0, [], 1, false, false, true, none, []⟩
/-- a slot that takes only P at rank 0 -/
def slotP (sh : Prog.Sh) : Slot := ⟨[8], 0, some 0, false, none, sh⟩
theorem frameP (P : Cell.Par) (reg root : Dg) (sh : Prog.Sh) : ∃ y f, FrameOk P rowP y f ∧ f.reg = reg ∧ f.root = root ∧ f.out = root ∧
    ChildOk P (slotP sh) reg 22 ⟨8, 0, root, ⟨y 1, y 2, y 3, y 4⟩, [1], []⟩ := by
  generalize e : St P 8 0 reg root [] = s
  let l : List K := [0, 1] ++ reg.l ++ [0]
  exact ⟨([1, s.a, s.b, s.c, s.d, 8, 0, 0].getD · 0), ⟨reg, root, root, Z, Z, 0, fun _ => ⟨0, 0, Z, Z, [], []⟩, [], fun i => kT (l.getD i 0)⟩,
    ⟨⟨e.symm, rfl, rfl, rfl⟩, fun _ _ => ⟨Nat.le_refl 0, Nat.le_refl 0⟩, nofun, .inl rfl, fun _ => rfl, fun _ _ => rfl, trivial⟩, rfl, rfl, rfl,
    ⟨0, Nat.one_pos, rfl, rfl⟩, (by decide : 0 < 22), rfl, e.symm⟩
open Chain in
theorem value_instance (reg : Dg) (sh : Prog.Sh) : let E := real Chain.C Chain.E.Vf
    ∀ u ∈ [(d0 tx, w0), (d1, w1)], ∃ y f, FrameOk Chain.C rowP y f ∧ PRel E u.1 u.2 ∧ PMore u.1 u.2 ∧ f.out = SealedCell.ev E u.1.Q ∧ f.root = f.out ∧ f.reg = reg ∧
      ChildOk Chain.C (slotP sh) reg 22 ⟨8, 0, f.root, ⟨y 1, y 2, y 3, y 4⟩, [1], []⟩ := by
  intro E u m
  obtain ⟨y, f, a, r, b, c, d⟩ := frameP Chain.C reg (SealedCell.ev E u.1.Q) sh
  have p : PRel E (d0 tx) w0 ∧ PRel E d1 w1 := by have := p0; rwa [E_real.1] at this
  refine ⟨y, f, a, ?_, ?_, c, b.trans c.symm, r, b ▸ d⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl
  exacts [p.1, p.2, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩]
end SealedCell.Check
#print axioms SealedCell.Check.value_instance
