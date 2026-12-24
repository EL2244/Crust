import PrunedLedger.SupplyLists
import Ledger.KernelNonVacuity
/-! Two rows with C = 2 and C = 3, a mint, cells at two anchors; and the attack without ℓ ≤ h -/
namespace PrunedLedger.M.ToyAnchors
open PrunedLedger.ToySizeRuns
set_option maxRecDepth 100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 400000
def r0 : Row := ⟨0, 1, 2, 5, 6, 4, .Q, 1, 1, []⟩
def r1 : Row := ⟨3, 2, 3, 6, 7, 4, .Sp, 1, 2, []⟩
def T : Table := ⟨P, 1, [r0, r1]⟩
theorem T_ok : T.Ok := ⟨rfl, ⟨r0, .head _, rfl⟩, by decide, by
  simp only [T, List.forall_mem_cons]; exact ⟨by constructor <;> decide, by constructor <;> decide, nofun⟩⟩
instance (H Y) : Decidable (Mint H Y) := decidable_of_iff (Y.eff.id ≠ 0 ∧ Y = mint H Y.last.κs Y.eff.id Y.last.w)
  ⟨fun h => ⟨_, _, h⟩, fun ⟨κ, v, a, e⟩ => ⟨a, by generalize Y.eff.id = i at e; subst e; rfl⟩⟩
instance (T H P c h Y) : Decidable (Cells T H P c h Y) := by unfold Cells; infer_instance
instance (T H c) : Decidable (Wd T H c) := by unfold Wd; infer_instance
def note (id v : Nat) : Note Nat := ⟨addr A 0, v, H .mint [id], 40 + id⟩
def mt (id v : Nat) : WForm := mint H ((note id v).tri H).κ id v
def pf (r : Row) (q : Req Nat) (z : Nat) (ch : WChain) (ℓ : Nat) : WForm :=
  pform (T.par r) H S A (sigKey H 1001) q z [9] ch.pub ℓ 1
def q0 : Req Nat := ⟨[(0, note 7 30)], [(addr B 0, 20), (addr B 1, 5)], addr A 1, 5, 2, 0, 0, [1, 2], 9, []⟩
def q1 : Req Nat := ⟨[(0, note 8 9)], [(addr B 0, 1), (addr B 1, 2), (addr B 2, 3)], addr A 1, 3, 2, 0, 0, [2], 9, []⟩
def c0 : WChain := [[mt 7 30, mt 8 9]]
def c1 : WChain := c0 ++ [[pf r0 q0 1 c0 1], [], [], []]
/-- cell 0 at an_4, cell 1 at an_5 -/
def Y1 : WForm := { pf r1 q1 2 c1 5 with vw := [(pf r1 q1 2 c1 4).v 0, (pf r1 q1 2 c1 5).v 1] }
def c2 : WChain := c1 ++ [[Y1]]
theorem good : Wd T H c2 ∧ pool c2.pub = 37 ∧ ¬ Wd T H (c1 ++ [[pf r0 q1 2 c1 5]]) ∧
    ¬ Wd T H (c0 ++ [[], [], [pf r1 q0 1 c0 1]]) ∧ ¬ Wd T H (c2 ++ [[pf r1 q1 3 c2 6]]) := by decide +kernel
theorem clean : Clean H (calls T H c2) := clean_of (by decide +kernel)
/-- Wd with anchors at any height -/
abbrev Loose (ch : WChain) : Prop := N4 T.P ch.pub ∧ N6 ch.pub ∧
  ∀ x ∈ forms ch, Mint H x.2 ∨ Pub T x.1 x.2.toForm ∧ Cells T H (T.at x.1) ch.pub ch.length x.2
def d0 : WChain := [[pf r0 { q1 with ext := [1] } 5 [[], [], [], []] 4], [], [mt 8 9], []]
def d1 : WChain := [[pf r0 { q1 with ext := [1] } 5 d0 4], [], [mt 8 9], [], [pf r1 q1 6 d0 4]]
theorem bad : Loose d1 ∧ ¬ (spent d1).Nodup ∧ ¬ Wd T H d1 := by decide +kernel
theorem bad_clean : Clean H (calls T H d1) := clean_of (by decide +kernel)
end PrunedLedger.M.ToyAnchors
