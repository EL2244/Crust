import CellSpec.StandardModeGadgets
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell
open TowerField RowChecker Leaf
def Stmt.v (x : Stmt Kv) (w : Wv) : Stmt K := ⟨x.kind.e w, x.i.e w, x.m.e w, x.h.e w, x.phi.e w, x.pub.e w, x.root.e w, x.sh.e w, x.nf0.e w, x.nf1.e w, x.cm0.e w, x.cm1.e w, x.lkIn.e w, x.lkOut.e w, x.s0.e w, x.s1.e w⟩
def scW (a b : K) : Scope := ⟨a.toNat % 2 ^ 12, a.toNat / 2 ^ 12 % 2 ^ 12, a.toNat / 2 ^ 24, b.toNat⟩
theorem scW_l (a b : K) : (scW a b).l = [a, b] := by
  simp only [scW, Scope.l]; rw [← n64_of a _ (by omega), ← n64_of b _ rfl]
variable [X : Ctx] (P : Par)
structure CS where
  (u c0 c1 need last : Kv)
  pol : D Kv
  opn : Bit
def CS.s (c : CS) (w : Wv) : State := ⟨nn c.u w, c.opn.b w, scW (c.c0.e w) (c.c1.e w), c.pol.e w, nn c.need w / 2 ^ 8, nn c.last w / 2 ^ 16⟩
def CS.Inv (c : CS) (w : Wv) : Prop := nn c.u w < 2 ^ 63 ∧ nn c.need w % 2 ^ 8 = 0 ∧ nn c.need w < 2 ^ 16 ∧ nn c.last w % 2 ^ 16 = 0 ∧ nn c.last w < 2 ^ 24
structure SO where
  (t val v' : Kv)
  (pa kr : D Kv)
  A : Wv → Act
end Cell
