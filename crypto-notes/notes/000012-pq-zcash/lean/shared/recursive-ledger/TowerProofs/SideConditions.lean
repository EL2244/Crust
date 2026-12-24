import TowerProofs.LaneVerifierSpec
/-! The decidable side conditions on a format and its lane program. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ReferenceVerifier
open Rows
def ctOf (P : SlotProgramsModel.Prog) (i : Nat) : Nat := ((P.ct.getD (i / 8) ⟨0, 0, 0, 0⟩).l.getD (i / 2 % 4) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32
def upP (P : SlotProgramsModel.Prog) (s : Nat) : Nat := if s = 0 then P.ns else P.cls.getD (s - 1) 0
/-- the format of alternative j -/
def Fmt.pick (f : Fmt) (j : Nat) : Fmt := { f with tab := (f.al.getD j default).1, clm := f.clm.zipIdx.map fun x => ((f.al.getD j default).2.getD x.2 0, x.1.2), al := [] }
variable (f : Fmt) (P : SlotProgramsModel.Prog)
def FacOK (j : Nat) : Option (Option (List Nat)) → Option Nat → Prop
  | some none, none => True
  | some (some l), some m => let x := f.fac.getD m (0, 0, 0); m < f.fac.length ∧ x.1 = j ∧ l = List.range' x.2.1 x.2.2 ∧ ∀ y < 2 ^ lg x.2.2, x.2.2 ≤ y → P.form.getD (P.sx.getD (x.2.1 + y) 0) [] = []
  | _, _ => False
instance : Decidable (FacOK f P j a b) := by unfold FacOK; split <;> infer_instance
abbrev RunOK : Prop := ∀ q ∈ (8, f.voff, f.clm.length) :: f.fac, lg q.2.2 ≤ f.sp ∧ q.2.1 % 2 ^ lg q.2.2 = 0 ∧ q.2.1 + 2 ^ lg q.2.2 ≤ 2 ^ f.sp
abbrev PubOK (t : Nat × Nat × Q) : Prop := t.1 / 4096 = (f.nu - 1) * 512 ∧ t.1 % 4096 < 2100 ∧ ∀ i < 128, (P.view.getD t.2.1 #[]).getD i 0 = Q.of (2 ^ i)
abbrev ClsOK : Prop := P.ns ≤ 2 ^ f.sp ∧ P.cls.getD 12 0 = 0 ∧ ∀ s < 13, P.cls.getD s 0 ≤ upP P s ∧ P.cls.getD s 0 % 2 ^ s = 0 ∧ upP P s % 2 ^ s = 0
abbrev ClmOK : Prop := ∀ i < f.clm.length, (P.clm.getD i default).1 = (f.clm.getD i default).1 ∧ (P.clm.getD i default).2.1 = f.voff + i ∧ ∀ j < 8, FacOK f P j (P.clm.getD i default).2.2[j]? ((f.clm.getD i default).2.getD j none)
def sides : List Bool := [
  decide (f.neu = f.C ∧ f.al = [] ∧ f.pns = P.ns ∧ P.inb = 9), decide (12 ≤ f.sp ∧ 0 < f.nu ∧ f.gg + 1 ≤ f.LN ∧ 4 * f.C + f.H ≤ f.nU ∧ 1 + f.nm + f.np ≤ 2048),
  decide (P.form.getD 0 [] = [] ∧ ∀ s ∈ [P.sa, P.sb, P.sc, P.sx], s.size ≤ P.ns), decide (∀ q ∈ f.clm, q.1 < 48 ∧ [0, 2, 5, 1, 3, 4, 6, 7].filterMap (q.2.getD · none) ≠ []),
  decide (∀ q ∈ f.fac, q.1 < 8 ∧ lg q.2.2 ≤ f.gb q.1), decide (RunOK f),
  decide (2 * f.C + f.H ≤ 2 * (f.nu - 1) ∧ 4 ≤ f.NE ∧ f.C * 2 ^ f.gg ≤ 2 ^ f.NE ∧ P.ct.size ≤ 128 * f.C),
  P.form.all fun l => l.all fun t => if t.1 % 4096 < 20 then t.1 / 4096 / 512 < f.C else if t.1 % 4096 < 52 then t.1 / 4096 / 512 < f.nu - 1 else
    PubOK f P t,
  decide (ClsOK f P),
  decide (ClmOK f P),
  decide (f.X ≤ 12 ∧ lg f.clm.length + f.gg ≤ 16 ∧ f.sp + f.gg ≤ 30 ∧ f.NE ≤ 114 ∧ lg f.neu + f.gg ≤ f.NE ∧ (f.pl → lg f.neu + f.gg ≤ 10) ∧ 0 < f.C ∧ f.nm ≤ f.ns ∧ P.clm.length = f.clm.length),
  decide ((f.clm.map (·.2)).eraseDups.Nodup), decide (lg (f.fac.length + 1) ≤ 8)]
end TowerProofs.ReferenceVerifier
