import UnpinnedLevels.UnpinnedShapeNumbers
import Region.MatrixDefs
/-! A plain narrow shape with a region: list levels l0, ls, seeded last level and region words in s. Definitions; the named table is Shw.Tb. -/
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds TowerField TowerProofs.Rows
def Shp.rg (s : Shp) : Bool := !s.lv.isEmpty && s.rx.size ≠ 0
/-- public words, bit rows of the blocks off the region, glue; the region's relation -/
def RowsR (s : Shp) (kl : ℕ → ℕ → List ℕ) (G : ℕ → ℕ → Lc) (x : List K) (v : ℕ → K) : Prop := RowsW s (fun _ _ => []) G x v ∧
  (∀ j < 2 ^ s.nb, ¬ (RegionReader.b0 s.rx ≤ j % 2 ^ RegionReader.s s.rx ∧ j % 2 ^ RegionReader.s s.rx < RegionReader.b1 s.rx) → ∀ r < 16384, (Bits.ev (RowChecker.blk v j) (kl 0 r) && Bits.ev (RowChecker.blk v j) (kl 1 r)) = Bits.ev (RowChecker.blk v j) (kl 2 r)) ∧ ∀ k < 2 ^ (s.nb - RegionReader.s s.rx), RegionReader.Holds s.rx fun y => v (y + 2 ^ (8 + RegionReader.s s.rx) * k)
def RowsX (s : Shp) := if s.rg then RowsR s else RowsW s
theorem RowsX.glue {s kl G x v} (r : RowsX s kl G x v) : RowsW s (fun _ _ => []) G x v := by unfold RowsX at r; split at r; exacts [r.1, ⟨r.1, fun _ _ _ _ => rfl, r.2.2⟩]
theorem RowsX.blk {s kl G x v j} (r : RowsX s kl G x v) (l : j + s.zb < 2 ^ s.nb) (o : s.rg → ¬ (RegionReader.b0 s.rx ≤ j % 2 ^ RegionReader.s s.rx ∧ j % 2 ^ RegionReader.s s.rx < RegionReader.b1 s.rx)) : ∀ r < 16384, (Bits.ev (RowChecker.blk v j) (kl 0 r) && Bits.ev (RowChecker.blk v j) (kl 1 r)) = Bits.ev (RowChecker.blk v j) (kl 2 r) := by
  unfold RowsX at r; split at r; exacts [r.2.1 j (by omega) (o ‹_›), r.2.1 j l]
theorem RowsX.no {s : Shp} (h : ¬ s.rg = true) : RowsX s = RowsW s := if_neg h
namespace Shw
variable (w : Shw) (kl : ℕ → ℕ → List ℕ) (G : List K → ℕ → ℕ → Lc)
/-- the opening's certificate is that of a wide shape -/
def okR : Prop := let s := w.s; let d := s.rx; ({ w with s := { s with nb := 11 }, l0 := { w.l0 with R := 19 - w.l0.m } } : Shw).ok ∧ (w.l0.R = 6 ∧ s.k0 = 6 ∧ w.l0.m = 2 + s.nb ∧ 9 ≤ s.nb ∧ s.nb ≤ 17 ∧ s.ns = 0) ∧
  RegionReader.wf d = true ∧ RegionReader.s d ≤ s.nb ∧ RegionReader.s d + 5 = s.nb ∧ 0 < RegionReader.b0 d ∧ RegionReader.b1 d < 2 ^ RegionReader.s d
@[reducible] noncomputable def fx (x : List K) : Fx FF HiddenFolds.Cl := RegionReader.fx w.s.rx (w.N kl G x)
/-- THE VERIFIER, with true claims -/
noncomputable def VR : IOP (List K) HiddenFolds.Cl (List K) Ov := (w.s.pn.VWK (w.ls.map (·.lw dE)) (w.l0.lw w.d0) fun x => (w.fx kl G x).frontR dE fun j => ek (x.getD j 0)).bind
  fun k => .ret ((k.1, []), k.2.1, fun j => k.2.2.1 (.ofNat _ j), k.2.2.2)
/-- segments and trees -/
def shR (dm : ℕ) : Tag.Sh := let n := w.s.nb; let r := fun a (b : ℕ) => List.replicate a (b, false)
  { w.sh dm with sg := [(8, false), (4, true)] ++ r 1 189 ++ r (n + 8) 6 ++ r 1 18 ++ r n 6 ++ (w.sh dm).sg.drop (2 * n + 14) }
variable {w} (h : w.okR)
include h
theorem chain_nb {s : Shp} : ∀ l n a, chain { s with nb := 11 } l { n with R := a } → chain s l n
  | [], _, _, c => c
  | m :: l, _, _, c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, chain_nb l m m.R c.2.2.2.2⟩
theorem okR.chain : chain w.s w.ls w.l0 := chain_nb h _ _ _ h.1.2.1
theorem okR.zk : w.s.zk = false := h.1.2.2.2.1.1
theorem okR.pn [Fintype HiddenFolds.Cl] : w.s.pn.OK (1 / 2 ^ 132) := (pn_ok h.1 :)
theorem okR.one {U o v v'} (a : w.Tb U o v) (b : w.Tb U o v') : v = v' := by
  classical obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases Pn.DecW.one h.pn (ch _ _ w.d0 h.chain) a b; exact funext fun i => ek_inj ((p i).symm.trans (q i))
end Shw
end RecursiveVerifier
