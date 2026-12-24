import TowerBytes.NoIdleLeafRows
import TowerProofs.PlaceWords
/-! The test okW = okY, the places lose nothing, one form, no extra row in the leaves' programs. -/
namespace TowerProofs.ByteImages.FTwoLanes.Im
open SliceQuantum
variable (I : Im)
def plcB : Bool := let U := I.K.P; let z := I.z.get; let n := z.1.size; let nh := r32 (sec I.m 4) 4; let a := U.plcAd n; let f := z.1.zipIdx.foldr (fun x f => x.1.elim f (f.setIfInBounds · x.2)) (Array.replicate z.2.2 0)
  U.plc (z.1.getD · none) (z.2.1.getD · 0) n z.2.2 (fun i => i / 25 < U.ncall ∨ i % 25 < 24 ∧ 12 * (i / 25 - U.ncall) + i % 25 / 2 < nh) (f.getD · 0) (a.getD · default)
/-- the ranges that hdSeal leaves open; the pads suffice (guard) -/
def form : Bool := let k := I.v; (k.LC = ReferenceVerifier.lg (max 4 ((k.P.ncall + 63) / 64)) ∧ k.NRB = ReferenceVerifier.lg (k.P.az.length + k.P.fx.length) ∧ 4 ≤ hw I.m 50 ∧ 4 ≤ hw I.m 114) && (List.range I.nf).all fun i => let s := I.vX i
  (I.su i 19 = 15 ∧ 2 ≤ s.NU ∧ s.NU ≤ 512 ∧ s.k.f.mf ≤ 960 ∧ 16 + 2 * (k.LC + s.PB + 12) + 24 * (2 * (s.LN + k.LC) + 33) + ((List.range k.DM).map fun l => 2 * (s.LN + ReferenceVerifier.lg ((k.cov (l + 1) 1).size + 1)) + 1).sum ≤ 2048) &&
  s.k.f.lv.all fun x => x.t ≤ 250 ∧ x.nco * 2 ^ x.lk ≤ 2 ^ 30
variable {τ ρ : Type} (f : ℕ → AdF) (c : Crt) (aL : ℕ → AdL τ ρ)
def noIdleRow : Bool := let t := I.tX f; tasks ([0, 1].flatMap fun j => [fun _ => (t.lf j).idleA (aL j) = some 0, fun _ => (t.lf j).tags && ((t.lf j).idleB (aL j)).any (·.isEmpty)])
def okW (pin : Rows.D) : Bool := (I.plcB && I.okY f c aL pin) && (I.form && I.noIdleRow f aL)
variable {I f c aL} in
theorem okW_Y {pin} (o : I.okW f c aL pin = true) : I.plcB ∧ I.okY f c aL pin := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1
end TowerProofs.ByteImages.FTwoLanes.Im
