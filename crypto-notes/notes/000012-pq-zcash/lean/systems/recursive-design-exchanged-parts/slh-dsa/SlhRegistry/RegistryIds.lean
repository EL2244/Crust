import RecursiveNode.KeyedTies
import RecursiveNode.WideJoined
import RecursiveNode.RowFrames
import RecursiveNode.PayStep
import LedgerRules.SpanBackEndIds
import LedgerRules.SpanWideChildRows
import LedgerRules.SpanWideVerifier
import LedgerRules.ConfigEventAll
/-! The SLH-DSA registry: ids and their children are fixed here, numbers come from Shp; what it means that an assignment meets the rows of an id. -/
namespace CompiledCircuits.SlhRegistry
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.BackendDecider CompiledCircuits.FrameRows CompiledCircuits.MaskedVerifierText List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- pay mg mv seal null sgx rl hs up val hv bd sl fw wr wc dn imp, in the order of the key; sl is the signature leaf, fw forwards its root. Ids 12 to 15 hold the circuits of a registry's own signer (here 13, 14; signer rows 12; authorization debts all four); the rest are shared. Wide merging sets the fifth id bit (16 to 19); the seal, which is no child, has id 2 ^ (ip + 1) + 1, above the ip = 5 id bits. -/
def ids : List ℕ := [5, 6, 7, 65, 8, 9, 11, 1, 2, 10, 3, 4, 14, 13, 16, 17, 18, 19]
def wide (i : ℕ) : Bool := 16 ≤ i ∧ i ≤ 18
/-- the numbers: shape strings, blocks under the commitment, ranks; header words of caches, pool and fw; block and id bits of caches and pool; sizes of mv (less 1), rl, hs, hv, bd, wr, wc and wc's slots -/
class Shp where
  shape : ℕ → Array ℕ
  (cap rk : ℕ → ℕ)
  (hc hp hw nc ic np ip mw one lh lv lb kw kc sn sd : ℕ)
  ok : (16 < hc ∧ 16 < hp) ∧ cap 1 = cap 5 ∧ lb < 2 ^ 20 ∧ (kw ≤ 98 ∧ kc ≤ 98) ∧ 0 < kc ∧ 0 < sn ∧ (1023 < cap 14 ∧ cap 14 ≤ 16384) ∧ 16 < hw
export Shp (shape cap rk)
instance shpSlh : Shp where
  shape i := if i = 65 then #[11, 52, 1, 2, 0, 1, 3 * 2 ^ 32 + 496, 2, 6, 14, 36, 21, 4, 14, 14, 20, 113, 895, 4]
    else if i = 18 then #[14, 106, 1, 2, 0, 1, 4 * 2 ^ 32 + 640, 2, 7, 12, 63, 17, 5, 11, 21, 16, 99, 935, 5]
    else if wide i then #[17, 106, 1, 2, 0, 1, 2 * 2 ^ 32 + 960, 3, 7, 11, 237, 16, 4, 10, 91, 14, 4, 9, 32, 14, 98, 1252, 5]
    else if i = 13 then #[12, 52, 1, 2, 0, 1, 6 * 2 ^ 32 + 400, 2, 6, 13, 46, 20, 5, 13, 15, 19, 88, 664, 4]
    else if i = 14 then #[14, 52, 1, 2, 0, 1, 5 * 2 ^ 32 + 1792, 2, 6, 12, 87, 18, 5, 12, 22, 19, 250, 2562, 5] else #[12, 52, 1, 3, 8, 1, 1 * 2 ^ 32 + 496, 2, 6, 13, 48, 21, 5, 13, 16, 16, 102, 862, 4]
  cap i := if i = 65 then 1984 else if i = 18 then 10240 else if wide i then 122880 else if i = 13 then 3200 else if i = 14 then 14336 else 3904
  rk i := if i = 65 then 3 else if i = 5 ∨ i = 10 then 1 else if i < 5 ∨ i = 8 ∨ i = 9 ∨ i = 13 ∨ i = 14 then 0 else 2
  hc := 139; hp := 178; hw := 160; nc := 12; ic := 3; np := 17; ip := 5; mw := 895; one := 16; lh := 65; lv := 98; lb := 116; kw := 64; kc := 8; sn := 128; sd := 17
  ok := by decide
variable [S : Shp]
def kids : ℕ → List (List ℕ)
  | 2 => [[1, 2, 3, 4], [1, 2, 3, 4]] | 4 | 10 => [[1, 2, 3, 4]] | 6 => replicate 2 [5, 6, 7, 11, 10, 19, 8, 9] | 7 => [[5, 6, 7, 11, 10, 19]] | 8 => [[13], [13]] | 9 => [[8, 9], [13]] | 11 => [[5, 6, 7, 11, 10, 19, 8, 9], [13]]
  | 13 => [[14]] | 16 => replicate S.kw [5, 6, 7, 11, 10, 19] | 17 => replicate S.kc [16, 17] | 18 => [[16, 17]] | 19 => [[18]] | 65 => [[11, 7]] | _ => []
/-- header words: own, children's -/
def hn (i : ℕ) : ℕ := if i < 5 then S.hc else if i = 14 then 10 else if i = 13 then S.hw else S.hp
def kn (i : ℕ) : List ℕ := (kids i).map fun l => hn (l.headD 0)
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray)
def sp (i : ℕ) : LedgerRules.BackendDecider.Sp := ⟨i, rk i, rk i, (kids i).length, if i < 5 then S.ic else if i = 14 then 0 else if i = 13 then 4 else S.ip, shape i, b i⟩
def fr (i : ℕ) : FrameRows.Cfg := ⟨hn i, (kids i).map (·.map (.ofNat 64)), i ≠ 65 ∧ i ≠ 13 ∧ !wide i, i = 65 ∨ i = 10, .ofNat 64 i, .ofNat 64 (rk i), .ofNat 64 (rk i), kA, kT, trap c.nt c.chid 0, trap c.nt c.chid 4⟩
def nd (i : ℕ) : WideChildrenModel.Nd := if i < 5 then ⟨kids i, S.nc, S.ic, S.nc, S.ic, true⟩ else if i = 10 then ⟨kids i, S.np, S.ip, S.nc, S.ic, true⟩ else ⟨kids i, S.np, S.ip, S.np, S.ip, i < 16 ∨ i = 19⟩
abbrev Ad := Prog × Lay
def pc (p : Ad) : List ℕ := p.1.port.map (·.2)
variable (f : ℕ → Ad) (xb : ℕ → ℕ → Bool)
/-- f = the frames' advice. val's child is a cache, not a stamp: pub is given as a parameter -/
def ob (pub : Bool) (x : ℕ × Asg) : Ob := (⟨b x.1, cap x.1, fr c x.1, (f x.1).1, (f x.1).2, fun _ => [], pub⟩, x.2)
/-- blocks are true calls and the file's rows hold; a wide file is read as a narrow one (WideChildrenModel.ren; xb = its blocks with a second output half) -/
def Rows (i : ℕ) (w : Asg) : Prop := w 168 = 1#64 ∧ (∀ j < cap i, Leaf.BK Leaf.RealLg (RowChecker.blk w j)) ∧ if wide i then ∀ r ∈ tableC (b i), (WideChildrenModel.ren (xb i) r).Holds w else (glueC (b i)).Sat w
/-- the hand-off: G holds the true calls of w on the child's slice -/
def Logs (G : Lg) (w : Asg) : Prop := ∀ j < cap 5, Leaf.Gate Leaf.RealLg (RowChecker.blk w j) → Leaf.Gate (Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk w j)
/-- advice of a file with the history child (pay, hs) -/
structure AdQ where
  (p gh he : Ad)
  hm : HiddenVerifierText.Map
def okQ (R : Rel Ck) (y : ByteArray) (j : ℕ) (a : AdQ) : Bool := c.checkQ R y (cap 5) j a.p.1 a.p.2 a.gh a.hm a.he
/-- the child's rows, from the decoded table T -/
def rowsT (a : AdQ) (T : ℕ → ℕ → UInt64) (w : Asg) := (c.tab QuadByteHash.p12 (fun i => CompiledCircuits.ev w (a.gh.2.var i)) T).rows
variable {c b f xb}
theorem Rows.sat {i w p} (h : Rows b xb i w) (n : wide i = false) : (ob c b f p (i, w)).Sat Leaf.RealLg := ⟨h.1, h.2.1, (if_neg (by simp [n])).mp h.2.2⟩
attribute [local irreducible] Cfg.checkQ Cfg.DecK glueC in
/-- one decoder for all assignments of a file -/
theorem tabQ (n : c.ts = 1) {R j a i G} (hN : R.Natural) (k : okQ c R (b i) j a = true) (d : Cfg.AllK c.chid G) (e : cap i = cap 5 ∧ wide i = false) : ∃ tb : Asg → ℕ → ℕ → UInt64, ∀ w, Rows b xb i w → Logs G w → let o := (c.instQ n c.chid QuadByteHash.p12).o
    c.DecK G (w ∘ a.hm.c) (tb w) ∧ c.cut.inn o (R.port (val o) (wit a.p.2 decW w)) (rowsT c a (tb w) w) := by
  choose! tb t using fun w (r : Rows b xb i w ∧ Logs G w) => Cfg.q_know n hN k d w r.1.1 (fun j l => ⟨r.2 j l (r.1.2.1 j (e.1 ▸ l)).1, (r.1.2.1 j (e.1 ▸ l)).2⟩) (by simpa [e.2] using r.1.2.2)
  exact ⟨tb, fun w r g => ⟨(t w ⟨r, g⟩).1, (t w ⟨r, g⟩).2.2⟩⟩
end CompiledCircuits.SlhRegistry
