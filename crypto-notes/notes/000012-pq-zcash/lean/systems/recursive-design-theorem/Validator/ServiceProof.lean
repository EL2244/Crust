import Validator.InnerShared
import ServiceChild.LowerStep
import ServiceChild.CompiledPolyTest
/-! The service proof: text, levels, rows and lanes. -/
namespace ReadStatement.ServiceProof
open ReadStatement.InnerProofs CompiledCircuits CompiledCircuits.ServiceTables LedgerRules.ChainCircuits.ChildRows List
variable (pk : LedgerRules.ChainCircuits.W4)
/-- columns of the coins by level, and of the last message -/
def cc (r : List ServiceOpening.Ro) : List Nat := r.flatMap fun x => range' (256 * x.2.b + 180) 3
def rc (C : List (List Nat)) : List Nat → List ServiceOpening.Ro → List (List Nat) × List Nat
  | f :: h, _ :: _ :: r => rc (C ++ [cc (r.take f)]) h (r.drop f)
  | _, r => (C, (r.map (·.1)).headD [])
/-- steps that close a tree, with the number of steps that hold its tops -/
def cl : List (Nat × Nat) := [(31, 37), (44, 563), (34, 602)]
def rb : List IndexedVerifierText.Sp → List Nat → List (List Nat) | [], _ => [] | s :: l, H => IndexedVerifierText.nr s H ++ rb l (s.b :: H)
def sh (l : Nat) := [TowerProofs.AgreeCount.u0, TowerProofs.AgreeCount.u1, TowerProofs.AgreeCount.s2].getD l TowerProofs.AgreeCount.u0
def tx : Tx := let S := SP pk; let t := text S; let y := IndexedVerifierText.walk t t.sp [] []; let r := ServiceTables.rounds t.sp []; let c := rc [cc (sl (r.drop 345) 1 7)] [4, 4] ((r.drop 345).drop 8)
  ⟨okS t && ServiceOpening.okH (chid pk) t && ServicePolyTest.omOk S && y.2.2 && (rb t.sp [] = cl.map (fun c => (range c.1).map fun i => (t.sp.map (·.b)).getD (c.2 + 1 - c.1 + i) 0) ∧ c.1.map length = [21, 12, 12] ∧ 3 * (sh 2).k ≤ c.2.length ∧ ∀ c ∈ cl, c.2 + 1 < t.sp.length),
    192, y.1, y.2.1, tup ((zs S (inOf S r)).flatMap SignatureRow.F.l), cl.map fun x => (t.sp.map (·.b)).getD x.2 0, c.1.flatten ++ c.2⟩
def t0 : IndexedVerifierText.Text := let S := pinned []; ⟨[], [], fun l => (S.w l - 5) / 8, S.w, (S.lv[·]!.2.2.1), 0, 0, 0, 0, 0, []⟩
def lv (μ l : Nat) : InnerProofs.Lv := let s := sh l; let p := IndexedVerifierText.rpM 6 (.ofNat 64 μ) s; let c := cl.getD l (0, 0)
  ⟨s.m, s.k, if l = 0 then 64 else 3 * s.nr, s.t * 2 ^ s.d, s.a, c.1, fun i => IndexedVerifierText.tg 1 0 0 (c.2 + 1 - c.1 + i), fun q => (IndexedVerifierText.hf t0).top l (p q), fun q => (IndexedVerifierText.hf t0).rt l (p q), IndexedVerifierText.sl t0⟩
def T : (Nat → U) → Nat → Nat → U := (lv 0 0).T (kap 10 2)
def tab (x : Nat → U) : Tab := ⟨2 ^ 12, T fun i => x (3 * i + 1), fun i => x (3 * (43 + i)), pk, fun _ => .z⟩
def vals (T : Nat → U) : Array U := nodes.foldl (fun a e => a.push (LedgerRules.ChainCircuits.ByteBridge.ror (a.getD e.2.1 0 ^^^ a.getD e.2.2.1 0).toUInt32 (.ofNat e.2.2.2)).toUInt64) (#[0] ++ (Array.range 480).map (half T · |>.toUInt64))
def eqn (i p : Nat) (x : Nat → U) : U := let L := tab pk x; let l := p / 64; let q := p / 8 % 8; let k := p % 8
  msk (L.sum i (pl 0 l q 0)) &&& (L.sum i (pl 1 l q k) ^^^ if q ≤ 4 ∧ k < 4 then x (3 * (4 * (16 * i + l) + k) + 2) else 0) ^^^ L.sum i (pl 2 l q k)
def add (i : Nat) (e : Nat × Nat × Nat) (x : Nat → U) : U := let v := vals ((tab pk x).T i); let s := v.getD e.1 0; let p := v.getD e.2.1 0; let q := v.getD e.2.2 0
  ((s ^^^ q) <<< 1 &&& (s ^^^ p) <<< 1 ^^^ (s ^^^ p ^^^ q ^^^ (s ^^^ p ^^^ q) <<< 1)).toUInt32.toUInt64
def bor (i p : Nat) (x : Nat → U) : U := let T := (tab pk x).T i; let s := p / 4; let h := p % 4; let D := T (408 + 4 * s + h); let y := T (240 + 8 * s + h)
  let c := D <<< 1 ^^^ (if h = 0 then 0 else T (407 + 4 * s + h)) >>> 63; (T (244 - 4 * s + h) ^^^ c) &&& (y ^^^ c) ^^^ (y ^^^ D)
/-- the relation; then that the eight words X (11 + 6 j) are bits; then the eqn, add and bor rows for each i < 2^12 -/
def rows : List ((Nat → U) → U) := (fun x => let L := tab pk x; L.stSum L.R ^^^ (range 8).foldr (fun j s => msk (L.X (11 + 6 * j)) &&& eb j ^^^ s) 0) ::
  (range 8).map (fun j x => (tab pk x).X (11 + 6 * j) >>> 1) ++ (range (2 ^ 12)).flatMap fun i => (range 1024).map (eqn pk i) ++ adds.map (add pk i) ++ (range 8).map (bor pk i)
/-- the calls that the ledger's proof lists for a row: leaf, nodes, link -/
def ex (T : Nat → U) (l j : Nat) : U := if j = 20 then (if l = 0 then LedgerRules.ChainCircuits.posL else if l < 15 then LedgerRules.ChainCircuits.posN else T 270 &&& 0xffffffffffffff ^^^ 0xac00000000000000) else if j < 4 then (if l < 15 then lim pk j else T (256 + j)) else T (16 * min l 14 + (j - 4))
def lanes : List (Fin 21 → (Nat → U) → U) := (range (16 * 2 ^ 12)).map (fun p (j : Fin 21) v => (inSrc (p % 16) j).elim 0 (T v (p / 16))) ++ (range (16 * 2 ^ 12)).map fun p (j : Fin 21) v => ex pk (T v (p / 16)) (p % 16) j
end ReadStatement.ServiceProof
