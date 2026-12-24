import TowerProofs.NlTreeStructure
/-! NL: the terms of the NL verifier by name, and the statements on the two data-driven parts (HD: the layer DAG, HG: the glue rows). -/
open Finset
namespace TowerProofs.ReferenceVerifier
open CellTableRel
namespace NL
variable (s : NL)
def pull (l : ℕ) (w : Array Tm) (hi : LV) (lo : List LV) : Array Tm :=
  let pr := (lo.take 4).toArray.map fun z => (tn hi z).toArray; let nd := s.nd l; let w0 : Array LV := Array.replicate 4096 [] ++ (w.extract 4096 10496).map ([·]) ++ nd.map fun _ => []
  let w := (R 5).foldl (fun w k => (R 4096).foldl (fun w p => if 0 < s.dg l k p ∧ (k ≠ 3 ∨ l = 0) then w.modify (s.dg l k p - 1) ((pr.getD (if k < 4 then k else 2) #[]).getD p 0 :: ·) else w) w) w0
  let w := (R nd.size).foldr (fun i w => let z := sm (w.getD (10496 + i) []); (nd.getD i []).foldl (fun w c => if 0 < c then w.modify (c - 1) (z :: ·) else w) w) w
  (w.extract 0 10496).map sm
def uLow (l : ℕ) (w : Array Tm) (hi : LV) (lo : List LV) (hp lp : LV) : Tm :=
  let ky := (R 62).map fun h => let m := fun l k z => (R 64).filter fun i => z < s.dg l k (64 * h + i); if m l 5 1 ≠ [] then (4, m l 5 1) else (3, m (l + 1) 3 0)
  sm ((R 56).map fun h => ipk lp (w.extract (64 * h) (64 * h + 64)).toList * g hp h) +
      sm ((ky.eraseDups.filter (·.2 ≠ [])).map fun k => sm (k.2.map fun i => g (lo.getD k.1 []) i * g lp i) * sm (ky.zipIdx.filterMap fun (z, h) => if z = k then some (g hi h * g hp h) else none))
def uTop (c hp lp : LV) : Tm := let kap := bt ((R 6).map fun i => [1, g c (s.NI + i)]) 0 6
  ipk (kap.take 62) hp * sm (lp.zipIdx.map fun (y, i) => .sc (Q.of (2 ^ i)) y) + ipk ((R 16).map fun j => sm (if j < 4 then sl lp (8 * j) 8 else [g lp (28 + j)])) kap * (g hp 62 * g c (s.NI + 6))
/-- the rows by kind, slot and instance; block b has columns 256 (pm b) + 122 + word -/
def G (pm : ℕ → ℕ) (k sl I : ℕ) : TowerField.Lc := s.rows.flatMap fun q => if q.kind = k ∧ q.slot = sl ∧ (if q.rep then I / 2 ^ s.kb = q.I / 2 ^ s.kb else I = q.I) then
  q.e.map fun x => (256 * pm (if x.2.2.1 = 1 then x.1 / 2 ^ s.kb * 2 ^ s.kb + I % 2 ^ s.kb else x.1) + 122 + x.2.1, ⟨.ofNat 64 (x.2.2.2.getD 0 0), .ofNat 64 (x.2.2.2.getD 1 0), .ofNat 64 (x.2.2.2.getD 2 0)⟩) else []
end NL
namespace Cx
variable {Msg Cell : Type} [Fintype Cell] (C : Cx Msg Cell) (s : NL)
/-- a weight on positions as a product of two tables of 64 -/
def Two (a b : LV) (E : ℕ → Q) : Prop := a.length = 64 ∧ b.length = 64 ∧ ∀ p < 4096, C.D (g a (p / 64)) * C.D (g b (p % 64)) = E (s4 p)
def In (hi : LV) (lo : List LV) (κ E : ℕ → Q) (c1 : Q) : Prop := lo.length = 5 ∧ ∀ k < 5, C.Two hi (lo.getD k []) fun x => [κ 0, κ 1, κ 2, κ 0 + κ 1 + κ 2, c1].getD k 0 * E x
structure HD : Prop where
  W : ∀ l < 4, ∀ (w : Array Tm) hi lo κ E c1, w.size = 10496 → C.In hi lo κ E c1 → (s.pull l w hi lo).size = 10496 ∧ ∀ j < 78, ∀ b < 64,
    C.D ((s.pull l w hi lo).getD (4096 + 64 * j + b) 0) = C.D (w.getD (4096 + 64 * j + b) 0) + ∑ k ∈ range 3, κ k * TowerProofs.dot 4096 E fun x => toK (φ l k x (· = .inl (pl (122 + j) b)))
  U : ∀ l < 3, ∀ (w : Array Tm) hi lo κ E c1 hp lp P, w.size = 10496 → C.In hi lo κ E c1 → C.Two hp lp P → C.D (s.uLow l (s.pull (l + 1) w hi lo) hi lo hp lp) =
    TowerProofs.dot 4096 P fun q => ∑ k ∈ range 3, κ k * TowerProofs.dot 4096 E (fun x => toK (φ (l + 1) k x (· = .inr q))) + c1 * if chkP l (s4 q) then E q else 0
/-- r3, r2 = the points after the rounds of layers 3, 2; o0 j = the weight of word 44 + j; inst (pm b) = b -/
def HG (pm inst : ℕ → ℕ) : Prop := ∀ (a : NL.St) (et : Tm) (o0 r3 r2 : LV), a.rs.getD 0 [] = r3 → a.rs.getD 1 [] = r2 → r3.length = s.NI → r2.length = s.NI → (∀ z ∈ C.dl r3, z * (z + 1) ≠ 0) →
  o0.length = s.nwd → a.cs.length = 132 → a.pb.length ≤ 16 → let tt := fun J => eqT (C.dl r2) J / eqT (C.dl r3) J
  C.D (s.glue a et o0) = ∑ k ∈ range 3, ∑ sl ∈ range 44, C.D (g a.cs (44 * k + sl)) * ∑ I ∈ range (2 ^ s.NI), eqT (C.dl r3) I *
    ((s.G pm k sl I).map fun x => CellTableRel.ev thQ (C.D et) x.2 * (tt (inst (x.1 / 256)) * C.D (g o0 (x.1 % 256 - 166)))).sum + (∑ i ∈ range 16, C.D (g a.pb i) * C.D (g o0 (2 + i))) * tt 0
end Cx
end TowerProofs.ReferenceVerifier
