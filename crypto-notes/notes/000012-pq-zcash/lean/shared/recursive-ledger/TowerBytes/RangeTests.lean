import TowerBytes.ProofFileChecker
import TowerProofs.LeafByteCheck
import Std.Data.HashSet
/-! Range tests. No proof uses them: they keep the numbers where a 32-bit reading and this one agree, and all indices inside their arrays. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages
open KeccakPrograms.ByteWires (le NOL)
/-- leaf program b = parse K, schedule v -/
def rngK (b v : ByteArray) (K : KeccakPrograms.ByteWires.Raw) : Bool := let o := ([24, 56, 4, 4, 8, 8, 16, 16, 48].scanl (fun o z => o + 8 + z * le b o 8) 24).toArray; let n := fun s => le b o[s]! 8
  let nl := 50 * (K.P.ncall + r32 b 4 / 12 + 1); let ln := fun x => decide (x = NOL ∨ x < nl); let nm := K.P.mp.size; let nk := n 6; let nx := n 2
  (o[9]! = b.size ∧ K.P.ncall ≤ 4096 ∧ r32 b 4 ≤ 49152 ∧ K.emap < nm ∧ n 7 = 128 * nm ∧ K.P.mp[0]! = (Array.range 128).map (fun i => Q.of (2 ^ i)) ∧ r32 v 0 ≤ 32 ∧ r32 v 4 ≤ 8 ∧ r32 v 8 ≤ 24) &&
  (K.raw.zipIdx.all fun (x, i) => if x[0]! = 1 then x[3]! < nk ∧ x[9]! + x[10]! ≤ nx ∧ x[11]! + x[12]! ≤ n 4 ∧ x[13]! + x[14]! ≤ n 5 else x[0]! = 2 || (x[2]! < nm && [5, 6, 7, 8].all (ln x[·]!)) &&
    (x[0]! = 0 ∨ x[0]! = 3 ∧ x[5]! < nl ∧ x[6]! = NOL ∧ x[7]! < nl ∧ x[8]! = NOL ∧ x[3]! < nm ∧ x[4]! < i ∧ (x[1]! ≠ 2 ∨ x[9]! + 8 ≤ nx ∧ (List.range' x[9]! 8).all (K.X[·]! < i)))) &&
  (K.P.w.zipIdx.all fun | (.sum _ l p, i) => l.all (·.2 < i) && p.all fun p => p.1 < i ∧ p.2 < i | _ => true) && (List.range (n 4)).all (fun i => r32 b (o[4]! + 8 + 8 * i) < n 1 ∧ r32 b (o[4]! + 12 + 8 * i) < nk) &&
  K.X.all (· < n 1) && (List.range (2 * n 5)).all (fun i => r32 b (o[5]! + 8 + 4 * i) < K.P.w.size) &&
  K.P.az.all (· < K.P.w.size) && K.fx.all (·.all ln) && K.hop.all fun h => let d := h[1]!; let x := h[2]!; let y := h[3]!; match h[0]! with
    | 0 => d < nl ∧ ln y ∧ h[4]! % 16 ≤ 8 ∧ x + h[4]! % 16 ≤ K.rl | 1 => d < nl ∧ ln x ∧ ln y | 2 => d < K.P.ncall | 3 => d + 6 < nl ∧ y + 6 < nl ∧ x < nl ∧ h[4]! < 64
    | 4 => x < nl ∧ y + 8 ≤ K.rl | 5 => d < nl ∧ x < nl ∧ y / 256 < 31 | _ => false
/-- node program b = pg R: no count is cut, the sections fill the file, every entry of every table is in range, used or not; places are those of the words -/
def rngP (b : ByteArray) (R : Raw) : Bool := let h := (R.hd.getD · 0); let o := pg0 b; let u := fun s i => r32 b (o[s]! + 4 * i); let a := fun n (p : Nat → Bool) => (List.range n).all p
  (a 16 (fun i => h i = r32 b (4 * i)) ∧ R.len + 4096 = b.size ∧ h 0 ≤ 32 ∧ h 1 ≤ 128 ∧ h 2 = 9 ∧ h 3 = h 0 + (h 1 + 1) / 2 + 1 ∧ h 3 ≤ 64 ∧ h 4 ≤ 20 ∧ h 5 ≤ 2 ^ h 4 ∧ h 6 ≤ h 5 ∧ h 7 ≤ 4096 ∧ h 8 ≤ 65536 ∧ h 11 < 2 ^ 21 ∧ h 12 ≤ 2 ^ 20 ∧ h 13 ≤ 3 ∧
    (18 :: 19 :: 20 :: List.range' 36 9).all (h · = 0) ∧ b.size < 2 ^ 27 ∧ u 4 0 = 0 ∧ u 4 (h 10) = h 11 ∧ rq b o[1]! 16 = 1 ∧
    (R.P.view.foldl (fun (s : Std.HashSet (Array Nat)) v => s.insert (v.map BitVec.toNat)) {.replicate 128 0}).size = h 7 + 1) && -- views are nonzero and distinct
  a (h 8) (fun i => u 2 (2 * i) < 52 + h 13 ∧ u 2 (2 * i + 1) < h 7) && a (h 9) (fun i => u 3 (3 * i + 1) < h 8 ∧ R.loc[u 3 (3 * i + 2)]? = some (u 3 (3 * i) * 4096 + u 2 (2 * u 3 (3 * i + 1)))) &&
  a (h 10) (fun i => u 4 i ≤ u 4 (i + 1)) && a (h 11) (fun i => u 5 (2 * i) < h 9 ∧ u 5 (2 * i + 1) < h 12) && [R.P.sa, R.P.sb, R.P.sc, R.P.sx].all (fun s => s.all (· < h 10) && s.foldl (fun n f => n + (u 4 (f + 1) - u 4 f)) 0 < 2 ^ 26) && R.loc.all (fun x => x / 4096 < 512 * h 3 ∧ x % 4096 < 52 + h 13) &&
  R.op.all fun | .row p n _ e => p + n ≤ h 5 ∧ p < h 5 ∧ e ≤ h 10 | .dv _ _ _ e | .mx _ _ _ _ e => e ≤ h 10 | .cl p _ _ => p < 1024 * h 0 | .rd .. => true | _ => false
/-- before any parser runs: the counts of the node program p, of the leaf programs k, of the schedule v and of the expanded circuits x fit their sections; the shapes t are small -/
def raw (p : ByteArray) (k : List ByteArray) (v : ByteArray) (x : List ByteArray) (t : List (List Nat)) : Bool := let o := pg0 p
  (t.all fun t => (t.zip [1, 46, 16, 16, 256, 65536, 32, 2 ^ 32 - 1]).all fun y => y.1 ≤ y.2) &&
  (p.size = 0 || o[15]! + 4096 = p.size && (List.range (r32 p 40)).all fun i => r32 p (o[4]! + 4 * i) ≤ r32 p (o[4]! + 4 * i + 4)) &&
  (k.all fun b => let o := ([24, 56, 4, 4, 8, 8, 16, 16, 48].scanl (fun o z => o + 8 + z * le b o 8) 24).toArray
    o[9]! = b.size && (List.range (le b o[1]! 8)).foldl (fun s i => let q := o[1]! + 8 + 56 * i; s + r32 b (q + 36) + r32 b (q + 44) + r32 b (q + 52)) 0 ≤ b.size) &&
  (r32 v 0 ≤ 32 && (List.range (6 + 5 * r32 v 0)).foldl (fun o _ => o + 4 + 4 * r32 v o) 12 = v.size) &&
  x.all fun b => let w := fun i => (w64 b b.size (8 * i)).toNat; (w 0 ≤ 65536 ∧ w 1 ≤ 16 ∧ w 2 ≤ 64 ∧ w 3 ≤ 16 ∧ w 4 ≤ b.size) && 8 * (List.range 4).foldl (fun o _ => o + 1 + w o + 8192) ((List.range (w 4)).foldl (fun o _ => o + 1 + 4 * (w o >>> 44)) 5) ≤ b.size
/-- a level: fold, cosets (a power of two), queries, ground bits -/
def rngL (fb nco t gq gf : Nat) : Bool := fb ≤ 5 ∧ nco = 2 ^ nco.log2 ∧ t ≤ 600 ∧ gq ≤ 30 ∧ gf ≤ 26
end TowerProofs.ByteImages
