import TowerBytes.MaskedSealImage
/-! Head and ranges of the image. No proof uses these tests. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages.FTwoLanes.Im
open KeccakPrograms
variable (I : Im)
/-- V's words 4..7 are read by the four rows 'lane + word' that hide drops, and these rows by nothing -/
def tie : Bool := let P := I.V.P; let A := P.hide.az.foldl (·.setIfInBounds · true) (Array.replicate P.w.size false); let D := P.az.filter (!A.getD · false)
  let h := fun i => i ∈ D || match P.w[i]? with | some (Wire.pub k) => decide (4 ≤ k) | _ => false
  D.length = 4 && (List.range 4).all (fun k => D.any fun i => match P.w[i]? with
    | some (Wire.sum c [(x, a), (y, b)] []) => c = 0 ∧ x = 1 ∧ y = 1 ∧ [P.w[a]?, P.w[b]?].Perm [some (.view 0 [16 + 2 * k] []), some (.pub (4 + k))] | _ => false) &&
  (P.w.foldl (fun n => fun | Wire.sum _ l p => n + l.countP (h ·.2) + p.countP (fun x => h x.1 || h x.2) | _ => n) (P.az.countP h + I.V.raw.countP fun x => x[0]! = 3 && h x[4]!)) = 8 && P.w.all fun | .pub k => k < 8 | _ => true
/-- the last 2^(la + 1) constants are read by the table rows only, in the order of withT -/
def tab : Bool := let b := sec I.m 4; let o := ([24, 56, 4, 4, 8, 8, 16].scanl (fun o z => o + 8 + z * ByteWires.le b o 8) 24).toArray; let z := 2 * 2 ^ I.la; let k := ByteWires.le b o[6]! 8 - z; let l := ByteWires.le b o[4]! 8 - z
  let n := I.K.P.n0 I.la; let m := 2 ^ (I.la - I.la / 2); let v := 2 ^ (I.la / 2)
  r32 b 16 / 256 = z && (List.range (l + z)).all (fun i => let c := r32 b (o[4]! + 12 + 8 * i); if i < l then c < k else c = k + 2 * (i - l) % z + 2 * (i - l) / z) &&
  I.K.raw.zipIdx.all fun (x, i) => x[0]! ≠ 1 ∨ x[3]! < k ∧ if i < n then x[11]! + x[12]! ≤ l else x[12]! = 0 ∨ x[10]! = 0 ∧ x[11]! + v = l + ((i - n) / (m + 2) * m + (i - n) % (m + 2)) * v
def hdSeal : Bool := let m := I.m; let h := hw m
  raw (sec m 2) [sec m 4, sec m 15, sec m 16] (sec m 5) [sec m 7, sec m 18] [I.shpX 0, I.shpX 1] &&
  ([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13, 15, 24, 25, 26, 27, 44, 56, 108, 120].map h = [0x6567616d692d7170, 0, 0, 19, 0, 0, 0, 1, 1, 0, 0, 2, 240 * h 12, 0, 0, 0, 15, 2, 15, 1] ∧ h 8 ≠ 0 ∧ h 23 ≠ h 87 ∧ 0 < h 12 ∧ h 12 ≤ 32 ∧ 2 ≤ h 14 ∧ h 14 ≤ 15 ∧ h 55 + h 119 < 2 ^ 32 ∧
    m.size = 1024 + ((List.range' 24 19).map fun j => (h j + 63) / 64 * 64).sum ∧ (List.range' 35 4 ++ 43 :: List.range' 45 5 ++ List.range' 51 4 ++ List.range' 57 23 ++ List.range' 88 20 ++ List.range' 109 5 ++ List.range' 115 4 ++ List.range' 121 7).all (h · = 0) ∧ [50, 114].all fun i => h i = 0 ∨ 4 ≤ h i ∧ h i ≤ 12) &&
  (((List.range' 24 19).scanl (fun o j => o + (h j + 63) / 64 * 64) 1024).zipIdx.all fun x => (List.range' (x.1 + h (24 + x.2)) ((64 - h (24 + x.2) % 64) % 64)).all (m.get! · = 0)) &&
  ([(4, I.K, 8), (16, I.V, 8), (15, I.S, 4)].all fun x => r32 (sec m x.1) 8 = x.2.2 && rngK (sec m x.1) (sec m 5) x.2.1) && I.tie && I.tab &&
  (List.range (h 12)).all fun i => let u := I.su i
    ([0, 1, 6, 7].map u = [1818322291, 1, 130, I.z.get.2.2] ∧ u 2 ≤ 8 ∧ ws (sec m 0) (240 * i + 32) 2 = ws m 64 2 ∧ (u 3 % 128 = 0 ∧ 128 ≤ u 3 ∨ u 3 ∈ [16, 32, 64]) ∧ u 3 ≤ 8192 ∧ (i = 0 ∨ I.su (i - 1) 3 < u 3) ∧ 2 + (I.vX i).jj ≤ u 4 ∧ u 4 ≤ 6 ∧ 3 ≤ u 5 ∧ u 5 ≤ 6 ∧ u 12 = 1 ∧ u 19 ∈ [11, 15] ∧ u (9 + 8 * u 5) = 0 ∧ 0 < u (10 + 8 * u 5)) &&
    (List.range 48).all fun j => u (12 + j) ≤ if j / 8 < u 5 then [5, 65536, 600, 24, 20, 16, if j / 8 + 1 = u 5 then 64 else 0, if j = 7 then 15 else 0].getD (j % 8) 0 else 0
end TowerProofs.ByteImages.FTwoLanes.Im
