import TowerBytes.ImageLayout
import TowerBytes.RangeTests
/-! The head of the union image: each word is read or forced, fill is 0, the batch names the digest of the bytes in section 10. No proof uses these tests.
Sections: 0 seal formats, 1 top formats, 2 top program, 3 batch format, 4 union program, 5 schedule, 6 cell and 7 its expansion, 8 parameter text, 9 counts of the levels, 10 files. Lane j has its cell at 6 + 11 j, 7 + 11 j and its program at 16 - j. Formats and top program are shared: their places for lane 1, 11 to 14, are empty. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.ByteImages
variable (m : ByteArray)
/-- shape of lane j as lfOf takes it: cb t dd cf rho A gq id, mode 15, net, branch, chain id, no further public words, margin X (0: 4) -/
def shpLane (j : ℕ) : List ℕ := let h := fun i => hw m (64 * j + i); (List.range' 16 8).map h ++ [15, hw m 8 * h 56, hw m 9 * h 56, h 55, 0, h 50]
/-- chaining value after the tag block of the lift -/
def tagLift : Q × Q := let r := sec m 3; let y := BlakeCipher.low (Rows.E (BlakeCipher.call IV 0 64 1 (d32 r r.size 1024) (d32 r r.size 1056))); (SlotProgramsModel.q2 y.a y.b, SlotProgramsModel.q2 y.c y.d)
/-- the check run before opn -/
def rawTop : Bool := raw (sec m 2) [sec m 4, sec m 15, sec m 16] (sec m 5) [sec m 7, sec m 18] [shpLane m 0, shpLane m 1]
/-- R = pg of section 2; U, V, S = parse of 4, 16, 15; fd = FD of the batch; f i = format i under G as read (seals, then tops) -/
def hdLanes (R : Raw) (U V S : KeccakPrograms.ByteWires.Raw) (fd : Q × Q) (f : ℕ → ReferenceVerifier.Fmt) : Bool := let h := hw m; let s := r32 (sec m 0); let t := r32 (sec m 1); let r := sec m 3; let p := (R.hd.getD · 0)
  rawTop m && ([0, 1, 2, 3, 4, 5, 6, 7, 10, 15, 24, 25].map h = [0x6567616d692d7170, 0, 0, 19, 0, 0, 0, 1, 1, 2, 240 * h 12, 448 * h 13] ∧ h 12 + h 13 ≤ 16 ∧ m.size = 1024 + ((List.range' 24 19).map fun j => (h j + 63) / 64 * 64).sum ∧
    (List.range' 35 4 ++ 43 :: List.range' 45 5 ++ List.range' 51 4 ++ List.range' 57 23 ++ List.range' 88 20 ++ List.range' 109 5 ++ List.range' 115 4 ++ List.range' 121 7).all (h · = 0) ∧ [44, 108].all (fun i => h i = 15 * h (i + 12) ∧ h (i + 12) ≤ 1 ∧ h (i + 11) < 2 ^ 32 ∧ (h (i + 6) = 0 ∨ h (i + 12) = 1 ∧ 4 ≤ h (i + 6) ∧ h (i + 6) ≤ 12)) ∧
    if h 13 = 0 then h 11 + h 14 + h 26 + h 27 = 0 else rngP (sec m 2) R ∧ h 11 ≤ 13 ∧ h 27 = 1088 ∧ [35, 44, 45, 46, 56, 57, 58].map p = [4 * 2 ^ h 11, 0, 16 * 2 ^ h 11, 936, h 14, 0, 1] ∧
      r32 r 0 = 1 ∧ r32 r 4 + 4 = h 11 ∧ r32 r 88 ≤ 8 ∧ (rq r 432 16, rq r 448 16) = fd ∧ d32 r r.size 360 = hash ((sec m 10).extract 32 (32 + r32 (sec m 10) 24))) &&
  (((List.range' 24 19).scanl (fun o j => o + (h j + 63) / 64 * 64) 1024).zipIdx.all fun x => (List.range' (x.1 + h (24 + x.2)) ((64 - h (24 + x.2) % 64) % 64)).all (m.get! · = 0)) &&
  ([(4, U, 8), (16, V, 4), (15, S, 4)].all fun x => r32 (sec m x.1) 8 = x.2.2 && rngK (sec m x.1) (sec m 5) x.2.1) &&
  ((fmtK r :: ((List.range (h 12 + h 13)).filter fun i => h 12 ≤ i ∨ s (240 * i + 16) = 0).map f).all fun f => (f.X ≤ 12 ∧ f.LN ≤ 24 ∧ f.nU ≤ 256 ∧ f.mf ≤ 65536) && f.lv.all fun q => q.lk ≤ 30 && rngL q.fb q.nco q.t q.gq q.gf) &&
  ((List.range (h 12)).all fun i => let u := fun j => s (240 * i + 4 * j); ([0, 1].map u = [1818322291, 1] ∧ u 2 ≤ 12 ∧ u 5 ≤ 6 ∧ ws (sec m 0) (240 * i + 32) 2 = ws m 64 2) &&
    if u 4 = 0 then [u 3, u 6] = [2 ^ ((f i).gg + 3), 130] && (List.range 48).all fun j => j / 8 < u 5 ∧ j % 8 < 6 ∨ u (12 + j) = 0 else -- small seals: option word 3 or 7, the last level seeded
    (u 3 = 2 ^ (u 3).log2 ∧ 128 ≤ u 3 ∧ u 3 ≤ 8192 ∧ 2 ≤ u 4 ∧ u 4 ≤ 6 ∧ 2 ≤ u 5 ∧ u 6 ≤ 4096 ∧ u 7 < 2 ^ 20 ∧ u 19 % 4 = 3 ∧ 0 < u (10 + 8 * u 5)) &&
      (List.range 48).all fun j => u (12 + j) ≤ if j / 8 < u 5 then [5, 65536, 600, 30, 26, 16, if j / 8 + 1 = u 5 then 64 else 0, if j = 7 then 7 else 0].getD (j % 8) 0 else 0) &&
  (List.range (h 13)).all fun i => let u := fun j => t (448 * i + 4 * j); let g := min (u 0) 6; let c := 2 ^ min (u 7 - 3) 32
    ([0, 1, 2, 3, 5, 6, 10, 11].map u = [g, 3, 1, min (t 12) 1, ((4 * p 0 + p 1 + 3 >>> g + 1) * 2 ^ g + c) / c, 1, g, 1] ∧ u 8 ≤ 9) && (List.range 72).all fun j => j / 8 < u 8 ∧ j % 8 < 7 ∨ u (12 + j) = 0
end TowerProofs.ByteImages
