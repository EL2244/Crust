import TowerProofs.SealTopNativeCheck
import Words.Blake2b
/-! The instance of G, a definition: BLAKE2b-512 (RFC 7693) of the 128 bytes ct.a | cv | m0 | m1 | ct.b | ct.c | ct.d, unkeyed, with a fixed personal string; also the image tree over bytes, its root and the FD, and the lemma run_runs. -/
namespace TowerProofs.GSeal.ImagePinning
open TowerField Rows
/-- G. The personal string is "pq-proof-tower-G". -/
def gB (z : In) : Out := let y := Words.blake2bBlock 0x666f6f72702d7170 0x472d7265776f742d #v[z.ct.a, z.cv.a, z.cv.b, z.cv.c, z.cv.d, z.m0.a, z.m0.b, z.m0.c, z.m0.d, z.m1.a, z.m1.b, z.m1.c, z.m1.d, z.ct.b, z.ct.c, z.ct.d]
  ⟨⟨y[0], y[1], y[2], y[3]⟩, ⟨y[4], y[5], y[6], y[7]⟩⟩
/-! The same function on machine words, for compiled code and for evaluation in proofs. -/
namespace Fast
structure V16 where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt64)
@[inline] def ro (x k : UInt64) : UInt64 := x >>> k ||| x <<< (64 - k)
def r2 (s : V16) (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 : UInt64) : V16 := let ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := s
  let v0 := v0 + v4 + m0; let v12 := ro (v12 ^^^ v0) 32; let v8 := v8 + v12; let v4 := ro (v4 ^^^ v8) 24; let v0 := v0 + v4 + m1; let v12 := ro (v12 ^^^ v0) 16; let v8 := v8 + v12; let v4 := ro (v4 ^^^ v8) 63
  let v1 := v1 + v5 + m2; let v13 := ro (v13 ^^^ v1) 32; let v9 := v9 + v13; let v5 := ro (v5 ^^^ v9) 24; let v1 := v1 + v5 + m3; let v13 := ro (v13 ^^^ v1) 16; let v9 := v9 + v13; let v5 := ro (v5 ^^^ v9) 63
  let v2 := v2 + v6 + m4; let v14 := ro (v14 ^^^ v2) 32; let v10 := v10 + v14; let v6 := ro (v6 ^^^ v10) 24; let v2 := v2 + v6 + m5; let v14 := ro (v14 ^^^ v2) 16; let v10 := v10 + v14; let v6 := ro (v6 ^^^ v10) 63
  let v3 := v3 + v7 + m6; let v15 := ro (v15 ^^^ v3) 32; let v11 := v11 + v15; let v7 := ro (v7 ^^^ v11) 24; let v3 := v3 + v7 + m7; let v15 := ro (v15 ^^^ v3) 16; let v11 := v11 + v15; let v7 := ro (v7 ^^^ v11) 63
  let v0 := v0 + v5 + m8; let v15 := ro (v15 ^^^ v0) 32; let v10 := v10 + v15; let v5 := ro (v5 ^^^ v10) 24; let v0 := v0 + v5 + m9; let v15 := ro (v15 ^^^ v0) 16; let v10 := v10 + v15; let v5 := ro (v5 ^^^ v10) 63
  let v1 := v1 + v6 + m10; let v12 := ro (v12 ^^^ v1) 32; let v11 := v11 + v12; let v6 := ro (v6 ^^^ v11) 24; let v1 := v1 + v6 + m11; let v12 := ro (v12 ^^^ v1) 16; let v11 := v11 + v12; let v6 := ro (v6 ^^^ v11) 63
  let v2 := v2 + v7 + m12; let v13 := ro (v13 ^^^ v2) 32; let v8 := v8 + v13; let v7 := ro (v7 ^^^ v8) 24; let v2 := v2 + v7 + m13; let v13 := ro (v13 ^^^ v2) 16; let v8 := v8 + v13; let v7 := ro (v7 ^^^ v8) 63
  let v3 := v3 + v4 + m14; let v14 := ro (v14 ^^^ v3) 32; let v9 := v9 + v14; let v4 := ro (v4 ^^^ v9) 24; let v3 := v3 + v4 + m15; let v14 := ro (v14 ^^^ v3) 16; let v9 := v9 + v14; let v4 := ro (v4 ^^^ v9) 63
  ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩
def gB (z : In) : Out := let w0 : UInt64 := ⟨z.ct.a⟩; let w1 : UInt64 := ⟨z.cv.a⟩; let w2 : UInt64 := ⟨z.cv.b⟩; let w3 : UInt64 := ⟨z.cv.c⟩; let w4 : UInt64 := ⟨z.cv.d⟩; let w5 : UInt64 := ⟨z.m0.a⟩; let w6 : UInt64 := ⟨z.m0.b⟩; let w7 : UInt64 := ⟨z.m0.c⟩; let w8 : UInt64 := ⟨z.m0.d⟩; let w9 : UInt64 := ⟨z.m1.a⟩; let w10 : UInt64 := ⟨z.m1.b⟩; let w11 : UInt64 := ⟨z.m1.c⟩; let w12 : UInt64 := ⟨z.m1.d⟩; let w13 : UInt64 := ⟨z.ct.b⟩; let w14 : UInt64 := ⟨z.ct.c⟩; let w15 : UInt64 := ⟨z.ct.d⟩
  let h : V16 := ⟨(0x6a09e667f3bcc908 ^^^ 0x01010040), 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1, 0x9b05688c2b3e6c1f, (0x1f83d9abfb41bd6b ^^^ 0x666f6f72702d7170), (0x5be0cd19137e2179 ^^^ 0x472d7265776f742d), 0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, (0x510e527fade682d1 ^^^ 128), 0x9b05688c2b3e6c1f, (~~~0x1f83d9abfb41bd6b), 0x5be0cd19137e2179⟩; let s := h
  let s := r2 s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let s := r2 s w14 w10 w4 w8 w9 w15 w13 w6 w1 w12 w0 w2 w11 w7 w5 w3
  let s := r2 s w11 w8 w12 w0 w5 w2 w15 w13 w10 w14 w3 w6 w7 w1 w9 w4
  let s := r2 s w7 w9 w3 w1 w13 w12 w11 w14 w2 w6 w5 w10 w4 w0 w15 w8
  let s := r2 s w9 w0 w5 w7 w2 w4 w10 w15 w14 w1 w11 w12 w6 w8 w3 w13
  let s := r2 s w2 w12 w6 w10 w0 w11 w8 w3 w4 w13 w7 w5 w15 w14 w1 w9
  let s := r2 s w12 w5 w1 w15 w14 w13 w4 w10 w0 w7 w6 w3 w9 w2 w8 w11
  let s := r2 s w13 w11 w7 w14 w12 w1 w3 w9 w5 w0 w15 w4 w8 w6 w2 w10
  let s := r2 s w6 w15 w14 w9 w11 w3 w0 w8 w12 w2 w13 w7 w1 w4 w10 w5
  let s := r2 s w10 w2 w8 w4 w7 w6 w1 w5 w15 w11 w9 w14 w3 w12 w13 w0
  let s := r2 s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let s := r2 s w14 w10 w4 w8 w9 w15 w13 w6 w1 w12 w0 w2 w11 w7 w5 w3
  ⟨⟨(s.v0 ^^^ s.v8 ^^^ h.v0).toBitVec, (s.v1 ^^^ s.v9 ^^^ h.v1).toBitVec, (s.v2 ^^^ s.v10 ^^^ h.v2).toBitVec, (s.v3 ^^^ s.v11 ^^^ h.v3).toBitVec⟩, ⟨(s.v4 ^^^ s.v12 ^^^ h.v4).toBitVec, (s.v5 ^^^ s.v13 ^^^ h.v5).toBitVec, (s.v6 ^^^ s.v14 ^^^ h.v6).toBitVec, (s.v7 ^^^ s.v15 ^^^ h.v7).toBitVec⟩⟩
section
open Standards Standards.Rfc7693 Agree.Blake2b
attribute [local instance] BLAKE2b
def all (s : V16) : Vector W 16 := #v[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7, s.v8, s.v9, s.v10, s.v11, s.v12,
  s.v13, s.v14, s.v15].map (·.toBitVec)
theorem gB_eq (z : Rows.In) : (gB z).lo.l ++ (gB z).hi.l = (F (personal 64 0x666f6f72702d7170 0x472d7265776f742d)
    #v[z.ct.a, z.cv.a, z.cv.b, z.cv.c, z.cv.d, z.m0.a, z.m0.b, z.m0.c, z.m0.d, z.m1.a, z.m1.b, z.m1.c, z.m1.d,
      z.ct.b, z.ct.c, z.ct.d] 128 true).toList := by
  have q (s : V16) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) :
      r2 s x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 =
      let a := mixU s.v0 s.v4 s.v8 s.v12 x0 x1; let b := mixU s.v1 s.v5 s.v9 s.v13 x2 x3
      let c := mixU s.v2 s.v6 s.v10 s.v14 x4 x5; let d := mixU s.v3 s.v7 s.v11 s.v15 x6 x7
      let e := mixU a.1 b.2.1 c.2.2.1 d.2.2.2 x8 x9; let f := mixU b.1 c.2.1 d.2.2.1 a.2.2.2 x10 x11
      let g := mixU c.1 d.2.1 a.2.2.1 b.2.2.2 x12 x13; let h := mixU d.1 a.2.1 b.2.2.1 c.2.2.2 x14 x15
      ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1,
        f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩ := rfl
  have t := twelve all r2 (fun v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
    simp only [all, q, mixU_eq, Vector.map_mk, List.map_toArray, List.map, mixing_eq])
    ⟨0x6a09e667f3bcc908 ^^^ 0x01010040, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1,
      0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b ^^^ 0x666f6f72702d7170, 0x5be0cd19137e2179 ^^^ 0x472d7265776f742d,
      0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1, 0x510e527fade682d1 ^^^ 128,
      0x9b05688c2b3e6c1f, ~~~0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩
    ⟨z.ct.a⟩ ⟨z.cv.a⟩ ⟨z.cv.b⟩ ⟨z.cv.c⟩ ⟨z.cv.d⟩ ⟨z.m0.a⟩ ⟨z.m0.b⟩ ⟨z.m0.c⟩ ⟨z.m0.d⟩ ⟨z.m1.a⟩ ⟨z.m1.b⟩ ⟨z.m1.c⟩ ⟨z.m1.d⟩
    ⟨z.ct.b⟩ ⟨z.ct.c⟩ ⟨z.ct.d⟩
  simp only [Vector.map_mk, List.map_toArray, List.map] at t
  rw [F_rounds, show start _ 128 true = all _ from ?_, t, gB]
  · dsimp only
    generalize r2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = v
    have e (a b c : W) : a ^^^ b ^^^ c = c ^^^ a ^^^ b := by ac_rfl
    simp only [UInt64.toBitVec_xor, e v.v0.toBitVec, e v.v1.toBitVec, e v.v2.toBitVec, e v.v3.toBitVec, e v.v4.toBitVec,
      e v.v5.toBitVec, e v.v6.toBitVec, e v.v7.toBitVec, all, Vector.map_mk, List.map_toArray, List.map]
    rfl
  · decide +kernel
end
end Fast
@[csimp] theorem gB_eq_fast : @gB = @Fast.gB := funext fun z => by
  have e := Fast.gB_eq z
  rw [gB, Words.blake2bBlock, Words.blake2bInit_eq, show (64 : BitVec 8).setWidth 64 = 64 from rfl]
  generalize Standards.Rfc7693.F (V := Standards.Rfc7693.BLAKE2b) _ _ _ _ = y, Fast.gB z = o at e ⊢
  obtain ⟨⟨l⟩, hl⟩ := y
  obtain rfl : o.lo.l ++ o.hi.l = l := e
  rfl
theorem run_runs {A C α : Type} (f : A → C) (p : OP A C α) : p.Runs (fun g => g.2 = f g.1) (p.run f) := by
  induction p with
  | ret => exact .ret
  | ask x k ih => exact .ask rfl (ih _)
def d32 (b : ByteArray) (o : ℕ) : D := ⟨(le b o 8).toBitVec, (le b (o + 8) 8).toBitVec, (le b (o + 16) 8).toBitVec, (le b (o + 24) 8).toBitVec⟩
/-- node (h, i) of the image tree over the bytes b, n leaves -/
def img (G : In → Out) (n : ℕ) (b : ByteArray) : ℕ → ℕ → D
  | 0, i => (G (nd (tg 7 0 0 0 0 i) (d32 b (96 * i)) (d32 b (96 * i + 32)) (d32 b (96 * i + 64)))).lo
  | h + 1, i => (G (nd (tg 7 0 (h + 1) 0 0 i) z4 (img G n b h (2 * i)) (if (2 * i + 1) * 2 ^ h < n then img G n b h (2 * i + 1) else z4))).lo
def root (G : In → Out) (b : ByteArray) : D := let n := (b.size + 95) / 96; img G n b (if n ≤ 1 then 0 else (n - 1).log2 + 1) 0
/-- FD of a lane -/
def fdAt (G : In → Out) (r : D) (len lane : ℕ) : D := (G (nd 8 r ⟨.ofNat 64 len, .ofNat 64 lane, 0, 0⟩ z4)).lo
def fdOf (G : In → Out) (b : ByteArray) : D := fdAt G (root G b) b.size 0
end TowerProofs.GSeal.ImagePinning
