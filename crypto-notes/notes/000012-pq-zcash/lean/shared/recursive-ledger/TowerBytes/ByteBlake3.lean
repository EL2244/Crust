import TowerProofs.Blake3TreeMode
import TowerProofs.Blake3GateRows
/-! BLAKE3 on bytes, defined from Rows.E; a fast E on machine words, proved equal. -/
namespace TowerProofs.ByteImages
open Rows TowerProofs.BlakeCipher
structure S where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : UInt32)
def S.l (s : S) : List (BitVec 32) := [s.v0.toBitVec, s.v1.toBitVec, s.v2.toBitVec, s.v3.toBitVec, s.v4.toBitVec, s.v5.toBitVec, s.v6.toBitVec, s.v7.toBitVec, s.v8.toBitVec, s.v9.toBitVec, s.v10.toBitVec, s.v11.toBitVec, s.v12.toBitVec, s.v13.toBitVec, s.v14.toBitVec, s.v15.toBitVec]
@[inline] def ror (x k : UInt32) : UInt32 := x >>> k ||| x <<< (32 - k)
@[inline] def gU (a b c d x y : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b + x; let d1 := ror (d ^^^ a1) 16; let c1 := c + d1; let b1 := ror (b ^^^ c1) 12
  let a3 := a1 + b1 + y; let d2 := ror (d1 ^^^ a3) 8; let c2 := c1 + d2
  (a3, ror (b1 ^^^ c2) 7, c2, d2)
theorem gU_eq (a b c d x y) : let p := gU a b c d x y; let q := Rows.G a.toBitVec b.toBitVec c.toBitVec d.toBitVec x.toBitVec y.toBitVec
    p.1.toBitVec = q.1 ∧ p.2.1.toBitVec = q.2.1 ∧ p.2.2.1.toBitVec = q.2.2.1 ∧ p.2.2.2.toBitVec = q.2.2.2 := ⟨rfl, rfl, rfl, rfl⟩
def rnd (s m : S) : S :=
  let a := gU s.v0 s.v4 s.v8 s.v12 m.v0 m.v1; let b := gU s.v1 s.v5 s.v9 s.v13 m.v2 m.v3; let c := gU s.v2 s.v6 s.v10 s.v14 m.v4 m.v5; let d := gU s.v3 s.v7 s.v11 s.v15 m.v6 m.v7
  let e := gU a.1 b.2.1 c.2.2.1 d.2.2.2 m.v8 m.v9; let f := gU b.1 c.2.1 d.2.2.1 a.2.2.2 m.v10 m.v11; let g := gU c.1 d.2.1 a.2.2.1 b.2.2.2 m.v12 m.v13; let h := gU d.1 a.2.1 b.2.2.1 c.2.2.2 m.v14 m.v15
  ⟨e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1, f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2⟩
def prm (m : S) : S := ⟨m.v2, m.v6, m.v3, m.v10, m.v7, m.v0, m.v4, m.v13, m.v1, m.v11, m.v12, m.v5, m.v9, m.v14, m.v15, m.v8⟩
theorem rnd_l (s m) : (rnd s m).l = BlakeCompression.round s.l m.l := by
  simp only [BlakeCompression.round, S.l, g0, g1, g2, g3, g4, g5, g6, g7, rnd, (gU_eq _ _ _ _ _ _).1, (gU_eq _ _ _ _ _ _).2.1, (gU_eq _ _ _ _ _ _).2.2.1, (gU_eq _ _ _ _ _ _).2.2.2]; rfl
def rnds : Nat → S → S → S
  | 0, s, _ => s
  | n + 1, s, m => rnds n (rnd s m) (prm m)
theorem rnds_l : ∀ n s m, (rnds n s m).l = BlakeCompression.rounds n s.l m.l
  | 0, _, _ => rfl
  | n + 1, s, m => by rw [rnds, rnds_l, rnd_l]; rfl
@[inline] def lo (x : UInt64) : UInt32 := x.toUInt32
@[inline] def hi (x : UInt64) : UInt32 := (x >>> 32).toUInt32
@[inline] def pk (l h : UInt32) : TowerField.K := (l.toUInt64 ||| h.toUInt64 <<< 32).toBitVec
theorem lo_eq (x) : (lo ⟨x⟩).toBitVec = x.extractLsb' 0 32 := by ext i h; simp [lo]
theorem hi_eq (x) : (hi ⟨x⟩).toBitVec = x.extractLsb' 32 32 := by ext i h; simp [hi]
theorem pk_eq (l h) : pk l h = h.toBitVec ++ l.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq; intro i u; show _ = (h.toBitVec ++ l.toBitVec : BitVec (32 + 32)).getLsbD i
  rw [BitVec.getLsbD_append]; by_cases c : i < 32
  · simp [pk, u, c, -BitVec.getLsbD_eq_getElem]
  · simp [pk, u, c, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_of_ge _ _ (show 32 ≤ i from by omega), show i - 32 < 64 by omega]
def un (x y : D) : S := let u0 : UInt64 := ⟨x.a⟩; let u1 : UInt64 := ⟨x.b⟩; let u2 : UInt64 := ⟨x.c⟩; let u3 : UInt64 := ⟨x.d⟩; let u4 : UInt64 := ⟨y.a⟩; let u5 : UInt64 := ⟨y.b⟩; let u6 : UInt64 := ⟨y.c⟩; let u7 : UInt64 := ⟨y.d⟩
  ⟨lo u0, hi u0, lo u1, hi u1, lo u2, hi u2, lo u3, hi u3, lo u4, hi u4, lo u5, hi u5, lo u6, hi u6, lo u7, hi u7⟩
def Ef (x : In) : Out := let s := rnds 7 (un x.cv x.ct) (un x.m0 x.m1); ⟨⟨pk s.v0 s.v1, pk s.v2 s.v3, pk s.v4 s.v5, pk s.v6 s.v7⟩, ⟨pk s.v8 s.v9, pk s.v10 s.v11, pk s.v12 s.v13, pk s.v14 s.v15⟩⟩
@[csimp] theorem E_fast : @Rows.E = @Ef := by
  funext x
  have u : ∀ a b : D, RowChecker.flat (a.l ++ b.l) = (un a b).l := fun a b => by simp only [un, S.l, lo_eq, hi_eq]; rfl
  simp only [Rows.E, u, ← rnds_l, Ef, pk_eq]; rfl
/-- byte o as a 64-bit word; bytes from lim on read as 0 -/
def u8 (b : ByteArray) (o lim : Nat) : UInt64 := if o < lim then (b.get! o).toUInt64 else 0
def w64 (b : ByteArray) (lim o : Nat) : TowerField.K := (u8 b o lim ||| u8 b (o + 1) lim <<< 8 ||| u8 b (o + 2) lim <<< 16 ||| u8 b (o + 3) lim <<< 24 ||| u8 b (o + 4) lim <<< 32 ||| u8 b (o + 5) lim <<< 40 ||| u8 b (o + 6) lim <<< 48 ||| u8 b (o + 7) lim <<< 56).toBitVec
def d32 (b : ByteArray) (lim o : Nat) : D := ⟨w64 b lim o, w64 b lim (o + 8), w64 b lim (o + 16), w64 b lim (o + 24)⟩
def IV : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, 0x9B05688C510E527F#64, 0x5BE0CD191F83D9AB#64⟩
variable (b : ByteArray)
/-- as BlakeCipher.chunk and BlakeCipher.tree, on the bytes from 1024 t to lim -/
def chunkB (t lim : Nat) (rt : Bool) : Nat → Bool → Nat → D → D
  | 0, f, o, c => low (E (call c t (lim - o) (8 * rt.toNat + 2 + f.toNat) (d32 b lim o) (d32 b lim (o + 32))))
  | n + 1, f, o, c => chunkB t lim rt n false (o + 64) (low (E (call c t 64 f.toNat (d32 b lim o) (d32 b lim (o + 32)))))
def treeB : Nat → Nat → Bool → Nat → D
  | 0, t, rt, lim => chunkB b t lim rt ((lim - 1024 * t - 1) / 64) true (1024 * t) IV
  | h + 1, t, rt, lim => if lim ≤ 1024 * (t + 2 ^ h) then treeB h t rt lim else low (E (call IV 0 64 (8 * rt.toNat + 4) (treeB h t false (1024 * (t + 2 ^ h))) (treeB h (t + 2 ^ h) false lim)))
def hash : D := treeB b 32 0 true b.size
/-- BLAKE3 of a string of 64-bit words -/
def hashW (m : List TowerField.K) : D := (b3 false IV m).run E
#print axioms E_fast
end TowerProofs.ByteImages
