import LedgerRules.GateRelation
/-! BLAKE3's compression on numerals, in a form that the kernel evaluates quickly, and the proof that it is realC. -/
namespace WideSignerLink
open TowerField Leaf CompiledCircuits BlakeCompression
/-- passes n on as a numeral -/
def now {α} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
theorem now_eq {α} (n) (k : Nat → α) : now n k = k n := by cases n <;> rfl
def add3 (a b c : Nat) : Nat := Nat.mod (Nat.add (Nat.add a b) c) 4294967296
def add2 (a b : Nat) : Nat := Nat.mod (Nat.add a b) 4294967296
def rot (a b r : Nat) : Nat := Nat.lor (Nat.shiftRight (Nat.xor a b) r) (Nat.mod (Nat.shiftLeft (Nat.xor a b) (Nat.sub 32 r)) 4294967296)
theorem add2_eq (a b : W) : add2 a.toNat b.toNat = (a + b).toNat := (BitVec.toNat_add a b).symm
theorem add3_eq (a b c : W) : add3 a.toNat b.toNat c.toNat = (a + b + c).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod]; rfl
theorem rot_eq (a b : W) {r} (h : r < 32) : rot a.toNat b.toNat r = ((a ^^^ b).rotateRight r).toNat := by
  rw [BitVec.toNat_rotateRight, BitVec.toNat_xor, Nat.mod_eq_of_lt h]; rfl
def gN {α} (a b c d x y : Nat) (k : Nat → Nat → Nat → Nat → α) : α :=
  now (add3 a b x) fun a => now (rot d a 16) fun d => now (add2 c d) fun c => now (rot b c 12) fun b =>
  now (add3 a b y) fun a => now (rot d a 8) fun d => now (add2 c d) fun c => now (rot b c 7) fun b => k a b c d
def gW (a b c d x y : W) : W × W × W × W :=
  let a := a + b + x; let d := (d ^^^ a).rotateRight 16; let c := c + d; let b := (b ^^^ c).rotateRight 12
  let a := a + b + y; let d := (d ^^^ a).rotateRight 8; let c := c + d; let b := (b ^^^ c).rotateRight 7; (a, b, c, d)
theorem gN_eq {α} (a b c d x y : W) (k : Nat → Nat → Nat → Nat → α) : gN a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat k =
    k (gW a b c d x y).1.toNat (gW a b c d x y).2.1.toNat (gW a b c d x y).2.2.1.toNat (gW a b c d x y).2.2.2.toNat := by
  simp (disch := decide) only [gN, now_eq, add2_eq, add3_eq, rot_eq, gW]
abbrev F16 (α : Type) := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α
def roundN {α} (k : F16 α) : F16 (F16 α) := fun m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 =>
  gN s0 s4 s8 s12 m0 m1 fun s0 s4 s8 s12 => gN s1 s5 s9 s13 m2 m3 fun s1 s5 s9 s13 => gN s2 s6 s10 s14 m4 m5 fun s2 s6 s10 s14 => gN s3 s7 s11 s15 m6 m7 fun s3 s7 s11 s15 =>
  gN s0 s5 s10 s15 m8 m9 fun s0 s5 s10 s15 => gN s1 s6 s11 s12 m10 m11 fun s1 s6 s11 s12 => gN s2 s7 s8 s13 m12 m13 fun s2 s7 s8 s13 => gN s3 s4 s9 s14 m14 m15 fun s3 s4 s9 s14 =>
  k s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15
def roundsN {α} (k : F16 α) : Nat → F16 (F16 α)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => k
  | n + 1 => fun m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 => roundN (roundsN k n m2 m6 m3 m10 m7 m0 m4 m13 m1 m11 m12 m5 m9 m14 m15 m8) m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
def app {α} (f : F16 α) (l : List W) : α := f (rd l 0).toNat (rd l 1).toNat (rd l 2).toNat (rd l 3).toNat (rd l 4).toNat (rd l 5).toNat (rd l 6).toNat (rd l 7).toNat (rd l 8).toNat (rd l 9).toNat (rd l 10).toNat (rd l 11).toNat (rd l 12).toNat (rd l 13).toNat (rd l 14).toNat (rd l 15).toNat
theorem explicit {l : List W} (h : l.length = 16) : l = [rd l 0, rd l 1, rd l 2, rd l 3, rd l 4, rd l 5, rd l 6, rd l 7, rd l 8, rd l 9, rd l 10, rd l 11, rd l 12, rd l 13, rd l 14, rd l 15] := by
  iterate 16 obtain _ | ⟨_, l⟩ := l; · simp at h
  obtain _ | _ := l; · rfl
  · simp at h
section
variable {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 x y : W}
theorem g0 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 0 4 8 12 x y = [(gW s0 s4 s8 s12 x y).1, s1, s2, s3, (gW s0 s4 s8 s12 x y).2.1, s5, s6, s7, (gW s0 s4 s8 s12 x y).2.2.1, s9, s10, s11, (gW s0 s4 s8 s12 x y).2.2.2, s13, s14, s15] := rfl
theorem g1 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 1 5 9 13 x y = [s0, (gW s1 s5 s9 s13 x y).1, s2, s3, s4, (gW s1 s5 s9 s13 x y).2.1, s6, s7, s8, (gW s1 s5 s9 s13 x y).2.2.1, s10, s11, s12, (gW s1 s5 s9 s13 x y).2.2.2, s14, s15] := rfl
theorem g2 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 2 6 10 14 x y = [s0, s1, (gW s2 s6 s10 s14 x y).1, s3, s4, s5, (gW s2 s6 s10 s14 x y).2.1, s7, s8, s9, (gW s2 s6 s10 s14 x y).2.2.1, s11, s12, s13, (gW s2 s6 s10 s14 x y).2.2.2, s15] := rfl
theorem g3 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 3 7 11 15 x y = [s0, s1, s2, (gW s3 s7 s11 s15 x y).1, s4, s5, s6, (gW s3 s7 s11 s15 x y).2.1, s8, s9, s10, (gW s3 s7 s11 s15 x y).2.2.1, s12, s13, s14, (gW s3 s7 s11 s15 x y).2.2.2] := rfl
theorem g4 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 0 5 10 15 x y = [(gW s0 s5 s10 s15 x y).1, s1, s2, s3, s4, (gW s0 s5 s10 s15 x y).2.1, s6, s7, s8, s9, (gW s0 s5 s10 s15 x y).2.2.1, s11, s12, s13, s14, (gW s0 s5 s10 s15 x y).2.2.2] := rfl
theorem g5 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 1 6 11 12 x y = [s0, (gW s1 s6 s11 s12 x y).1, s2, s3, s4, s5, (gW s1 s6 s11 s12 x y).2.1, s7, s8, s9, s10, (gW s1 s6 s11 s12 x y).2.2.1, (gW s1 s6 s11 s12 x y).2.2.2, s13, s14, s15] := rfl
theorem g6 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 2 7 8 13 x y = [s0, s1, (gW s2 s7 s8 s13 x y).1, s3, s4, s5, s6, (gW s2 s7 s8 s13 x y).2.1, (gW s2 s7 s8 s13 x y).2.2.1, s9, s10, s11, s12, (gW s2 s7 s8 s13 x y).2.2.2, s14, s15] := rfl
theorem g7 : g [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15] 3 4 9 14 x y = [s0, s1, s2, (gW s3 s4 s9 s14 x y).1, (gW s3 s4 s9 s14 x y).2.1, s5, s6, s7, s8, (gW s3 s4 s9 s14 x y).2.2.1, s10, s11, s12, s13, (gW s3 s4 s9 s14 x y).2.2.2, s15] := rfl
end
attribute [local irreducible] gW
theorem roundN_eq {α} (k : F16 α) (m) {s : List W} (h : s.length = 16) : app (app (roundN k) m) s = app k (round s m) := by
  rw [explicit h]; generalize rd s 0 = s0, rd s 1 = s1, rd s 2 = s2, rd s 3 = s3, rd s 4 = s4, rd s 5 = s5, rd s 6 = s6, rd s 7 = s7, rd s 8 = s8, rd s 9 = s9, rd s 10 = s10, rd s 11 = s11, rd s 12 = s12, rd s 13 = s13, rd s 14 = s14, rd s 15 = s15
  rw [round, g0, g1, g2, g3, g4, g5, g6, g7]
  show roundN k (rd m 0).toNat (rd m 1).toNat (rd m 2).toNat (rd m 3).toNat (rd m 4).toNat (rd m 5).toNat (rd m 6).toNat (rd m 7).toNat (rd m 8).toNat (rd m 9).toNat (rd m 10).toNat (rd m 11).toNat (rd m 12).toNat (rd m 13).toNat (rd m 14).toNat (rd m 15).toNat s0.toNat s1.toNat s2.toNat s3.toNat s4.toNat s5.toNat s6.toNat s7.toNat s8.toNat s9.toNat s10.toNat s11.toNat s12.toNat s13.toNat s14.toNat s15.toNat = _
  simp only [roundN, gN_eq, app, rd, List.getD_cons_succ, List.getD_cons_zero]
theorem round_length (s m) : (round s m).length = s.length := by simp [round, g]
attribute [local irreducible] roundN round
theorem app_permute {α} (f : F16 α) (m) : app f (permute m) = f (rd m 2).toNat (rd m 6).toNat (rd m 3).toNat (rd m 10).toNat (rd m 7).toNat (rd m 0).toNat (rd m 4).toNat (rd m 13).toNat (rd m 1).toNat (rd m 11).toNat (rd m 12).toNat (rd m 5).toNat (rd m 9).toNat (rd m 14).toNat (rd m 15).toNat (rd m 8).toNat := rfl
theorem roundsN_succ {α} (k : F16 α) (n m) : app (roundsN k (n + 1)) m = app (roundN (app (roundsN k n) (permute m))) m := by
  rw [app_permute, app, app, roundsN]
theorem roundsN_eq {α} (k : F16 α) : ∀ n m {s : List W}, s.length = 16 → app (app (roundsN k n) m) s = app k (rounds n s m) ∧ (rounds n s m).length = 16
  | 0, _, _, h => ⟨rfl, h⟩
  | n + 1, m, s, h => by rw [roundsN_succ, roundN_eq _ m h, rounds]; exact roundsN_eq k n (permute m) ((round_length s m).trans h)
/-- app with its arguments as numerals -/
def appNow {α} (f : F16 α) (l : List W) : α := now (rd l 0).toNat fun a0 => now (rd l 1).toNat fun a1 => now (rd l 2).toNat fun a2 => now (rd l 3).toNat fun a3 => now (rd l 4).toNat fun a4 => now (rd l 5).toNat fun a5 => now (rd l 6).toNat fun a6 => now (rd l 7).toNat fun a7 => now (rd l 8).toNat fun a8 => now (rd l 9).toNat fun a9 => now (rd l 10).toNat fun a10 => now (rd l 11).toNat fun a11 => now (rd l 12).toNat fun a12 => now (rd l 13).toNat fun a13 => now (rd l 14).toNat fun a14 => now (rd l 15).toNat fun a15 => f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
theorem appNow_eq {α} (f : F16 α) (l) : appNow f l = app f l := by simp only [appNow, now_eq, app]
def seven {α : Type} (s m : List W) (k : List W → α) : α := appNow (appNow (roundsN (fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => k [.ofNat 32 a0, .ofNat 32 a1, .ofNat 32 a2, .ofNat 32 a3, .ofNat 32 a4, .ofNat 32 a5, .ofNat 32 a6, .ofNat 32 a7, .ofNat 32 a8, .ofNat 32 a9, .ofNat 32 a10, .ofNat 32 a11, .ofNat 32 a12, .ofNat 32 a13, .ofNat 32 a14, .ofNat 32 a15]) 7) m) s
theorem seven_eq {α} {s : List W} (m) (k : List W → α) (h : s.length = 16) : seven s m k = k (rounds 7 s m) := by
  rw [seven, appNow_eq, appNow_eq, (roundsN_eq _ 7 m h).1, app]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rw [← explicit (roundsN_eq (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ()) 7 m h).2]
def nowK {α} (x : K) (k : K → α) : α := now x.toNat fun n => k (.ofNat 64 n)
def nowD {α} (x : Dg) (k : Dg → α) : α := nowK x.a fun a => nowK x.b fun b => nowK x.c fun c => nowK x.d fun d => k ⟨a, b, c, d⟩
theorem nowD_eq {α} (x) (k : Dg → α) : nowD x k = k x := by simp only [nowD, nowK, now_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
def fastC : Cf := fun t lf k p q => nowD k fun k => nowD p fun p => nowD q fun q => let cv := RowChecker.flat k.l
  seven (cv ++ IV.take 4 ++ [t.extractLsb' 0 32, t.extractLsb' 32 32, .ofNat 32 (lf.toNat % 2 ^ 32), .ofNat 32 (lf.toNat / 2 ^ 32)]) (RowChecker.flat (p.l ++ q.l)) fun s =>
    nowD (ofL (RowChecker.unflat ((List.range 8).map fun i => rd s i ^^^ rd s (i + 8)))) fun u => (u, ofL (RowChecker.unflat ((List.range 8).map fun i => rd s (i + 8) ^^^ rd cv i)))
theorem fastC_eq : fastC = realC := by
  funext t lf k p q
  simp only [fastC, nowD_eq]; rw [seven_eq _ _ rfl, realC]; unfold cmp Cell.cmpHi; rfl
end WideSignerLink
