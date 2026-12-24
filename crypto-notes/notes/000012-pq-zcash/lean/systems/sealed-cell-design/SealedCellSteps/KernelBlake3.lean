import SealedCellSteps.AuthSoundness
/-! BLAKE3, the commitment's map and the nullifier's mask on natural numbers, evaluated strictly, and proved equal to `real`.
The kernel evaluates lazily; `force` makes it compute a number before it goes on. -/
set_option linter.deprecated false
namespace SealedCell.Fast
open TowerField Leaf BlakeCompression
noncomputable def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m.succ) n
@[simp] theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl
def apply {α : Type} (n : Nat) (k : Nat → α) : α := k n
@[csimp] theorem force_apply : @force = @apply := by funext _ n k; exact force_eq n k
theorem sr (a b : Nat) : a.shiftRight b = a >>> b := rfl
theorem md (a b : Nat) : a.mod b = a % b := rfl
/-- G, with a rotation of x read from two copies of x -/
def gN (a b c d x y : Nat) (k : Nat → Nat → Nat → Nat → Nat) : Nat :=
  force (((a.add b).add x).mod 4294967296) fun a => force ((((d.xor a).mul 4294967297).shiftRight 16).mod 4294967296) fun d =>
  force ((c.add d).mod 4294967296) fun c => force ((((b.xor c).mul 4294967297).shiftRight 12).mod 4294967296) fun b =>
  force (((a.add b).add y).mod 4294967296) fun a => force ((((d.xor a).mul 4294967297).shiftRight 8).mod 4294967296) fun d =>
  force ((c.add d).mod 4294967296) fun c => force ((((b.xor c).mul 4294967297).shiftRight 7).mod 4294967296) fun b => k a b c d
def G (a b c d x y : W) : W × W × W × W :=
  let a1 := a + b + x; let d1 := (d ^^^ a1).rotateRight 16; let c1 := c + d1; let b1 := (b ^^^ c1).rotateRight 12
  let a2 := a1 + b1 + y; let d2 := (d1 ^^^ a2).rotateRight 8; let c2 := c1 + d2
  (a2, (b1 ^^^ c2).rotateRight 7, c2, d2)
theorem add_eq (a b : W) : (a.toNat.add b.toNat).mod 4294967296 = (a + b).toNat := rfl
theorem add3_eq (a b c : W) : ((a.toNat.add b.toNat).add c.toNat).mod 4294967296 = (a + b + c).toNat := by
  simp only [md, Nat.add_eq, BitVec.toNat_add]; omega
theorem xor_eq (a b : W) : a.toNat.xor b.toNat = (a ^^^ b).toNat := (BitVec.toNat_xor ..).symm
theorem rot_eq (x : W) (r) (h : r = 16 ∨ r = 12 ∨ r = 8 ∨ r = 7) : ((x.toNat.mul 4294967297).shiftRight r).mod 4294967296 = (x.rotateRight r).toNat := by
  have l := x.isLt
  have e : x.toNat <<< (32 - r) % 2 ^ 32 = (x.toNat % 2 ^ r) <<< (32 - r) := by rcases h with rfl | rfl | rfl | rfl <;> simp only [Nat.shiftLeft_eq] <;> omega
  have f : x.toNat >>> r < 2 ^ (32 - r) := by rcases h with rfl | rfl | rfl | rfl <;> simp only [Nat.shiftRight_eq_div_pow] <;> omega
  rw [BitVec.toNat_rotateRight, Nat.mod_eq_of_lt (show r < 32 by omega), e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt f]
  have g : x.toNat * 4294967297 / 2 ^ r = (x.toNat % 2 ^ r * 2 ^ (32 - r) + x.toNat / 2 ^ r) + 4294967296 * (x.toNat / 2 ^ r) := by rcases h with rfl | rfl | rfl | rfl <;> omega
  simp only [md, sr, Nat.mul_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, g, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt; rcases h with rfl | rfl | rfl | rfl <;> omega
theorem gN_eq (a b c d x y : W) (k) : gN a.toNat b.toNat c.toNat d.toNat x.toNat y.toNat k =
    k (G a b c d x y).1.toNat (G a b c d x y).2.1.toNat (G a b c d x y).2.2.1.toNat (G a b c d x y).2.2.2.toNat := by
  simp only [gN, force_eq, add_eq, add3_eq, xor_eq, rot_eq, true_or, or_true, G]
structure S where (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : Nat)
def S.of (l : List W) : S := ⟨(rd l 0).toNat, (rd l 1).toNat, (rd l 2).toNat, (rd l 3).toNat, (rd l 4).toNat, (rd l 5).toNat, (rd l 6).toNat, (rd l 7).toNat, (rd l 8).toNat, (rd l 9).toNat, (rd l 10).toNat, (rd l 11).toNat, (rd l 12).toNat, (rd l 13).toNat, (rd l 14).toNat, (rd l 15).toNat⟩
def S.force (s : S) (k : S → Nat) : Nat := Fast.force s.v0 fun a0 => Fast.force s.v1 fun a1 => Fast.force s.v2 fun a2 => Fast.force s.v3 fun a3 => Fast.force s.v4 fun a4 => Fast.force s.v5 fun a5 => Fast.force s.v6 fun a6 => Fast.force s.v7 fun a7 => Fast.force s.v8 fun a8 => Fast.force s.v9 fun a9 => Fast.force s.v10 fun a10 => Fast.force s.v11 fun a11 => Fast.force s.v12 fun a12 => Fast.force s.v13 fun a13 => Fast.force s.v14 fun a14 => Fast.force s.v15 fun a15 => k ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
theorem S.force_eq (s : S) (k) : s.force k = k s := by simp only [S.force, Fast.force_eq]
def rnd (s m : S) (k : S → Nat) : Nat :=
  gN s.v0 s.v4 s.v8 s.v12 m.v0 m.v1 fun a0 a4 a8 a12 => gN s.v1 s.v5 s.v9 s.v13 m.v2 m.v3 fun a1 a5 a9 a13 =>
  gN s.v2 s.v6 s.v10 s.v14 m.v4 m.v5 fun a2 a6 a10 a14 => gN s.v3 s.v7 s.v11 s.v15 m.v6 m.v7 fun a3 a7 a11 a15 =>
  gN a0 a5 a10 a15 m.v8 m.v9 fun a0 a5 a10 a15 => gN a1 a6 a11 a12 m.v10 m.v11 fun a1 a6 a11 a12 =>
  gN a2 a7 a8 a13 m.v12 m.v13 fun a2 a7 a8 a13 => gN a3 a4 a9 a14 m.v14 m.v15 fun a3 a4 a9 a14 => k ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
def prm (m : S) (k : S → Nat) : Nat := match m with
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ => k ⟨a2, a6, a3, a10, a7, a0, a4, a13, a1, a11, a12, a5, a9, a14, a15, a8⟩
def rnds : Nat → S → S → (S → Nat) → Nat
  | 0, s, _, k => k s
  | n+1, s, m, k => rnd s m fun s => prm m fun m => rnds n s m k
section
variable (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 x y : W)
theorem g0 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 4 8 12 x y =
    [(G v0 v4 v8 v12 x y).1, v1, v2, v3, (G v0 v4 v8 v12 x y).2.1, v5, v6, v7, (G v0 v4 v8 v12 x y).2.2.1, v9, v10, v11, (G v0 v4 v8 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g1 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 5 9 13 x y =
    [v0, (G v1 v5 v9 v13 x y).1, v2, v3, v4, (G v1 v5 v9 v13 x y).2.1, v6, v7, v8, (G v1 v5 v9 v13 x y).2.2.1, v10, v11, v12, (G v1 v5 v9 v13 x y).2.2.2, v14, v15] := rfl
theorem g2 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 6 10 14 x y =
    [v0, v1, (G v2 v6 v10 v14 x y).1, v3, v4, v5, (G v2 v6 v10 v14 x y).2.1, v7, v8, v9, (G v2 v6 v10 v14 x y).2.2.1, v11, v12, v13, (G v2 v6 v10 v14 x y).2.2.2, v15] := rfl
theorem g3 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 7 11 15 x y =
    [v0, v1, v2, (G v3 v7 v11 v15 x y).1, v4, v5, v6, (G v3 v7 v11 v15 x y).2.1, v8, v9, v10, (G v3 v7 v11 v15 x y).2.2.1, v12, v13, v14, (G v3 v7 v11 v15 x y).2.2.2] := rfl
theorem g4 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 0 5 10 15 x y =
    [(G v0 v5 v10 v15 x y).1, v1, v2, v3, v4, (G v0 v5 v10 v15 x y).2.1, v6, v7, v8, v9, (G v0 v5 v10 v15 x y).2.2.1, v11, v12, v13, v14, (G v0 v5 v10 v15 x y).2.2.2] := rfl
theorem g5 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 1 6 11 12 x y =
    [v0, (G v1 v6 v11 v12 x y).1, v2, v3, v4, v5, (G v1 v6 v11 v12 x y).2.1, v7, v8, v9, v10, (G v1 v6 v11 v12 x y).2.2.1, (G v1 v6 v11 v12 x y).2.2.2, v13, v14, v15] := rfl
theorem g6 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 2 7 8 13 x y =
    [v0, v1, (G v2 v7 v8 v13 x y).1, v3, v4, v5, v6, (G v2 v7 v8 v13 x y).2.1, (G v2 v7 v8 v13 x y).2.2.1, v9, v10, v11, v12, (G v2 v7 v8 v13 x y).2.2.2, v14, v15] := rfl
theorem g7 : g [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] 3 4 9 14 x y =
    [v0, v1, v2, (G v3 v4 v9 v14 x y).1, (G v3 v4 v9 v14 x y).2.1, v5, v6, v7, v8, (G v3 v4 v9 v14 x y).2.2.1, v10, v11, v12, v13, (G v3 v4 v9 v14 x y).2.2.2, v15] := rfl
end
theorem rnd_eq {s : List W} (h : s.length = 16) (m k) : rnd (.of s) (.of m) k = k (.of (round s m)) := by
  match s, h with
  | [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15], _ =>
    simp only [round, g0, g1, g2, g3, g4, g5, g6, g7]
    simp only [rnd, S.of, rd, List.getD_cons_succ, List.getD_cons_zero, gN_eq]
theorem rnds_eq : ∀ n {s : List W} (_ : s.length = 16) m k, rnds n (.of s) (.of m) k = k (.of (rounds n s m))
  | 0, _, _, _, _ => rfl
  | n+1, s, h, m, k => by rw [rnds, rnd_eq h]; exact rnds_eq n (by simp [round, g, h]) (permute m) k
/-- four words as one number, and back -/
def pk (d : Dg) : Nat := d.a.toNat + 2 ^ 64 * (d.b.toNat + 2 ^ 64 * (d.c.toNat + 2 ^ 64 * d.d.toNat))
def up (n : Nat) : Dg := ⟨n64 n, n64 (n / 2 ^ 64), n64 (n / 2 ^ 128), n64 (n / 2 ^ 192)⟩
theorem up_pk (d : Dg) : up (pk d) = d := by
  have := d.a.isLt; have := d.b.isLt; have := d.c.isLt; have := d.d.isLt
  apply D.ext <;> apply BitVec.eq_of_toNat_eq <;> simp only [up, pk, BitVec.toNat_ofNat] <;> omega
def h32 (n i : Nat) : Nat := Nat.mod (Nat.shiftRight n i) 4294967296
def p8 (a b c d e f g h : Nat) : Nat := a + 2 ^ 32 * (b + 2 ^ 32 * (c + 2 ^ 32 * (d + 2 ^ 32 * (e + 2 ^ 32 * (f + 2 ^ 32 * (g + 2 ^ 32 * h))))))
/-- seven rounds on key k and block (p, q) -/
def core (t len fl k p q : Nat) (fin : S → Nat) : Nat :=
  S.force ⟨h32 k 0, h32 k 32, h32 k 64, h32 k 96, h32 k 128, h32 k 160, h32 k 192, h32 k 224, 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, h32 t 0, h32 t 32, h32 len 0, h32 fl 0⟩ fun s =>
  S.force ⟨h32 p 0, h32 p 32, h32 p 64, h32 p 96, h32 p 128, h32 p 160, h32 p 192, h32 p 224, h32 q 0, h32 q 32, h32 q 64, h32 q 96, h32 q 128, h32 q 160, h32 q 192, h32 q 224⟩ fun m => rnds 7 s m fin
def lo (t len fl k p q : Nat) : Nat := core t len fl k p q fun s => p8 (s.v0.xor s.v8) (s.v1.xor s.v9) (s.v2.xor s.v10) (s.v3.xor s.v11) (s.v4.xor s.v12) (s.v5.xor s.v13) (s.v6.xor s.v14) (s.v7.xor s.v15)
def hi (t len fl k p q : Nat) : Nat := core t len fl k p q fun s => p8 (s.v8.xor (h32 k 0)) (s.v9.xor (h32 k 32)) (s.v10.xor (h32 k 64)) (s.v11.xor (h32 k 96)) (s.v12.xor (h32 k 128)) (s.v13.xor (h32 k 160)) (s.v14.xor (h32 k 192)) (s.v15.xor (h32 k 224))
def call (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t : K) (len fl : Nat) (k : Dg) (m : List K) : Dg :=
  force t.toNat fun t => force len fun len => force fl fun fl => force (pk k) fun k => force (pk (ofL m)) fun p => force (pk (ofL (m.drop 4))) fun q => force (f t len fl k p q) up
theorem h32_pk (d : Dg) : h32 (pk d) 0 = (d.a.extractLsb' 0 32).toNat ∧ h32 (pk d) 32 = (d.a.extractLsb' 32 32).toNat ∧ h32 (pk d) 64 = (d.b.extractLsb' 0 32).toNat ∧ h32 (pk d) 96 = (d.b.extractLsb' 32 32).toNat ∧ h32 (pk d) 128 = (d.c.extractLsb' 0 32).toNat ∧ h32 (pk d) 160 = (d.c.extractLsb' 32 32).toNat ∧ h32 (pk d) 192 = (d.d.extractLsb' 0 32).toNat ∧ h32 (pk d) 224 = (d.d.extractLsb' 32 32).toNat := by
  have := d.a.isLt; have := d.b.isLt; have := d.c.isLt; have := d.d.isLt
  simp only [h32, pk, BitVec.extractLsb'_toNat, sr, md, Nat.shiftRight_eq_div_pow]; omega
theorem core_eq (t : K) (len fl k m fin) : core t.toNat len fl (pk k) (pk (ofL m)) (pk (ofL (m.drop 4))) fin = fin (.of (rounds 7
    (RowChecker.flat k.l ++ IV.take 4 ++ [t.extractLsb' 0 32, t.extractLsb' 32 32, .ofNat 32 len, .ofNat 32 fl]) (RowChecker.flat ((List.range 8).map (m.getD · 0))))) := by
  refine Eq.trans ?_ (rnds_eq 7 rfl _ fin); rw [core, S.force_eq, S.force_eq]; simp only [h32_pk]
  congr 1
  simp only [ofL, List.getD_eq_getElem?_getD, List.getElem?_drop]; rfl
theorem app_nat (b a : W) : (b ++ a).toNat = a.toNat + 2 ^ 32 * b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]; omega
theorem up_p8 (a b c d e f g h : W) : up (p8 a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat) = ofL (RowChecker.unflat [a, b, c, d, e, f, g, h]) := by
  rw [← up_pk (ofL _)]; congr 1
  show _ = (b ++ a).toNat + 2 ^ 64 * ((d ++ c).toNat + 2 ^ 64 * ((f ++ e).toNat + 2 ^ 64 * (h ++ g).toNat))
  simp only [app_nat, p8]; omega
theorem lo_eq : call lo = cmp := by
  funext t len fl k m; simp only [call, force_eq, lo, core_eq, S.of, xor_eq, up_p8]; unfold cmp; rfl
theorem hi_eq : call hi = Cell.cmpHi := by
  funext t len fl k m; simp only [call, force_eq, hi, core_eq, S.of, h32_pk, xor_eq, up_p8]; unfold Cell.cmpHi; rfl
def cv (k : Dg) (m : List K) : Nat → Dg
  | 0 => k
  | i+1 => call lo 0 64 (16 + if i = 0 then 1 else 0) (cv k m i) (m.drop (8 * i))
theorem cv_eq (k m) : ∀ i, cv k m i = Cell.cv k m i
  | 0 => rfl
  | i+1 => by rw [cv, cv_eq k m i, lo_eq, Cell.cv]
def last (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (t : K) (k : Dg) (len : Nat) (m : List K) : Dg := force len fun len => call f t (len - 64 * Cell.lastB len) (Cell.lastF len) (cv k m (Cell.lastB len)) (m.drop (8 * Cell.lastB len))
theorem KH_eq : last lo 0 = Cell.KH := by funext k len m; simp only [last, force_eq, cv_eq, lo_eq, Cell.KH]
def kd (net dom : String) : Nat := let b := ("pq shielded " ++ net ++ dom).toList.map Char.toNat
  pk (call lo 0 0 75 (call lo 0 b.length 43 (ofL (RowChecker.unflat IV)) (wordsOf b)) [])
def H (net dom : String) (m : List K) : Dg := String.casesOn dom fun b h => force (kd net ⟨b, h⟩) fun k => last lo 0 (up k) (8 * m.length) m
theorem H_eq (P : Cell.Par) : H P.net = Cell.H P := by
  funext d m; cases d; simp only [H, force_eq, kd, up_pk, KH_eq, lo_eq, Cell.H]; unfold Cell.kd; rfl
/-- multiplication in GF(2^64), bit by bit, stopping when no bit is left -/
def mul : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, a, b => force a fun a => force b fun b => cond (b.beq 0) 0
    ((cond (b.mod 2 |>.beq 1) a 0).xor (mul n ((Nat.mod (a.shiftLeft 1) 18446744073709551616).xor (cond ((a.shiftRight 63).mod 2 |>.beq 1) 27 0)) (b.shiftRight 1)))
theorem bit_eq (n i : Nat) : ((n.shiftRight i).mod 2).beq 1 = n.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq, sr, Nat.shiftRight_eq_div_pow]; rfl
theorem go_zero (b : K) : ∀ n a i, b.toNat >>> i = 0 → go b n a i = 0
  | 0, _, _, _ => rfl
  | n+1, a, i, h => by
    have : b.getLsbD i = false := by rw [BitVec.getLsbD, ← bit_eq, sr, h]; rfl
    rw [go, go_zero b n _ _ (by rw [Nat.shiftRight_succ, h]), this]; simp
theorem mul_eq (b : K) : ∀ n (a : K) i, mul n a.toNat (b.toNat >>> i) = (go b n a i).toNat
  | 0, _, _ => rfl
  | n+1, a, i => by
    rw [mul, force_eq, force_eq]
    cases z : (b.toNat >>> i).beq 0
    · have e : (xt a).toNat = (Nat.mod (a.toNat.shiftLeft 1) 18446744073709551616).xor (cond ((a.toNat.shiftRight 63).mod 2 |>.beq 1) 27 0) := by
        rw [bit_eq, xt, BitVec.toNat_xor, BitVec.toNat_shiftLeft, BitVec.getLsbD]; cases a.toNat.testBit 63 <;> rfl
      have f := bit_eq b.toNat i; rw [sr] at f
      rw [cond_false, ← e, sr, ← Nat.shiftRight_add, mul_eq b n, go, BitVec.toNat_xor, f, BitVec.getLsbD]; cases b.toNat.testBit i <;> rfl
    · rw [go_zero b _ _ _ (Nat.eq_of_beq_eq_true z)]; rfl
def hank (a : Nat → K) (q : Nat) : List Nat → Nat
  | [] => 0
  | x :: s => (mul 64 (a q).toNat x).xor (hank a (q + 1) s)
theorem hank_eq (P : Cell.Par) : ∀ (s : List K) q, hank P.a q (s.map (·.toNat)) = (Cell.hank P q s).toNat
  | [], _ => rfl
  | x :: s, q => by rw [List.map_cons, hank, hank_eq P s, Cell.hank, BitVec.toNat_xor, show kmul (P.a q) x = go x 64 (P.a q) 0 by unfold kmul; rfl, ← mul_eq]; rfl
def T0 (a : Nat → K) (x y z : Nat) : Nat := let l := (Cell.Mask.l (up x, up y, up z)).map (·.toNat); pk ⟨n64 (hank a 0 l), n64 (hank a 1 l), n64 (hank a 2 l), n64 (hank a 3 l)⟩
def T (a : Nat → K) (s : Mask) : Dg := force (pk s.1) fun x => force (pk s.2.1) fun y => force (pk s.2.2) fun z => force (T0 a x y z) up
def xof (k lam : Dg) : Mask := (last lo 0 k 33 (lam.l ++ [3]), last hi 0 k 33 (lam.l ++ [3]), last lo 1 k 33 (lam.l ++ [3]))
theorem xof_eq : xof = Cell.xof96 := by funext k l; simp only [xof, last, force_eq, cv_eq, lo_eq, hi_eq]; rfl
def env (P : Cell.Par) (Vf : Dg → Dg → (Nat → K) → Prop) : Env := ⟨H P.net, T P.a, fun nk rcm bl lam =>
  xof (Cell.xorD (Cell.xorD (last lo 0 nk 33 (lam.l ++ [n64 0])) (last lo 0 rcm 33 (lam.l ++ [n64 1]))) (last lo 0 bl 33 (lam.l ++ [n64 2]))) lam, Vf, P.alg, P.depth⟩
theorem env_eq (P V) : env P V = real P V := by
  have : T P.a = (real P V).T := by funext s; simp only [T, T0, force_eq, up_pk, hank_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  rw [env, H_eq, this, xof_eq, KH_eq]; rfl
/-- values from the BLAKE3 reference library: keyed hashes of one and of sixteen blocks under derived keys, and 96 bytes of keyed output -/
theorem vectors (P : Cell.Par) (h : P.net = "test") : Cell.H P "st" [1, 2, 3] = ⟨0x070a1757adc3c33b, 0xe540fbbf4eeabe5e, 0x96fb32f8c4d59da5, 0xcc6be318c331fb57⟩ ∧
    Cell.H P "R" ((List.range 128).map n64) = ⟨0x61eff13a3d0fb00c, 0x7461350b319e8c6d, 0xcba44af3b5cab12f, 0xf2a92356280c05c4⟩ ∧
    Cell.xof96 ⟨1, 2, 3, 4⟩ ⟨5, 6, 7, 8⟩ = (⟨0x609e74a49a3e8e67, 0x7dc61f40274a0350, 0xa07386415a0fc3bc, 0x8b76399e006e07f7⟩,
      ⟨0x81d7ef208550994c, 0x7b7b90641b19acb6, 0xaf270f0f3e58d545, 0x908c661922011a94⟩, ⟨0xbfad461f69543d6f, 0x8c814f5af1c4bb4a, 0x2fc3e717b1f5cf37, 0x3f9ff0acd46c770b⟩) := by
  rw [← H_eq, ← xof_eq, h]; decide +kernel
/-! A test of Inj on a list: each new input must have a new digest, and none is zero. -/
def pack : List K → Nat
  | [] => 1
  | w :: l => w.toNat + 2 ^ 64 * pack l
theorem pack_pos : ∀ l, 0 < pack l
  | [] => Nat.one_pos
  | _ :: l => by have := pack_pos l; simp only [pack]; omega
theorem pack_inj : ∀ {l m}, pack l = pack m → l = m
  | [], [], _ => rfl
  | [], _ :: l, h | _ :: l, [], h => by have := pack_pos l; simp only [pack] at h; omega
  | a :: l, b :: m, h => by
    have := a.isLt; have := b.isLt; simp only [pack] at h
    rw [BitVec.eq_of_toNat_eq (x := a) (y := b) (by omega), pack_inj (l := l) (m := m) (by omega)]
noncomputable def mem (e : Nat) (l : List Nat) : Bool := List.rec false (fun x _ ih => cond (e.beq x) true ih) l
theorem mem_iff {e} : ∀ {l}, mem e l = true ↔ e ∈ l
  | [] => by simp [mem]
  | x :: l => by
    have : mem e (x :: l) = cond (e.beq x) true (mem e l) := rfl
    rw [this, List.mem_cons, ← mem_iff (l := l), ← Nat.beq_eq]; cases e.beq x <;> simp
def code (E : Env) (q : Qy) : Nat := pk (ev E q) + 2 ^ 256 * pack q.2
noncomputable def chk (E : Env) (L : List Qy) : List Nat → List Nat → Bool := List.rec (fun _ _ => true) (fun q _ ih A D =>
  force (pk (ev E q)) fun a => force (a + 2 ^ 256 * pack q.2) fun e => cond (mem e D) (ih A D) (cond (mem a A) false (ih (a :: A) (e :: D)))) L
theorem code_mod (E q) : code E q % 2 ^ 256 = pk (ev E q) := by
  have := (ev E q).a.isLt; have := (ev E q).b.isLt; have := (ev E q).c.isLt; have := (ev E q).d.isLt; simp only [code, pk]; omega
def Good (D : List Nat) : Prop := ∀ e ∈ D, e % 2 ^ 256 ≠ 0 ∧ ∀ f ∈ D, e % 2 ^ 256 = f % 2 ^ 256 → e = f
theorem chk_ok (E) : ∀ L A D, chk E L A D = true → 0 ∈ A → (∀ e ∈ D, e % 2 ^ 256 ∈ A) → Good D → ∃ D', Good D' ∧ D ⊆ D' ∧ ∀ q ∈ L, code E q ∈ D'
  | [], _, D, _, _, _, g => ⟨D, g, fun _ => id, nofun⟩
  | q :: L, A, D, h, z, a, g => by
    have e : chk E (q :: L) A D = cond (mem (code E q) D) (chk E L A D) (cond (mem (pk (ev E q)) A) false (chk E L (pk (ev E q) :: A) (code E q :: D))) :=
      by unfold chk; simp only [force_eq]; rfl
    rw [e] at h; cases m : mem (code E q) D <;> rw [m] at h
    · cases n : mem (pk (ev E q)) A <;> rw [n] at h; rotate_left; cases h
      have n : pk (ev E q) ∉ A := fun k => by rw [mem_iff.2 k] at n; cases n
      have c := code_mod E q
      obtain ⟨D', x, y, w⟩ := chk_ok E L _ _ h (.tail _ z) (List.forall_mem_cons.2 ⟨c ▸ .head _, fun e m => .tail _ (a e m)⟩) (List.forall_mem_cons.2
        ⟨⟨fun k => n (c ▸ k ▸ z), List.forall_mem_cons.2 ⟨fun _ => rfl, fun f m k => absurd (c ▸ k ▸ a f m) n⟩⟩,
         fun e m => ⟨(g e m).1, List.forall_mem_cons.2 ⟨fun k => absurd (c ▸ k ▸ a e m) n, (g e m).2⟩⟩⟩)
      exact ⟨D', x, fun _ m => y (.tail _ m), List.forall_mem_cons.2 ⟨y (.head _), w⟩⟩
    · obtain ⟨D', x, y, w⟩ := chk_ok E L A D h z a g; exact ⟨D', x, y, List.forall_mem_cons.2 ⟨y (mem_iff.1 m), w⟩⟩
theorem inj_of_chk {E L} (h : chk E L [0] [] = true) : Inj E (· ∈ L) := by
  obtain ⟨D, g, -, w⟩ := chk_ok E L _ _ h (.head _) nofun nofun
  refine ⟨fun {p q} a b _ e => pack_inj ?_, fun {q} a _ e => (g _ (w q a)).1 (by rw [code_mod, e]; rfl)⟩
  have := (g _ (w p a)).2 _ (w q b) (by rw [code_mod, code_mod, e]); simp only [code, e] at this; omega
end SealedCell.Fast
