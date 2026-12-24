import Validator.ValidatorProofs.Kec
/-! H on natural numbers, which the kernel computes with quickly. A number holds one lane of many states, 64 bits each, so that one
run of permN permutes them all; o has a 1 at the low bit of each place. HN hashes one string, twice hashes 1,024 strings and their digests. -/
set_option maxRecDepth 20000
set_option exponentiation.threshold 1100
namespace ByteValidator.Kernel
open Fast
noncomputable section
structure L where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Nat)
/-- Rotation by n = 64 - m; chi on one lane; sums; the steps of a round. -/
def rl (o x n m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land x (Nat.mul o (2 ^ m - 1))) n) (Nat.land (Nat.shiftRight x m) (Nat.mul o (2 ^ n - 1)))
def ch (x y z : Nat) : Nat := Nat.xor x (Nat.xor z (Nat.land y z))
def x3 (a b c : Nat) : Nat := Nat.xor (Nat.xor a b) c
def x5 (a b c d e : Nat) : Nat := x3 (x3 a b c) d e
def chi (k b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : Nat) : L := L.mk
  (Nat.xor (ch b0 b1 b2) k) (ch b1 b2 b3) (ch b2 b3 b4) (ch b3 b4 b0) (ch b4 b0 b1) (ch b5 b6 b7) (ch b6 b7 b8) (ch b7 b8 b9)
  (ch b8 b9 b5) (ch b9 b5 b6) (ch b10 b11 b12) (ch b11 b12 b13) (ch b12 b13 b14) (ch b13 b14 b10) (ch b14 b10 b11) (ch b15 b16 b17)
  (ch b16 b17 b18) (ch b17 b18 b19) (ch b18 b19 b15) (ch b19 b15 b16) (ch b20 b21 b22) (ch b21 b22 b23) (ch b22 b23 b24) (ch b23 b24 b20)
  (ch b24 b20 b21)
def rho (o k c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Nat) : L := chi k
  (rl o (x3 a0 c4 d1) 0 64) (rl o (x3 a6 c0 d2) 44 20) (rl o (x3 a12 c1 d3) 43 21) (rl o (x3 a18 c2 d4) 21 43) (rl o (x3 a24 c3 d0) 14 50)
  (rl o (x3 a3 c2 d4) 28 36) (rl o (x3 a9 c3 d0) 20 44) (rl o (x3 a10 c4 d1) 3 61) (rl o (x3 a16 c0 d2) 45 19) (rl o (x3 a22 c1 d3) 61 3)
  (rl o (x3 a1 c0 d2) 1 63) (rl o (x3 a7 c1 d3) 6 58) (rl o (x3 a13 c2 d4) 25 39) (rl o (x3 a19 c3 d0) 8 56) (rl o (x3 a20 c4 d1) 18 46)
  (rl o (x3 a4 c3 d0) 27 37) (rl o (x3 a5 c4 d1) 36 28) (rl o (x3 a11 c0 d2) 10 54) (rl o (x3 a17 c1 d3) 15 49) (rl o (x3 a23 c2 d4) 56 8)
  (rl o (x3 a2 c1 d3) 62 2) (rl o (x3 a8 c2 d4) 55 9) (rl o (x3 a14 c3 d0) 39 25) (rl o (x3 a15 c4 d1) 41 23) (rl o (x3 a21 c0 d2) 2 62)
def theta (o k c0 c1 c2 c3 c4 : Nat) := rho o k c0 c1 c2 c3 c4 (rl o c0 1 63) (rl o c1 1 63) (rl o c2 1 63) (rl o c3 1 63) (rl o c4 1 63)
def rnd (o k : Nat) (a : L) : L := a.rec fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 =>
  theta o (Nat.mul o k) (x5 a0 a5 a10 a15 a20) (x5 a1 a6 a11 a16 a21) (x5 a2 a7 a12 a17 a22) (x5 a3 a8 a13 a18 a23) (x5 a4 a9 a14 a19 a24)
    a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24
def permN (o : Nat) (a : L) : L := rnd o 0x8000000080008008 (rnd o 0x80000001 (rnd o 0x8000000000008080 (rnd o 0x8000000080008081
  (rnd o 0x800000008000000A (rnd o 0x800A (rnd o 0x8000000000000080 (rnd o 0x8000000000008002 (rnd o 0x8000000000008003
  (rnd o 0x8000000000008089 (rnd o 0x800000000000008B (rnd o 0x8000808B a)))))))))))
/-- The places f 0, .., f (n - 1); place j of a number, and of a state. -/
def pack (f : Nat → Nat) (n : Nat) : Nat := n.rec 0 fun i r => Nat.add r (Nat.shiftLeft (f i) (64 * i))
def pl (j x : Nat) : UInt64 := .ofNat (x >>> (64 * j))
def L.at (j : Nat) (a : L) : St := #v[pl j a.a0, pl j a.a1, pl j a.a2, pl j a.a3, pl j a.a4, pl j a.a5, pl j a.a6, pl j a.a7, pl j a.a8,
  pl j a.a9, pl j a.a10, pl j a.a11, pl j a.a12, pl j a.a13, pl j a.a14, pl j a.a15, pl j a.a16, pl j a.a17,
  pl j a.a18, pl j a.a19, pl j a.a20, pl j a.a21, pl j a.a22, pl j a.a23, pl j a.a24]

theorem ubit_pl (j x) {b} (h : b < 64) : ubit (pl j x) b = x.testBit (64 * j + b) := by rw [pl, ubit_ofNat, Nat.testBit_shiftRight]; simp [h]
theorem pack_lt {f : Nat → Nat} (h : ∀ i, f i < 2 ^ 64) : ∀ n, pack f n < 2 ^ (64 * n)
  | 0 => Nat.one_pos
  | n + 1 => by
    have := pack_lt h n; have := h n
    show pack f n + f n <<< (64 * n) < _
    rw [Nat.shiftLeft_eq, Nat.mul_succ, pow_add]; nlinarith
theorem pack_bit {f : Nat → Nat} (h : ∀ i, f i < 2 ^ 64) {j b} (l : b < 64) : ∀ n, j < n → (pack f n).testBit (64 * j + b) = (f j).testBit b
  | n + 1, m => by
    show (pack f n + f n <<< (64 * n)).testBit _ = _
    rw [Nat.shiftLeft_eq, add_comm, mul_comm (f n), Nat.testBit_two_pow_mul_add _ (pack_lt h n)]
    split
    · exact pack_bit h l n (by omega)
    · obtain rfl : j = n := by omega
      rw [Nat.add_sub_cancel_left]
theorem pack_mul (c) : ∀ n, pack (fun _ => 1) n * c = pack (fun _ => c) n
  | 0 => Nat.zero_mul _
  | n + 1 => by
    show (pack _ n + 1 <<< (64 * n)) * c = pack _ n + c <<< (64 * n)
    rw [add_mul, pack_mul c n, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm c]
theorem pl_pack {f : Nat → Nat} (h : ∀ i, f i < 2 ^ 64) {j n} (l : j < n) : pl j (pack f n) = .ofNat (f j) :=
  ubit_ext fun b m => by rw [ubit_pl _ _ m, pack_bit h m n l, ubit_ofNat]; simp [m]
/-- o has its ones up to place j. -/
def Ones (o j : Nat) : Prop := ∀ c < 2 ^ 64, ∀ i ≤ j, ∀ b < 64, (Nat.mul o c).testBit (64 * i + b) = c.testBit b
theorem ones {j n} (l : j < n) : Ones (pack (fun _ => 1) n) j := fun c h i m b k => by
  show (pack _ n * c).testBit _ = _
  rw [pack_mul, pack_bit (fun _ => h) k n (by omega)]
theorem ones1 : Ones 1 0 := ones (n := 1) Nat.one_pos
variable {o j : Nat} (h : Ones o j)
theorem pl_xor (x y) : pl j (Nat.xor x y) = pl j x ^^^ pl j y := ubit_ext fun b m => by
  rw [ubit_xor, ubit_pl _ _ m, ubit_pl _ _ m, ubit_pl _ _ m]; exact Nat.testBit_xor ..
theorem pl_ch (x y z) : pl j (ch x y z) = pl j x ^^^ (~~~pl j y &&& pl j z) := ubit_ext fun b m => by
  rw [ubit_xor, ubit_and, ubit_not _ m, ubit_pl _ _ m, ubit_pl _ _ m, ubit_pl _ _ m, ubit_pl _ _ m]
  show (x ^^^ (z ^^^ (y &&& z))).testBit _ = _
  simp only [Nat.testBit_xor, Nat.testBit_and]; cases y.testBit _ <;> cases z.testBit _ <;> simp
include h
theorem pl_mul {c} (l : c < 2 ^ 64) : pl j (Nat.mul o c) = .ofNat c := ubit_ext fun b m => by
  rw [ubit_pl _ _ m, h c l j le_rfl b m, ubit_ofNat]; simp [m]
theorem pl_rl (x) {n m} (e : n + m = 64 ∧ n < 64) : pl j (rl o x n m) = rot (pl j x) n := ubit_ext fun b l => by
  have p : ∀ k ≤ 64, 2 ^ k - 1 < 2 ^ 64 := fun k g => (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos).trans_le (Nat.pow_le_pow_right two_pos g)
  have r := ubit_rot (pl j x) ⟨n, e.2⟩ ⟨b, l⟩
  rw [Fin.val_sub] at r; dsimp only at r
  rw [r, ubit_pl _ _ l, ubit_pl _ _ (Nat.mod_lt _ (by decide))]
  show ((x &&& Nat.mul o _) <<< n ||| (x >>> m &&& Nat.mul o _)).testBit _ = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, h _ (p n e.2.le) j le_rfl b l, Nat.testBit_two_pow_sub_one]
  by_cases g : n ≤ b
  · rw [show 64 * j + b - n = 64 * j + (b - n) by omega, h _ (p m (by omega)) j le_rfl _ (by omega), Nat.testBit_two_pow_sub_one,
      show (64 - n + b) % 64 = b - n by omega]
    simp [show ¬ b < n by omega, show b - n < m by omega, show n ≤ 64 * j + b by omega]
  · rw [show (64 - n + b) % 64 = m + b by omega, show m + (64 * j + b) = 64 * j + (m + b) by omega]
    rcases j with _ | j
    · simp [g, show b < n by omega]
    · rw [show 64 * (j + 1) + b - n = 64 * j + (m + b) by omega, h _ (p m (by omega)) j (by omega) _ (by omega), Nat.testBit_two_pow_sub_one]
      simp [show b < n by omega]
theorem at_rnd {k} (l : k < 2 ^ 64) (a : L) : (rnd o k a).at j = rndF (a.at j) (.ofNat k) := by
  cases a
  refine Vector.toArray_inj.1 ?_
  dsimp only [rnd, theta, rho, chi, L.at, x5, x3]
  simp (disch := decide) only [pl_xor, pl_ch, pl_rl h, pl_mul h l]
  rfl
theorem at_perm (a : L) : (permN o a).at j = perm (a.at j) := by
  simp (disch := decide) only [permN, at_rnd h]
  rw [perm_fast]; rfl
omit h
/-! One string. The list functions are written with the recursors. -/
def valR (s : Str) : Nat := s.rec 0 fun b _ r => Nat.add b.1 (Nat.mul 256 r)
def leR (k : Nat) : Nat → Str := k.rec (fun _ => []) fun _ r n => Fin.ofNat 256 n :: r (Nat.div n 256)
def lenR {α : Type u} (s : List α) : Nat := s.rec 0 fun _ _ r => Nat.succ r
@[reducible] def appR {α : Type u} : Append (List α) := ⟨fun s t => s.rec t fun b _ r => b :: r⟩
def repR {α : Type u} (n : Nat) (x : α) : List α := n.rec [] fun _ r => x :: r
theorem valR_eq : @val = @valR := funext fun s => by induction s with | nil => rfl | cons b s i => exact congrArg (b.1 + 256 * ·) i
theorem leR_eq : @le = @leR := funext fun k => by induction k with | zero => rfl | succ k i => exact funext fun n => congrArg (_ :: ·) (congrFun i _)
theorem lenR_eq : @List.length.{u} = @lenR := funext fun _ => funext fun s => by induction s with | nil => rfl | cons b s i => exact congrArg Nat.succ i
theorem appR_eq : @List.instAppend.{u} = @appR := funext fun _ => congrArg Append.mk (funext fun s => funext fun t => by
  induction s with | nil => rfl | cons b s i => exact congrArg (b :: ·) i)
theorem repR_eq : @List.replicate.{u} = @repR := funext fun _ => funext fun n => funext fun x => by
  induction n with | zero => rfl | succ n i => exact congrArg (x :: ·) i
def ln (n i : Nat) : Nat := Nat.mod (Nat.shiftRight n (64 * i)) (2 ^ 64)
def mix (n : Nat) (a : L) : L := a.rec fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => L.mk
  (Nat.xor a0 (ln n 0)) (Nat.xor a1 (ln n 1)) (Nat.xor a2 (ln n 2)) (Nat.xor a3 (ln n 3)) (Nat.xor a4 (ln n 4)) (Nat.xor a5 (ln n 5)) (Nat.xor a6 (ln n 6))
  (Nat.xor a7 (ln n 7)) (Nat.xor a8 (ln n 8)) (Nat.xor a9 (ln n 9)) (Nat.xor a10 (ln n 10)) (Nat.xor a11 (ln n 11)) (Nat.xor a12 (ln n 12)) (Nat.xor a13 (ln n 13))
  (Nat.xor a14 (ln n 14)) (Nat.xor a15 (ln n 15)) (Nat.xor a16 (ln n 16)) a17 a18 a19 a20
  a21 a22 a23 a24
def chainN (k : Nat) : L → Nat → L := k.rec (fun a _ => a) fun _ r a n => r (permN 1 (mix n a)) (Nat.shiftRight n 1088)
/-- The first eight lanes at place j, as one number. -/
def L.out (j : Nat) (a : L) : Nat := pack (fun i => ln ([a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6, a.a7].getD i 0) j) 8
def HN (s : Str) : Str := let n := lenR s; let k := n / 136 + 1
  leR 64 ((chainN k ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (valR s + 31 * 256 ^ n + 2 ^ (1088 * k - 1))).out 0)
theorem ln_lt (n i) : ln n i < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem ln_eq (n i) : UInt64.ofNat (ln n i) = pl i n := UInt64.toNat_inj.1 (by
  rw [pl, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; exact Nat.mod_mod _ _)
theorem lane_pl (s i) : lane s i = pl i (val s) := by rw [lane_eq, pl, Nat.shiftRight_eq_div_pow]
theorem at_mix (s : Str) (a : L) : (mix (val s) a).at 0 = absorb (a.at 0) s := by
  have : ∀ i, pl 0 (ln (val s) i) = lane s i := fun i => (lane_pl s i).trans (ln_eq _ _).symm ▸ rfl
  cases a
  refine St_ext fun i l => ?_
  rw [absorb_get _ _ l]
  simp only [mix, L.at, pl_xor, this]
  interval_cases i <;> simp
theorem at_chain : ∀ k a s, (chainN k a (val s)).at 0 = (chain k (a.at 0) s).2
  | 0, _, _ => rfl
  | k + 1, a, s => by
    have : Nat.shiftRight (val s) 1088 = val (s.drop 136) := by
      rw [val_drop, show 256 ^ 136 = 2 ^ 1088 by decide +kernel]; exact Nat.shiftRight_eq_div_pow ..
    show (chainN k (permN 1 (mix (val s) a)) (Nat.shiftRight (val s) 1088)).at 0 = _
    rw [this, at_chain k, at_perm ones1, at_mix]; rfl
theorem out_eq (a : L) (j) : le 64 (a.out j) = lanes 8 ((a.at j)[·]!) := lane_ext (by simp) fun i l => by
  have l : i < 8 := by simp at l; omega
  rw [lane_lanes _ l, lane_pl, val_le, L.out, Nat.mod_eq_of_lt ((pack_lt (fun _ => ln_lt _ _) 8).trans_eq (by decide +kernel)),
    pl_pack (fun _ => ln_lt _ _) l, ln_eq]
  interval_cases i <;> rfl
theorem val_pad (s : Str) : val (pad s) = val s + 31 * 256 ^ s.length + 2 ^ (1088 * (s.length / 136 + 1) - 1) := by
  have e : ∀ n, 256 ^ n = 2 ^ (8 * n) := fun n => by rw [pow_mul]; rfl
  have : 2 ^ (1088 * (s.length / 136 + 1) - 1) = 256 ^ s.length * (256 ^ (135 - s.length % 136) * 128) := by
    rw [e, e, show 128 = 2 ^ 7 from rfl, ← pow_add, ← pow_add]; congr 1; omega
  rw [this, pad_eq_fast, Fast.pad]; split
  · rename_i h; rw [val_append, h]; show _ + _ * 159 = _; ring
  · rename_i h
    rw [val_append, val_append, List.length_append, List.length_cons, zero_len, val, val_zero,
      show 134 - s.length % 136 + 1 = 135 - s.length % 136 by omega, pow_add]
    show _ + _ * 31 + _ * 128 = _; ring
theorem HN_eq : @H = @HN := funext fun s => by
  rw [HN, ← lenR_eq, ← valR_eq, ← leR_eq, ← val_pad, out_eq, at_chain, H_eq]; rfl
/-! The calls two t f k w for f < 1,024, and two 12 0 on their digests. -/
def start (o n p : Nat) : L := let x := fun i => Nat.mul o (ln n i)
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15, p, 0, 0, 0, 0, 0, 0, 0, 0⟩
def again (o : Nat) (a : L) : L := ⟨a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6, a.a7, 0, 0, 0, 0, 0, 0, 0, 0, Nat.mul o 0x9F60000000000000, 0, 0, 0, 0, 0, 0, 0, 0⟩
def twice (t : Nat) (k w : Str) : L × L := let o := pack (fun _ => 1) 1024
  let a := permN o (start o (valR k + 2 ^ 512 * valR w) (pack (fun f => (f + 2 ^ 51 * t) % 2 ^ 56 + 2 ^ 56 * 0x9F) 1024)); (a, permN o (again o a))
theorem pl_zero (f) : pl f 0 = 0 := by simp [pl]
attribute [local irreducible] pl ln
theorem at_start {o j} (h : Ones o j) (n p) : ∀ i < 25, ((start o n p).at j)[i]! = if i < 16 then pl i n else if i = 16 then pl j p else 0 := fun i m => by
  have e : ∀ i, pl j (Nat.mul o (ln n i)) = pl i n := fun i => (pl_mul h (ln_lt _ _)).trans (ln_eq ..)
  interval_cases i
  iterate 16 exact e _
  · rfl
  all_goals exact pl_zero _
theorem at_again {o j} (h : Ones o j) (a) : ∀ i < 25, ((again o a).at j)[i]! = if i < 8 then (a.at j)[i]! else if i = 16 then PAD 12 0 else 0 := fun i m => by
  simp only [again, L.at, pl_mul h (show 0x9F60000000000000 < 2 ^ 64 by decide), pl_zero]
  interval_cases i <;> first | (simp; done) | rfl
attribute [local irreducible] permN pack perm start again
theorem twice_eq (t) {k w : Str} (hk : k.length ≤ 64) (hw : w.length ≤ 64) {f} (l : f < 1024) :
    let y := frame t f (k ++ zero (64 - k.length) ++ w); let u := frame 12 0 (H y ++ zero (64 - (H y).length) ++ [])
    H y = le 64 ((twice t k w).1.out f) ∧ H u = le 64 ((twice t k w).2.out f) := by
  intro y u
  have h := ones l
  have v : valR k + 2 ^ 512 * valR w = val (k ++ zero (64 - k.length) ++ w) := by
    rw [← valR_eq, val_append, val_append, val_zero, List.length_append, zero_len, show k.length + (64 - k.length) = 64 by omega,
      show 256 ^ 64 = 2 ^ 512 by decide +kernel, mul_zero, add_zero]
  have a : (sponge y).2 = (twice t k w).1.at f := by
    refine (congrArg Prod.snd (frame_one t f (by simp; omega) _ fun i m => ?_)).trans (at_perm h _).symm
    rw [v, at_start h _ _ i m, pl_pack (fun _ => by omega) l, lane_pl]; rfl
  refine ⟨by rw [out_eq, ← a, H_eq], ?_⟩
  rw [out_eq, H_eq]
  refine congrArg (fun x : St => lanes 8 (x[·]!)) ((congrArg Prod.snd (frame_one 12 0 (by simp [H_eq]) _ fun i m => ?_)).trans (at_perm h _).symm)
  rw [at_again h _ i m, List.append_nil, lane_fill]
  by_cases g : i < 8
  · rw [if_pos g, if_pos (by omega), lane_H _ g, a]; rfl
  · rw [if_neg g, lane_ge (by simp [H_eq]; omega)]; split_ifs <;> first | rfl | omega
end
end ByteValidator.Kernel
