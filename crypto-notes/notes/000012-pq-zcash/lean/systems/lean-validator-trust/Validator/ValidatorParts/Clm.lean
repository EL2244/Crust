import Validator.Prim
/-! The product in F by integer products with holes (the method of Pornin's constant-time GHASH in BearSSL); proved equal to F.mul. -/
namespace ByteValidator.HoleProducts
theorem xl (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by rw [← Nat.xor_assoc, Nat.xor_comm a, Nat.xor_assoc]
theorem xc (a b : Nat) : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
macro "xors" : tactic => `(tactic| simp only [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd, Nat.xor_assoc, Nat.xor_comm, xl, xc,
  Nat.xor_self, Nat.xor_zero, Nat.zero_xor, Nat.shiftLeft_zero, Nat.zero_shiftLeft])
theorem shl_lt {x m} (n) (h : x < 2 ^ m) : x <<< n < 2 ^ (m + n) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos n)
/-- The carryless product. -/
def C (x y : Nat) : Nat := if y = 0 then 0 else C x (y / 2) <<< 1 ^^^ if y % 2 = 1 then x else 0
decreasing_by omega
theorem C0 (x) : C x 0 = 0 := by rw [C]; rfl
theorem Ce (x y) : C x y = C x (y / 2) <<< 1 ^^^ if y % 2 = 1 then x else 0 := by
  by_cases h : y = 0
  · subst h; simp [C0]
  · rw [C, if_neg h]
theorem ind {p : Nat → Prop} (h0 : p 0) (h : ∀ y, p (y / 2) → p y) (y) : p y :=
  Nat.strongRecOn y fun y ih => if e : y = 0 then e ▸ h0 else h y (ih _ (by omega))
theorem C_xl (a b y) : C (a ^^^ b) y = C a y ^^^ C b y := by
  induction y using ind with
  | h0 => simp [C0]
  | h y ih => rw [Ce, ih, Ce a y, Ce b y]; split <;> xors
theorem C_sl (a k y) : C (a <<< k) y = C a y <<< k := by
  induction y using ind with
  | h0 => simp [C0]
  | h y ih => rw [Ce, ih, Ce a y]; split <;> xors <;> rw [Nat.add_comm]
theorem C_xr (a y) : ∀ z, C a (y ^^^ z) = C a y ^^^ C a z := by
  induction y using ind with
  | h0 => simp [C0]
  | h y ih =>
    intro z
    rw [Ce, Nat.xor_div_two, ih, Ce a y, Ce a z]
    by_cases p : y % 2 = 1 <;> by_cases q : z % 2 = 1 <;> simp only [Nat.xor_mod_two_eq_one, p, q, if_true, if_false, iff_self, not_true,
      iff_false, false_iff, not_false_eq_true] <;> xors
theorem C_sr (a y) : ∀ k, C a (y <<< k) = C a y <<< k
  | 0 => rfl
  | k + 1 => by rw [Ce, Nat.shiftLeft_succ y, Nat.mul_div_cancel_left _ (by decide), C_sr a y k, if_neg (by omega)]; xors
theorem C1 (a) : C a 1 = a := by rw [Ce]; simp [C0]
theorem C1' (y) : C 1 y = y := by
  induction y using ind with
  | h0 => exact C0 1
  | h y ih =>
    rw [Ce, ih]
    refine Nat.eq_of_testBit_eq fun i => ?_
    cases i <;> split <;> simp_all [Nat.testBit_succ, Nat.xor_div_two, Nat.shiftLeft_succ, Nat.mul_div_cancel_left]
theorem C_lt {a m} (h : a < 2 ^ m) : ∀ n y, y < 2 ^ n → C a y < 2 ^ (m + n)
  | 0, y, l => by rw [show y = 0 by omega, C0]; exact Nat.two_pow_pos _
  | n + 1, y, l => by
    have := C_lt h n (y / 2) (by omega)
    have : 2 ^ m ≤ 2 ^ (m + (n + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Ce]; refine Nat.xor_lt_two_pow ?_ (by split <;> omega)
    rw [Nat.shiftLeft_eq, ← Nat.add_assoc, Nat.pow_succ 2 (m + n)]; omega
/-! Digits in base 16. -/
def dg (s : Nat) : Nat → Nat
  | 0 => s % 16
  | t + 1 => dg (s / 16) t
theorem dg0 : ∀ t, dg 0 t = 0
  | 0 => rfl
  | t + 1 => dg0 t
theorem dg_ext : ∀ n a b, a < 16 ^ n → b < 16 ^ n → (∀ t < n, dg a t = dg b t) → a = b
  | 0, _, _, _, _, _ => by omega
  | n + 1, a, b, x, y, h => by
    have := dg_ext n (a / 16) (b / 16) (by omega) (by omega) fun t l => h (t + 1) (by omega)
    have : a % 16 = b % 16 := h 0 (by omega)
    omega
theorem dg_add : ∀ t a b, (∀ t, dg a t + dg b t < 16) → dg (a + b) t = dg a t + dg b t
  | 0, a, b, h => by have := h 0; simp only [dg] at *; omega
  | t + 1, a, b, h => by
    have : a % 16 + b % 16 < 16 := h 0
    rw [dg, show (a + b) / 16 = a / 16 + b / 16 by omega]; exact dg_add t _ _ fun t => h (t + 1)
theorem dg_xor : ∀ t a b, dg (a ^^^ b) t = dg a t ^^^ dg b t
  | 0, _, _ => Nat.xor_mod_two_pow (n := 4)
  | t + 1, a, b => by rw [dg, show (a ^^^ b) / 16 = _ from Nat.xor_div_two_pow (n := 4)]; exact dg_xor t _ _
theorem dg_and : ∀ t a b, dg (a &&& b) t = dg a t &&& dg b t
  | 0, _, _ => Nat.and_mod_two_pow (n := 4)
  | t + 1, a, b => by rw [dg, show (a &&& b) / 16 = _ from Nat.and_div_two_pow (n := 4)]; exact dg_and t _ _
theorem holes {x} (hx : ∀ t, dg x t ≤ 1) : ∀ n y, n < 16 → y < 16 ^ n → (∀ t, dg y t ≤ 1) →
    ∀ t, dg (x * y) t ≤ n ∧ dg (C x y) t = dg (x * y) t % 2
  | 0, y, _, l, _, t => by rw [show y = 0 by omega, C0]; simp [dg0]
  | n + 1, y, k, l, hy, t => by
    have ih := holes hx n (y / 16) (by omega) (by omega) fun t => hy (t + 1)
    have s : ∀ t, dg (x * (y / 16) * 16) t ≤ n ∧ dg (C x (y / 16) <<< 4) t = dg (x * (y / 16) * 16) t % 2 := fun t => by
      rw [Nat.shiftLeft_eq]
      cases t with
      | zero => simp [dg]
      | succ t => simpa [dg] using ih t
    have : y % 16 ≤ 1 := hy 0
    have := s t
    rcases (by omega : y = y / 16 * 16 ∨ y = y / 16 * 16 + 1) with e | e
    · rw [e, ← Nat.mul_assoc, ← Nat.shiftLeft_eq (y / 16) 4, C_sr]; omega
    · have e' : y = (y / 16) <<< 4 ^^^ 1 := by
        have a : ((y / 16) <<< 4 ^^^ 1) / 16 = _ := Nat.xor_div_two_pow (n := 4)
        have b : ((y / 16) <<< 4 ^^^ 1) % 16 = _ := Nat.xor_mod_two_pow (n := 4)
        rw [Nat.shiftLeft_eq] at *
        rw [Nat.mul_mod_left] at b; rw [Nat.mul_div_cancel _ (by decide)] at a
        simp only [Nat.reducePow, Nat.reduceDiv, Nat.reduceMod, Nat.xor_zero, Nat.zero_xor] at *; omega
      have a := dg_add t (x * (y / 16) * 16) x fun t => by have := s t; have := hx t; omega
      rw [show x * y = x * (y / 16) * 16 + x by rw [Nat.mul_assoc, ← Nat.mul_succ]; congr 1, a, congrArg (C x) e', C_xr, C_sr, C1, dg_xor, this.2]
      have := hx t
      refine ⟨by omega, ?_⟩
      generalize dg (x * (y / 16) * 16) t = u; generalize dg x t = v at *
      rcases Nat.mod_two_eq_zero_or_one u with p | p <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rw [p] <;> simp <;> omega
theorem sparse (a t) : dg (a &&& 0x11111111) t ≤ 1 := by
  rw [dg_and]; refine Nat.le_trans Nat.and_le_right ?_
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | t <;> simp [dg, dg0]
/-- masks for the carry-less product by masked integer products (the method of T. Pornin's constant-time GHASH in BearSSL) -/
@[inline] def sp (x : UInt64) : UInt64 := x &&& 0x11111111
@[inline] def ms (x : UInt64) : UInt64 := x &&& 0x1111111111111111
theorem sp_lt (x) : (sp x).toNat < 2 ^ 29 := Nat.and_lt_two_pow _ (by decide)
theorem ms_mul (a b) : (ms (sp a * sp b)).toNat = C (sp a).toNat (sp b).toNat := by
  have x := sp_lt a; have y := sp_lt b
  have z := C_lt x _ _ y
  have m : (sp a).toNat * (sp b).toNat < 2 ^ 29 * 2 ^ 29 := Nat.mul_lt_mul'' x y
  refine dg_ext 16 _ _ (UInt64.toNat_lt _) (by omega) fun t l => ?_
  rw [(holes (x := (sp a).toNat) (sparse a.toNat) 8 (sp b).toNat (by decide) (by omega) (sparse b.toNat) t).2, ms, UInt64.toNat_and, dg_and, UInt64.toNat_mul,
    Nat.mod_eq_of_lt (by omega), (by decide : ∀ t < 16, dg (0x1111111111111111 : UInt64).toNat t = 1) t l, Nat.and_one_is_mod]
theorem ms_xor (a b) : ms (a ^^^ b) = ms a ^^^ ms b := UInt64.toNat_inj.mp (Nat.and_xor_distrib_right ..)
theorem split4 (x : UInt64) (h : x.toNat < 2 ^ 32) :
    x.toNat = (sp x).toNat ^^^ (sp (x >>> 1)).toNat <<< 1 ^^^ (sp (x >>> 2)).toNat <<< 2 ^^^ (sp (x >>> 3)).toNat <<< 3 := by
  have k : ∀ i m, (x.toNat >>> i &&& m) <<< i = x.toNat &&& m <<< i := fun i m => Nat.eq_of_testBit_eq fun j => by
    by_cases l : i ≤ j <;> simp [l]
  simp only [sp, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, k, ← Nat.and_xor_distrib_left]
  exact ((Nat.and_two_pow_sub_one_eq_mod _ 32).trans (Nat.mod_eq_of_lt h)).symm
@[inline] def c32 (x y : UInt64) : UInt64 :=
  let x0 := sp x; let x1 := sp (x >>> 1); let x2 := sp (x >>> 2); let x3 := sp (x >>> 3)
  let y0 := sp y; let y1 := sp (y >>> 1); let y2 := sp (y >>> 2); let y3 := sp (y >>> 3)
  ms (x0 * y0) ^^^ ms (x0 * y1 ^^^ x1 * y0) <<< 1 ^^^ ms (x0 * y2 ^^^ x1 * y1 ^^^ x2 * y0) <<< 2 ^^^
    ms (x0 * y3 ^^^ x1 * y2 ^^^ x2 * y1 ^^^ x3 * y0) <<< 3 ^^^ ms (x1 * y3 ^^^ x2 * y2 ^^^ x3 * y1) <<< 4 ^^^
    ms (x2 * y3 ^^^ x3 * y2) <<< 5 ^^^ ms (x3 * y3) <<< 6
theorem c32_eq {x y : UInt64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) : (c32 x y).toNat = C x.toNat y.toNat := by
  have k : ∀ a b, ∀ i ≤ 6, C (sp a).toNat (sp b).toNat <<< i % 2 ^ 64 = C (sp a).toNat (sp b).toNat <<< i := fun a b i l =>
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (shl_lt i (C_lt (sp_lt a) _ _ (sp_lt b))) (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [split4 x hx, split4 y hy]
  simp only [c32, ms_xor, UInt64.toNat_xor, UInt64.toNat_shiftLeft, ms_mul, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_xor_distrib,
    Nat.xor_mod_two_pow, k, Nat.reduceLeDiff, Nat.le_refl, C_xl, C_xr, C_sl, C_sr, ← Nat.shiftLeft_add, Nat.reduceAdd]
  ac_rfl
theorem shl (w k : UInt64) (h : 0 < k.toNat ∧ k.toNat < 64) : w.toNat <<< k.toNat = (w <<< k).toNat ^^^ (w >>> (64 - k)).toNat <<< 64 := by
  have : (64 - k).toNat % 64 = 64 - k.toNat := by rw [UInt64.toNat_sub]; simp only [UInt64.reduceToNat]; omega
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, this, Nat.mod_eq_of_lt h.2]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft (_ >>> _), Nat.testBit_shiftRight]
  by_cases l : i < 64
  · simp [l, show ¬ 64 ≤ i by omega]
  · simp [l, show 64 ≤ i by omega, show k.toNat ≤ i by omega, show 64 - k.toNat + (i - 64) = i - k.toNat by omega]
def N (a : F) : Nat := a.lo.toNat ^^^ a.hi.toNat <<< 64
@[inline] def c64 (x y : UInt64) : F :=
  let x0 := x &&& 0xFFFFFFFF; let x1 := x >>> 32; let y0 := y &&& 0xFFFFFFFF; let y1 := y >>> 32
  let a := c32 x0 y0; let b := c32 x1 y1; let m := c32 (x0 ^^^ x1) (y0 ^^^ y1) ^^^ a ^^^ b
  ⟨a ^^^ m <<< 32, b ^^^ m >>> 32⟩
theorem split2 (x : UInt64) : x.toNat = (x &&& 0xFFFFFFFF).toNat ^^^ (x >>> 32).toNat <<< 32 ∧ (x &&& 0xFFFFFFFF).toNat < 2 ^ 32 ∧
    (x >>> 32).toNat < 2 ^ 32 := by
  have := x.toNat_lt
  rw [UInt64.toNat_and, show x.toNat &&& UInt64.toNat 4294967295 = _ from Nat.and_two_pow_sub_one_eq_mod _ 32, UInt64.toNat_shiftRight]
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, by omega, by simp [Nat.shiftRight_eq_div_pow]; omega⟩
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  by_cases l : i < 32
  · simp [l, show ¬ 32 ≤ i by omega]
  · simp [l, show 32 ≤ i by omega]
theorem kara (x0 x1 y0 y1 k) : C (x0 ^^^ x1 <<< k) (y0 ^^^ y1 <<< k) =
    C x0 y0 ^^^ (C (x0 ^^^ x1) (y0 ^^^ y1) ^^^ C x0 y0 ^^^ C x1 y1) <<< k ^^^ C x1 y1 <<< (k + k) := by
  simp only [C_xl, C_xr, C_sl, C_sr]; xors
theorem c64_eq (x y) : N (c64 x y) = C x.toNat y.toNat := by
  obtain ⟨a, a0, a1⟩ := split2 x; obtain ⟨b, b0, b1⟩ := split2 y
  rw [a, b, kara, ← UInt64.toNat_xor, ← UInt64.toNat_xor, ← c32_eq a0 b0, ← c32_eq a1 b1,
    ← c32_eq (x := _ ^^^ _) (y := _ ^^^ _) (Nat.xor_lt_two_pow a0 a1) (Nat.xor_lt_two_pow b0 b1), ← UInt64.toNat_xor, ← UInt64.toNat_xor,
    show _ <<< 32 = _ from shl _ 32 (by decide), N, c64]
  generalize c32 (_ ^^^ _) _ ^^^ _ ^^^ _ = m
  simp only [UInt64.toNat_xor, UInt64.reduceSub]; xors
def f : Nat := 1 <<< 128 ^^^ 1 <<< 7 ^^^ 1 <<< 2 ^^^ 1 <<< 1 ^^^ 1
@[inline] def r0 (w : UInt64) : UInt64 := w ^^^ w <<< 1 ^^^ w <<< 2 ^^^ w <<< 7
@[inline] def r1 (w : UInt64) : UInt64 := w >>> 63 ^^^ w >>> 62 ^^^ w >>> 57
theorem Cf (w : UInt64) : C f w.toNat = w.toNat <<< 128 ^^^ (r0 w).toNat ^^^ (r1 w).toNat <<< 64 := by
  simp only [f, C_xl, C_sl, C1', r0, r1, UInt64.toNat_xor]
  rw [show w.toNat <<< 7 = _ from shl w 7 (by decide), show w.toNat <<< 2 = _ from shl w 2 (by decide), show w.toNat <<< 1 = _ from shl w 1 (by decide)]
  simp only [UInt64.reduceSub]; xors
def mulK (a b : F) : F :=
  let l := c64 a.lo b.lo; let h := c64 a.hi b.hi; let m := c64 (a.lo ^^^ a.hi) (b.lo ^^^ b.hi)
  let w := h.lo ^^^ m.hi ^^^ l.hi ^^^ h.hi ^^^ r1 h.hi
  ⟨l.lo ^^^ r0 w, l.hi ^^^ m.lo ^^^ l.lo ^^^ h.lo ^^^ r0 h.hi ^^^ r1 w⟩
theorem mulK_eq (a b) : ∃ q, C (N a) (N b) = N (mulK a b) ^^^ C f q := by
  rw [N, N, kara, ← UInt64.toNat_xor, ← UInt64.toNat_xor, ← c64_eq, ← c64_eq, ← c64_eq, mulK]
  generalize c64 a.lo b.lo = l, c64 a.hi b.hi = h, c64 (_ ^^^ _) _ = m
  refine ⟨h.hi.toNat <<< 64 ^^^ (h.lo ^^^ m.hi ^^^ l.hi ^^^ h.hi ^^^ r1 h.hi).toNat, ?_⟩
  rw [C_xr, C_sr, Cf, Cf]
  generalize r0 (_ ^^^ _) = u, r1 (_ ^^^ _) = v
  simp only [N, UInt64.toNat_xor, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd]
  generalize h.hi.toNat <<< 192 = a0, h.hi.toNat <<< 128 = a1, h.lo.toNat <<< 128 = a2, m.hi.toNat <<< 128 = a3, l.hi.toNat <<< 128 = a4,
    (r1 h.hi).toNat <<< 128 = a5, h.lo.toNat <<< 64 = a6, m.lo.toNat <<< 64 = a7, l.hi.toNat <<< 64 = a8,
    (r0 h.hi).toNat <<< 64 = b0, v.toNat <<< 64 = b1, u.toNat = b2, l.lo.toNat = b3
  refine (xc (b2 ^^^ b0 ^^^ b1 ^^^ a5) _).symm.trans ?_
  generalize b3 <<< 64 = c
  ac_rfl
theorem N_bit (a : F) (i) : (N a).testBit i = a.bit i := by
  unfold N F.bit ubit
  by_cases l : i < 64
  · simp [l, show ¬ 64 ≤ i by omega]
  · simp [l, show 64 ≤ i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.lo.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ i)))]
theorem N_lt (a : F) : N a < 2 ^ 128 := Nat.xor_lt_two_pow (Nat.lt_trans a.lo.toNat_lt (by decide)) (shl_lt 64 a.hi.toNat_lt)
theorem N_add (a b : F) : N (a + b) = N a ^^^ N b := by show N ⟨_, _⟩ = _; simp only [N, UInt64.toNat_xor]; xors
theorem N_inj {a b : F} (e : N a = N b) : a = b := by
  have k : ∀ a : F, N a % 2 ^ 64 = a.lo.toNat ∧ N a / 2 ^ 64 = a.hi.toNat := fun a => by
    rw [N, Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_eq_of_lt a.lo.toNat_lt, Nat.div_eq_of_lt a.lo.toNat_lt, Nat.shiftLeft_eq]; simp
  have x := k a; have y := k b
  cases a; cases b; rw [e] at x
  congr 1 <;> apply UInt64.toNat_inj.mp; exact x.1.symm.trans y.1; exact x.2.symm.trans y.2
theorem top (x : UInt64) : x >>> 63 = if ubit x 63 then 1 else 0 := by
  have := x.toNat_lt
  unfold ubit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp [← UInt64.toNat_inj, Nat.shiftRight_eq_div_pow] at * <;> omega
theorem N_mulX (a : F) : N a <<< 1 = N a.mulX ^^^ C f (if a.bit 127 then 1 else 0) := by
  rw [N, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm, Nat.shiftLeft_add, show a.lo.toNat <<< 1 = _ from shl _ 1 (by decide),
    show a.hi.toNat <<< 1 = _ from shl _ 1 (by decide), show a.hi >>> (64 - 1) = _ from top _, N, F.mulX, show ubit a.hi 63 = a.bit 127 from rfl]
  simp only [UInt64.toNat_xor, UInt64.reduceSub]
  cases a.bit 127
  · simp only [Bool.false_eq_true, if_false, C0, UInt64.toNat_zero]; xors
  · simp only [if_true, C1, show f = (135 : UInt64).toNat ^^^ (1 : UInt64).toNat <<< 128 from rfl]; xors
theorem mul_eq (a b) : ∃ q, C (N a) (N b) = N (F.mul a b) ^^^ C f q := by
  have : ∀ n s, s + n = 128 → ∃ q, C (N a) (N b >>> s) = N ((List.range' s n).foldr (fun i r => r.mulX + if b.bit i then a else 0) 0) ^^^ C f q := fun n => by
    induction n with
    | zero => exact fun s e => ⟨0, by rw [Nat.shiftRight_eq_div_pow, show s = 128 from e, Nat.div_eq_of_lt (N_lt b), C0, C0]; exact (by decide : 0 = N 0 ^^^ 0)⟩
    | succ n ih =>
      intro s e
      obtain ⟨q, h⟩ := ih (s + 1) (by omega)
      rw [Ce, ← Nat.shiftRight_succ, h, List.range'_succ, List.foldr_cons, Nat.shiftLeft_xor_distrib, N_mulX, N_add, ← C_sr, ← N_bit b s,
        Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      generalize List.foldr _ _ _ = r
      refine ⟨(if r.bit 127 then 1 else 0) ^^^ q <<< 1, ?_⟩
      rw [C_xr]
      by_cases p : N b / 2 ^ s % 2 = 1 <;> simp only [p, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, show N 0 = 0 from rfl] <;>
        simp only [Nat.xor_assoc, Nat.xor_comm, xl]
  rw [F.mul, List.range_eq_range']; exact this 128 0 rfl
theorem Cf_ge (q) : q ≠ 0 → 2 ^ 128 ≤ C f q := by
  induction q using ind with
  | h0 => exact fun h => absurd rfl h
  | h q ih =>
    intro h
    by_cases e : q / 2 = 0
    · rw [show q = 1 by omega, C1]; decide
    · have a := ih e
      refine Nat.le_of_not_lt fun l => ?_
      have b : (if q % 2 = 1 then f else 0) < 2 ^ 129 := by split <;> decide
      have := Nat.xor_lt_two_pow (n := 129) (x := C f q) (by omega) b
      rw [Ce, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.shiftLeft_eq] at this
      omega
theorem mul_mulK (a b) : F.mul a b = mulK a b := by
  obtain ⟨p, x⟩ := mul_eq a b; obtain ⟨q, y⟩ := mulK_eq a b
  have e : C f (p ^^^ q) = N (F.mul a b) ^^^ N (mulK a b) := by
    rw [C_xr, ← xc (N (F.mul a b)) (C f p), ← x, y]; xors
  have l := Nat.xor_lt_two_pow (N_lt (F.mul a b)) (N_lt (mulK a b))
  by_cases z : p ^^^ q = 0
  · rw [z, C0] at e; exact N_inj (by rw [← xc (N (F.mul a b)) (N (mulK a b)), ← e, Nat.xor_zero])
  · have := Cf_ge _ z; omega
end ByteValidator.HoleProducts
