import LinkProofs.HeaderObjects
import LinkProofs.FundArithmetic
import LinkTest.SignerRows
/-! Arithmetic and counting for the signer's rows. -/
namespace PrimeDesign.CircuitLink.HashSigner
variable {X : Ctx} {y : Tab}
theorem mulX_nat {a : K} (h : a.toNat < 2 ^ 63) : (F64.mulX a).toNat = a.toNat * 2 := by
  rw [F64.toNat_mulX, F64.xN, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; simp
theorem kmul_pow (a : K) : ∀ (d : Nat) (p : K), p.toNat = 2 ^ d → a.toNat * 2 ^ d < 2 ^ 64 → (kmul a p).toNat = a.toNat * 2 ^ d
  | 0, p, h, _ => by rw [show p = 1 from BitVec.eq_of_toNat_eq h, kmul_one]; simp
  | d + 1, p, h, h2 => by
    have := p.isLt
    rw [Nat.pow_succ] at h h2
    have t : (BitVec.ofNat 64 (2 ^ d)).toNat = 2 ^ d := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e : p = F64.mulX (.ofNat 64 (2 ^ d)) := BitVec.eq_of_toNat_eq (by rw [mulX_nat (by omega), t, h])
    rw [← Nat.mul_assoc] at h2
    have ih := kmul_pow a d _ t (by omega)
    have k : kmul a p = F64.mulX (kmul a (.ofNat 64 (2 ^ d))) := F64.ev_inj (by
      rw [e]; show F64.ev _ (F64.mul _ _) = F64.ev _ (F64.mulX (F64.mul _ _))
      rw [F64.ev_mulX F64.root_eq, F64.ev_mul F64.root_eq, F64.ev_mul F64.root_eq, F64.ev_mulX F64.root_eq]; ring)
    rw [k, mulX_nat (by omega), ih, Nat.pow_succ, Nat.mul_assoc]
theorem pow_nat {n : Nat} (h : n < 64) : (BitVec.ofNat 64 (2 ^ n)).toNat = 2 ^ n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
theorem xor_add {a b n : Nat} (h : a < 2 ^ n) : a ^^^ 2 ^ n * b = a + 2 ^ n * b := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_xor, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h, ← Nat.add_zero (2 ^ n * b), Nat.testBit_two_pow_mul_add _ (Nat.two_pow_pos n)]
  split
  · simp
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
theorem dig_xor {a b : Form} {n} (hn : n < 64) (h : 2 ^ n * nt y b < 2 ^ 64) : nt y (dig a n b) = nt y a ^^^ 2 ^ n * nt y b := by
  rw [nt, dig, ev_add, ev_scl, BitVec.toNat_xor, kmul_comm, kmul_pow _ n _ (pow_nat hn) (by rwa [Nat.mul_comm]), Nat.mul_comm]
theorem nt_dig {a b : Form} {n} (hn : n < 64) (ha : nt y a < 2 ^ n) (h : 2 ^ n * nt y b < 2 ^ 64) : nt y (dig a n b) = nt y a + 2 ^ n * nt y b := by rw [dig_xor hn h, xor_add ha]
theorem nt_kn (o : X.Ok y) {n} (h : n < 2 ^ 64) : nt y (kn X n) = n := by rw [nt, kn, ev_k o, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
theorem nt_nil : nt y [] = 0 := by rw [nt, ev_nil]; rfl
theorem ev_nt (a : Form) : ev y a = .ofNat 64 (nt y a) := by rw [nt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem ev_adF (o : X.Ok y) {t l r} (h : t + 16 * l < 2 ^ 14) (hr : nt y r < 2 ^ 20) : ev y (adF X t l r) = ad t l (nt y r) := by
  rw [ev_nt, adF, nt_dig (by decide) (by rw [nt_kn o (by omega)]; exact h) (by omega), nt_kn o (by omega)]; rfl
theorem quoG_ok (o : X.Ok y) {x a n} : Sp (quoG X x a n) fun b => ev y x = ev y (dig a n b) := (eq1_ok o).bind fun _ e => .pure e
theorem quo_eq {x a u : Form} {w hi} (hw : w < 64) (e2 : ev y x = ev y (dig a w u)) (h1 : nt y x ^^^ nt y a = 2 ^ w * hi) : nt y u = hi := by
  have b : 2 ^ w * hi < 2 ^ 64 := h1 ▸ Nat.xor_lt_two_pow (ev y x).isLt (ev y a).isLt
  have p := Nat.two_pow_pos w
  have b' : hi < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ p) b
  have t : (BitVec.ofNat 64 hi).toNat = hi := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b']
  have e : kmul (.ofNat 64 (2 ^ w)) (.ofNat 64 hi) = ev y x ^^^ ev y a := BitVec.eq_of_toNat_eq (by
    rw [kmul_comm, kmul_pow _ w _ (pow_nat hw) (by rwa [t, Nat.mul_comm]), t, BitVec.toNat_xor, Nat.mul_comm, ← h1])
  rw [e2, dig, ev_add, ev_scl, BitVec.xor_comm, ← BitVec.xor_assoc, xs, zx] at e
  have : ev y u = .ofNat 64 hi := xeq ((kmul_eq_zero (by rw [kmul_xor, e, xs])).resolve_left fun z => by have := pow_nat hw; rw [z] at this; exact absurd this (Nat.ne_of_lt p))
  rw [nt, this, t]
theorem ctrG_ok (o : X.Ok y) {w s l} (h : s + 16 * l < 2 ^ 32) : Sp (ctrG X w (s + 16 * l)) fun _ => ∃ n, ev y w = ctr s l n :=
  (band_ok o).bind fun _ e1 => (eq1_ok o).mono fun _ e2 => ⟨(ev y w).extractLsb' 32 32, BitVec.eq_of_toNat_eq (by
    have e := congrArg BitVec.toNat (e1.symm.trans e2)
    have := (ev y w).isLt
    rw [ev_k o, BitVec.toNat_and, show (0xffffffff : K).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, ← nt, ← nt, nt_kn o (by omega)] at e
    rw [ctr, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; unfold nt at e; omega)⟩
/-- x has n digits of w bits, each at most m, with sum s. -/
inductive Dg (w m : Nat) : Nat → Nat → Nat → Prop
  | nil : Dg w m 0 0 0
  | cons {n s x d} : d ≤ m → Dg w m n s x → Dg w m (n + 1) (d + s) (d + 2 ^ w * x)
def msk (w : Nat) : Nat → Nat | 0 => 0 | n + 1 => 2 ^ w - 1 + 2 ^ w * (0 + 2 ^ w * msk w n)
theorem and_dig {w a b x u : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : (a + 2 ^ w * x) &&& (b + 2 ^ w * u) = (a &&& b) + 2 ^ w * (x &&& u) := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_and, Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a &&& b), Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.lt_of_le_of_lt Nat.and_le_left ha)]
  split <;> rw [Nat.testBit_and]
theorem xor_dig {w a b x u : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : (a + 2 ^ w * x) ^^^ (b + 2 ^ w * u) = (a ^^^ b) + 2 ^ w * (x ^^^ u) := Nat.eq_of_testBit_eq fun i => by
  rw [Nat.testBit_xor, Nat.add_comm a, Nat.add_comm b, Nat.add_comm (a ^^^ b), Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hb)]
  split <;> rw [Nat.testBit_xor]
theorem Dg.fold {w m} (hm : m < 2 ^ w) : ∀ {n s x}, Dg w m (2 * n) s x → ∃ hi, x ^^^ (x &&& msk w n) = 2 ^ w * hi ∧ (x &&& msk w n) + hi ≤ x ∧ Dg (2 * w) (2 * m) n s ((x &&& msk w n) + hi)
  | 0, _, _, h => by cases h; rw [Nat.zero_and]; exact ⟨0, by simp, Nat.le_refl _, .nil⟩
  | n + 1, _, _, h => by
    cases h with | @cons _ _ _ a ha h =>
    cases h with | @cons _ s x b hb h =>
    obtain ⟨hi, h1, h2, h3⟩ := h.fold hm
    have p := Nat.two_pow_pos w
    have a' : a < 2 ^ w := by omega
    have b' : b < 2 ^ w := by omega
    rw [msk, and_dig a' (by omega), and_dig b' p, Nat.and_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt a', xor_dig a' a', xor_dig b' p, Nat.xor_self, Nat.xor_zero, h1]
    have k := Dg.cons (show a + b ≤ 2 * m by omega) h3
    rw [Nat.two_mul w, Nat.pow_add, ← Nat.two_mul w] at k
    generalize x &&& msk w n = lo at *; generalize 2 ^ w = B at *
    refine ⟨b + B * (B * hi), Nat.zero_add _, ?_, ?_⟩
    · have := Nat.mul_le_mul_left (B * B) h2; have := Nat.mul_le_mul_right b p; nlinarith
    · rw [← Nat.add_assoc, show a + B * (0 + B * lo) + (b + B * (B * hi)) = a + b + B * B * (lo + hi) by ring]; exact k
theorem Dg.add {w m m' e} : ∀ {n s t x u}, Dg w m n s x → Dg w m' n t u → Dg w (m + e * m') n (s + e * t) (x + e * u)
  | _, _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, _, .cons (d := a) (s := s) (x := x) h1 h2, .cons (d := b) (s := t) (x := u) h3 h4 => by
    rw [show a + s + e * (b + t) = a + e * b + (s + e * t) by ring, show a + 2 ^ w * x + e * (b + 2 ^ w * u) = a + e * b + 2 ^ w * (x + e * u) by ring]
    exact .cons (Nat.add_le_add h1 (Nat.mul_le_mul_left e h3)) (h2.add h4)
theorem Dg.lt {w m} (hm : m < 2 ^ w) {n s x} (h : Dg w m n s x) : x < (2 ^ w) ^ n := by
  induction h with
  | nil => simp
  | cons a _ ih => rw [Nat.pow_succ]; generalize 2 ^ w = B at *; nlinarith
def pop (n x : Nat) : Nat := ((List.range n).map fun i => (x.testBit i).toNat).sum
theorem Dg.bits : ∀ n x, x < 2 ^ n → Dg 1 1 n (pop n x) x
  | 0, x, h => by obtain rfl : x = 0 := by omega
                  exact .nil
  | n + 1, x, h => by
    have := Dg.cons (show x % 2 ≤ 1 by omega) (Dg.bits n (x / 2) (by rw [Nat.pow_succ] at h; omega))
    rw [show x % 2 + 2 ^ 1 * (x / 2) = x by omega] at this
    rw [pop, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, Nat.toNat_testBit]
    simpa [pop, Function.comp_def, Nat.testBit_succ] using this
theorem foldG_ok (o : X.Ok y) {x M w m n s} (h : Dg w m (2 * n) s (nt y x)) (hM : M.toNat = msk w n ∧ m < 2 ^ w ∧ w < 64 := by decide) :
    Sp (foldG X x M w) fun r => Dg (2 * w) (2 * m) n s (nt y r) := (band_ok o).bind fun lo e1 => (quoG_ok o).bind fun u e2 => (plus_ok o).mono fun r e3 => by
  obtain ⟨hi, h1, h2, h3⟩ := h.fold hM.2.1
  have l : nt y lo = nt y x &&& msk w n := by rw [nt, e1, ev_k o, BitVec.toNat_and, hM.1]
  have t := quo_eq hM.2.2 e2 (l ▸ h1)
  have x64 := (ev y x).isLt
  rw [show nt y r = nt y lo + nt y u from add_nat e3 (by show nt y lo + nt y u < _; unfold nt at *; omega), l, t]; exact h3
theorem nibG_ok (o : X.Ok y) {x} : Sp (nibG X x) fun r => Dg 4 4 16 (pop 64 (nt y x)) (nt y r) :=
  (foldG_ok o (n := 32) (.bits 64 _ (ev y x).isLt)).bind fun _ h => foldG_ok o (n := 16) h
theorem sumG_ok (o : X.Ok y) {a b e} : Sp (sumG X a b e) fun _ => pop 64 (nt y a) + 2 * pop 64 (nt y b) + pop 64 (nt y e) = 84 :=
  (nibG_ok o).bind fun a ha => (nibG_ok o).bind fun b hb => (plus_ok o).bind fun t e => by
    have k := ha.add (e := 2) hb
    have l : nt y a + 2 * nt y b < 2 ^ 64 := k.lt (by decide)
    have m := kmul_pow (ev y b) 1 2 rfl (by show nt y b * 2 < _; omega)
    rw [ev_scl, kmul_comm] at e
    rw [show nt y a + 2 * nt y b = nt y t from by rw [nt, nt, nt, add_nat e (by rw [m]; show nt y a + nt y b * 2 < _; omega), m]; omega] at k
    refine (foldG_ok o (n := 8) k).bind fun u hu => (nibG_ok o).bind fun _ h => (foldG_ok o (n := 8) h).bind fun v hv => (plus_ok o).bind fun t e => ?_
    have k := hu.add (e := 1) hv
    have l : nt y u + 1 * nt y v < 2 ^ 64 := k.lt (by decide)
    rw [Nat.one_mul] at l
    rw [Nat.one_mul, Nat.one_mul, Nat.one_mul, ← show nt y t = _ from add_nat e l] at k
    refine (foldG_ok o (n := 4) k).bind fun _ h => (foldG_ok o (n := 2) h).bind fun _ h => (foldG_ok o (n := 1) h).bind fun r h => (eq1_ok o).mono fun _ e => ?_
    rw [show nt y r = 84 by rw [nt, e, ev_k o]; rfl] at h
    have : ∀ {w m s x}, Dg w m 1 s x → s = x := fun h => by cases h with | cons _ h => cases h; rfl
    exact this h
theorem pop_add {n m a b} (h : a < 2 ^ n) : pop (n + m) (a + 2 ^ n * b) = pop n a + pop m b := by
  rw [pop, List.range_add, List.map_append, List.sum_append, List.map_map, Nat.add_comm a]
  congr 2 <;> refine List.map_congr_left fun i hi => ?_
  · rw [Nat.testBit_two_pow_mul_add _ h, if_pos (List.mem_range.mp hi)]
  · rw [Function.comp, Nat.testBit_two_pow_mul_add _ h, if_neg (by omega), Nat.add_sub_cancel_left]
theorem pop_le {n a} (m) (h : a < 2 ^ n) : pop (n + m) a = pop n a := by simpa [pop] using pop_add (m := m) (b := 0) h
/-- All 77 digits, where x and z hold the low and high bits from digit 64 on. -/
def full (v : Val) (x z i : Nat) : Nat := if i < 64 then digit v i else (x.testBit (i - 64)).toNat + 2 * (z.testBit (i - 64)).toNat
theorem sum_two (f g : Nat → Nat) (l : List Nat) : (l.map fun i => f i + 2 * g i).sum = (l.map f).sum + 2 * (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
theorem full_le (v x z i) : full v x z i ≤ 3 := by
  have := fun b : Bool => b.toNat_le
  unfold full digit; (repeat' split) <;> exact Nat.add_le_add (this _) (Nat.mul_le_mul_left 2 (this _))
theorem slack {v : Val} {x z s t : Nat} (hs : s < 2) (ht : t < 2) (hx : x = v.2.2.toNat % 2 ^ 12 + 2 ^ 12 * s) (hz : z = v.2.2.toNat / 2 ^ 12 % 2 ^ 12 + 2 ^ 12 * t)
    (h : pop 64 v.1.toNat + 2 * pop 64 v.2.1.toNat + pop 64 (x + 2 ^ 16 * (z + 2 ^ 16 * z)) = 84) : let d := (List.range 76).map (digit v)
    ((List.range 77).map (full v x z)).sum = 84 ∧ (List.range 77).map (full v x z) = d ++ [84 - d.sum] ∧ 81 ≤ d.sum ∧ d.sum ≤ 84 := by
  intro d
  have x13 : x < 2 ^ 13 := by omega
  have z13 : z < 2 ^ 13 := by omega
  rw [pop_add (n := 16) (m := 48) (by omega), pop_add (n := 16) (m := 32) (by omega), pop_le (n := 13) 3 x13, pop_le (n := 13) 3 z13, pop_le (n := 13) 19 z13] at h
  have a : ((List.range 77).map (full v x z)).sum = 84 := by
    rw [List.range_add (n := 64) (m := 13), List.map_append, List.sum_append, List.map_map,
      List.map_congr_left (g := fun i => (v.1.toNat.testBit i).toNat + 2 * (v.2.1.toNat.testBit i).toNat) fun i m => by
        have := List.mem_range.mp m; rw [full, digit, if_pos this, if_pos this]; rfl,
      List.map_congr_left (l := List.range 13) (g := fun i => (x.testBit i).toNat + 2 * (z.testBit i).toNat) fun i _ => by
        rw [Function.comp, full, if_neg (by omega), Nat.add_sub_cancel_left], sum_two, sum_two]
    unfold pop at h; omega
  have b : (List.range 77).map (full v x z) = d ++ [full v x z 76] := by
    rw [List.range_succ, List.map_append]; refine congrArg (· ++ _) (List.map_congr_left fun i m => ?_)
    have := List.mem_range.mp m
    rw [full]; split
    · rfl
    · rw [digit, if_neg ‹_›, hx, hz, Nat.add_comm (_ % _), Nat.add_comm (_ % _), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)),
        Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by decide)), if_pos (by omega), if_pos (by omega), Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow, decide_eq_true (by omega), Nat.add_comm 12]; rfl
  have c := full_le v x z 76
  have e := a
  rw [b, List.sum_append, List.sum_singleton] at e
  exact ⟨a, by rw [b, show 84 - d.sum = full v x z 76 by omega], by omega, by omega⟩
def mux (b x z : K) : K := x ^^^ kmul b (x ^^^ z)
theorem mux_bit {b : K} (h : Bit b) (f : Nat → K) (i n : Nat) : mux b (f i) (f (i + n)) = f (i + n * b.toNat) := by
  rcases h with rfl | rfl
  · rw [mux, zero_kmul, xz]; rfl
  · rw [mux, one_kmul, ← BitVec.xor_assoc, xs, zx]; exact congrArg f (by simp)
theorem mob_id (a b c f0 f1 f2 f3 f4 f5 f6 f7 : K) : kmul a (f0 ^^^ f1) ^^^ (kmul b (f0 ^^^ f2) ^^^ (kmul (kmul a b) (f0 ^^^ f1 ^^^ (f2 ^^^ f3)) ^^^ (kmul c (f0 ^^^ f4) ^^^
    (kmul (kmul a c) (f0 ^^^ f1 ^^^ (f4 ^^^ f5)) ^^^ (kmul (kmul b c) (f0 ^^^ f2 ^^^ (f4 ^^^ f6)) ^^^
    (kmul (kmul b (kmul a c)) (f0 ^^^ f1 ^^^ (f2 ^^^ f3) ^^^ (f4 ^^^ f5 ^^^ (f6 ^^^ f7))) ^^^ 0)))))) ^^^ f0 =
    mux c (mux b (mux a f0 f1) (mux a f2 f3)) (mux b (mux a f4 f5) (mux a f6 f7)) := by
  have k : ∀ x z, kmul b (kmul a x) = kmul a (kmul b x) ∧ kmul c (kmul z x) = kmul z (kmul c x) := fun x z =>
    ⟨by rw [← kmul_assoc, kmul_comm b a, kmul_assoc], by rw [← kmul_assoc, kmul_comm c z, kmul_assoc]⟩
  simp only [mux, kmul_xor, kmul_assoc, (k _ 0).1, (k _ a).2, (k _ b).2, xz]; ac_rfl
/-- The counting step: a list as long as a set that it covers has no repeats. -/
theorem cover {d : Nat → Nat} {T : List (Nat × Nat)} (h1 : ((List.range 77).map d).sum = T.length) (h2 : ∀ i < 77, ∀ p < d i, (i, p) ∈ T) : T.Nodup := by
  have n : ((List.range 77).flatMap fun i => (List.range (d i)).map (i, ·)).Nodup := List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map fun _ _ e => (Prod.mk.inj e).2,
    List.nodup_range.imp fun e _ a b => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp a; obtain ⟨_, _, q⟩ := List.mem_map.mp b; exact e (Prod.mk.inj q).1.symm⟩
  refine ((List.subperm_of_subset n fun x m => ?_).perm_of_length_le (by simp [List.length_flatMap, ← h1])).nodup_iff.mp n
  obtain ⟨i, a, m⟩ := List.mem_flatMap.mp m
  obtain ⟨p, b, rfl⟩ := List.mem_map.mp m
  exact h2 i (List.mem_range.mp a) p (List.mem_range.mp b)
/-- A chain row: chain, step, value in, value out. Each ends its chain or feeds the next row. -/
structure Rv where (i p : Nat) (v o : Val)
def Lk (e : Nat → Val) (L : List Rv) : Prop := ∀ (j : Nat) x, L[j]? = some x → x.p ≤ 2 ∧
  (x.p = 0 ∧ x.o = e x.i ∨ ∃ s, L[j + 1]? = some s ∧ x.p ≠ 0 ∧ (x.p = 1 → s.p ≠ 2) ∧ s.i = x.i ∧ x.o = s.v)
def tg (x : Rv) : Nat × Nat := (x.i, x.p)
theorem Lk.ends {e L} (h : Lk e L) (n : (L.map tg).Nodup) (cl : ∀ i, (i, 2) ∈ L.map tg → (i, 1) ∈ L.map tg) {G : Nat → Nat → Val → Val} (g0 : ∀ i v, G i 0 v = v)
    (g1 : ∀ x ∈ L, G x.i (x.p + 1) x.v = G x.i x.p x.o) : ∀ x ∈ L, G x.i (x.p + 1) x.v = e x.i := by
  have inj : ∀ {j j' : Nat} {x x'}, L[j]? = some x → L[j']? = some x' → x.i = x'.i → x.p = x'.p → j = j' := fun a b c d =>
    (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp a).1) n).mp (by rw [List.getElem?_map, List.getElem?_map, a, b]; simp [tg, c, d])
  have one : ∀ {j : Nat} {x}, L[j]? = some x → x.p = 1 → ∃ s, L[j + 1]? = some s ∧ s.p = 0 ∧ s.i = x.i ∧ x.o = s.v := fun a p => by
    obtain ⟨_, ⟨z, _⟩ | ⟨s, b, _, c, d, f⟩⟩ := h _ _ a
    · omega
    · have := (h _ _ b).1; have := c p; have := inj a b d.symm; exact ⟨s, b, by omega, d, f⟩
  have k : ∀ p, ∀ (j : Nat) x, L[j]? = some x → x.p = p → G x.i (p + 1) x.v = e x.i := fun p => by
    induction p with
    | zero => intro j x a p; have := g1 x (List.mem_of_getElem? a); rw [p, g0] at this; exact this.trans ((h _ _ a).2.resolve_right fun ⟨_, _, z, _⟩ => z p).2
    | succ p ih =>
      intro j x a q
      obtain ⟨l, ⟨z, _⟩ | ⟨s, b, _, c, d, f⟩⟩ := h _ _ a
      · omega
      have := g1 x (List.mem_of_getElem? a)
      rw [q, f] at this; rw [this, ← d]
      refine ih _ s b ?_
      have := (h _ _ b).1; have := inj a b d.symm
      by_cases t : x.p = 1
      · have := c t; omega
      obtain ⟨x', m, w⟩ := List.mem_map.mp (cl x.i (List.mem_map.mpr ⟨x, List.mem_of_getElem? a, by rw [tg, show x.p = 2 by omega]⟩))
      obtain ⟨j', a'⟩ := List.getElem?_of_mem m
      obtain ⟨w1, w2⟩ := Prod.mk.inj w
      obtain ⟨s', b', z, d', _⟩ := one a' w2
      have r := inj b b' (by omega)
      by_cases u : s.p = 0
      · cases Nat.succ.inj (r (by omega)); rw [a] at a'; cases a'; omega
      · omega
  exact fun x m => let ⟨j, a⟩ := List.getElem?_of_mem m; k _ j x a rfl
/-- Parity of the rows against the digits gives a value for every chain. -/
theorem Lk.vals {e L} {d : Nat → Nat} (h : Lk e L) (h0 : ∀ x ∈ L, x.i < 77) (h1 : ((List.range 77).map d).sum = L.length) (h3 : ∀ i, d i ≤ 3)
    (h2 : ∀ i < 77, ∀ q < 3, q < d i ↔ (L.map tg).count (i, q) % 2 = 1) (i) : ∃ v, i < 77 → ∀ G : Nat → Nat → Val → Val, (∀ i v, G i 0 v = v) →
      (∀ x ∈ L, G x.i (x.p + 1) x.v = G x.i x.p x.o) → G i (d i) v = e i := by
  have m : ∀ i < 77, ∀ p < d i, (i, p) ∈ L.map tg := fun i a p b => List.count_pos_iff.mp (by have := h3 i; have := (h2 i a p (by omega)).mp b; omega)
  have n := cover (h1.trans (List.length_map tg).symm) m
  have b : ∀ {i p}, (i, p) ∈ L.map tg → i < 77 := fun w => by obtain ⟨x, a, w⟩ := List.mem_map.mp w; cases w; exact h0 x a
  by_cases z : i < 77 ∧ 0 < d i
  · obtain ⟨x, a, w⟩ := List.mem_map.mp (m i z.1 (d i - 1) (by omega))
    obtain ⟨rfl, w⟩ := Prod.mk.inj w
    refine ⟨x.v, fun _ G g0 g1 => ?_⟩
    rw [show d x.i = x.p + 1 by omega]
    exact h.ends n (fun i w => m i (b w) 1 (by have := (h2 i (b w) 2 (by decide)).mpr (by rw [List.count_eq_one_of_mem n w]); omega)) g0 g1 x a
  · exact ⟨e i, fun a G g0 _ => by rw [show d i = 0 by omega, g0]⟩
theorem triples : ∀ (n) (l : List K), l.length = 3 * n → ((List.range n).flatMap fun i => [l[3 * i]!, l[3 * i + 1]!, l[3 * i + 2]!]) = l
  | 0, [], _ => rfl
  | n + 1, a :: b :: c :: l, h => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    exact congrArg (a :: b :: c :: ·) (triples n l (by simp at h; omega))
theorem eights_flat {α} : ∀ n (l : List α), l.length ≤ n → (eights n l).flatten = l
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | n + 1, a :: l, h => by rw [eights, List.flatten_cons, eights_flat n _ (by simp at h ⊢; omega), List.take_append_drop]; simp
theorem ksum_rev : ∀ l, ksum y l.reverse = ksum y l
  | [] => rfl
  | p :: l => by rw [List.reverse_cons, ksum_app, ksum_rev l, ksum_cons, ksum_cons, BitVec.xor_comm]; exact congrArg (· ^^^ _) (xz _)
def nat (y : Tab) (l : List Form) (D : Nat) : Nat := l.foldr (nt y · + 256 * ·) D
theorem byt_ok : ∀ {l : List Form}, l.length ≤ 8 → (∀ j ∈ l, nt y j < 256) → nt y (byt l) < 256 ^ l.length ∧ ∀ D, nat y l D = nt y (byt l) + 256 ^ l.length * D
  | [], _, _ => by simp [byt, nat, nt_nil]
  | j :: l, h, b => by
    rw [List.length_cons] at h
    obtain ⟨h1, h2⟩ := byt_ok (l := l) (by omega) fun j m => b j (List.mem_cons_of_mem _ m)
    have := b j List.mem_cons_self
    have : 256 ^ l.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show nt y (byt (j :: l)) = nt y j + 2 ^ 8 * nt y (byt l) from nt_dig (by decide) (by omega) (show 2 ^ 8 * nt y (byt l) < _ by omega), List.length_cons, Nat.pow_succ]
    exact ⟨by omega, fun D => by rw [show nat y (j :: l) D = nt y j + 256 * nat y l D from rfl, h2]; ring⟩
end PrimeDesign.CircuitLink.HashSigner
