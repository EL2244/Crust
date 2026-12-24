import Acceptance.AcceptanceProofs.Read
import Validator.ValidatorProofs.Unif
/-! Block 0: from the defining facts and the witness to the tests; an input, the step of the seat. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
namespace ByteValidator
variable {ν : Row → ℕ → F2} {c : Cfg} {x : Stmt} {po : ℕ}
theorem sv {y s m} {a : Str} (h : fld y s m = val a % 2 ^ m) (l : 8 * a.length = m) : val a = fld y s m := by
  rw [h, ← l, ← p256, Nat.mod_eq_of_lt (val_lt a)]
theorem nv {y s m v} (h : fld y s m = v % 2 ^ m) (l : v < 2 ^ m) : fld y s m = v := h.trans (Nat.mod_eq_of_lt l)
theorem vb {y s k} {a : Str} (h : a = bs y s k) : val a = fld y s (8 * k) := (congrArg val h).trans (val_bs ..)
theorem port_t {y s} {q : Str} (a : le 64 (po / 2 ^ s) = q) (b : q = bs y 1088 64) : fld y 1088 512 = fld (tb po) s 512 :=
  (vb b).symm.trans (vb (a.symm.trans (le_bs ..)))
theorem hnum {l l'} (h : num' ν l = num' ν l') : Holds ν (64, l ++ l') := fun j g => by
  rw [List.map_append, List.sum_append]; exact CharTwo.add_eq_zero.mpr (by simpa using fld_bit h g)
theorem step_back {Z D X X' : ℕ → F2} {f s : F2} {on : Bool} {ps} (A : And8 Z) (z0 : ∀ j < 32, Z (0 + j) = f) (z1 : ∀ j < 16, Z (512 + j) = X' (320 + j))
    (z3 : ∀ j < 16, Z (64 + j) = D (512 + j)) (z4 : ∀ j < 16, Z (80 + j) = D (512 + j)) (z6 : ∀ j < 16, Z (576 + j) = ∑ i ∈ range j, D (512 + i))
    (z7 : ∀ j < 16, Z (592 + j) = X' (320 + j) + Z (1024 + j)) (z9 : ∀ j < 16, Z (128 + j) = f) (y0 : Z 144 = s) (y1 : ∀ j < 16, Z (640 + j) = X' (336 + j))
    (y2 : Z 656 = D 532) (y3 : ∀ j < 16, X (320 + j) = D (512 + j) + (Z (1024 + j) + X' (320 + j)))
    (pl : ∀ d < 5, D (528 + d) = ∑ n ∈ range 16, tb (n + 16) d * D (512 + n)) (pe : fld D 512 16 = if on then 2 ^ ps else 0) (l : ps < 16) (off : on = false → ps = 0)
    (cl : f = 1 → fld X' 336 16 = 0) (h : on = true → s = 0 ∧ (f ≠ 1 → (fld X' 320 16).testBit ps = false)) :
    D 532 = b2 on ∧ fld D 528 4 = ps ∧ (∀ j < 32, Z (1088 + j) = 0) ∧ (∀ j < 17, Z (1152 + j) = 0) ∧
    fld X 320 16 = (fld D 512 16 ^^^ if f = 1 then 0 else fld X' 320 16) % 2 ^ 16 := by
  have a : ∀ o j, o + j < 512 → Z (1024 + o + j) = Z (o + j) * Z (512 + o + j) := fun o j l => by simpa only [add_assoc] using A _ l
  have a0 : ∀ j < 16, Z (1024 + j) = f * X' (320 + j) := fun j l => (a 0 j (by omega)).trans (by rw [z0 j (by omega), z1 j l])
  have e : ∀ j < 16, D (512 + j) = if j = ps then b2 on else 0 := fun j m => by
    rw [← tb_fld (y := D) m, pe]; cases on <;> simp [tb, b2, Nat.testBit_two_pow, eq_comm]
  have q : ∀ d < 5, D (528 + d) = tb (ps + 16) d * b2 on := fun d m => by
    rw [pl d m, sum_eq_single_of_mem ps (mem_range.2 l) fun n u v => by rw [e n (mem_range.1 u), if_neg v, mul_zero], e ps l, if_pos rfl]
  have o : D 532 = b2 on := (q 4 (by omega)).trans (by rw [(by decide +kernel : ∀ n < 16, tb (n + 16) 4 = 1) ps l, one_mul])
  have k : ∀ f a : F2, (f = 1 ∨ a ≠ 1 → a + f * a = 0) ∧ f * a + a = (if f = 1 then 0 else a) ∧ ((f = 1 → a = 0) → f * a = 0) := by decide
  refine ⟨o, ?_, fun j m => ?_, fun j m => ?_, fld_k fun j m => ?_⟩
  · cases on
    exacts [(fld_zero fun d m => (q d (by omega)).trans (mul_zero _)).trans (off rfl).symm, (fld_k (w := ps + 16) fun d m => (q d (by omega)).trans (mul_one _)).trans (by omega)]
  · obtain ⟨i, u, rfl | rfl⟩ : ∃ i < 16, j = i ∨ j = 16 + i := ⟨j % 16, by omega⟩
    · rw [a 64 j (by omega), z3 j u, z6 j u, e j u]; split
      exacts [mul_eq_zero_of_right _ (sum_eq_zero fun n v => by have := mem_range.1 v; rw [e n (by omega), if_neg (by omega)]), zero_mul _]
    · rw [← add_assoc, a 80 i (by omega), z4 i u, z7 i u, a0 i u, e i u]; split
      · cases on; · exact zero_mul _
        subst i
        exact mul_eq_zero_of_right _ ((k ..).1 ((em _).imp_right fun n v => Bool.false_ne_true (((h rfl).2 n).symm.trans ((bit_fld u).2 v))))
      · exact zero_mul _
  · rcases (by omega : j < 16 ∨ j = 16) with u | rfl
    · rw [a 128 j (by omega), z9 j u, y1 j u]; exact (k ..).2.2 fun v => by rw [← tb_fld (y := X') u, cl v]; simp [tb, b2]
    · rw [A 144 (by omega), y0, y2, o]; cases on; exacts [mul_zero _, by rw [(h rfl).1, zero_mul]]
  · rw [y3 j m, a0 j m, (k ..).2.1, tb_xor, tb_fld m]; split; exacts [by simp [tb, b2], by rw [tb_fld m]]
def SegOk (ν : Row → ℕ → F2) (a : ℕ × Option Atom) (v : ℕ × ℕ) : Prop := a.1 = v.1 ∧ a.2.elim 0 (fun t => fld (ν t.1) t.2 a.1) = v.2 % 2 ^ v.1
theorem six_ok {L V} (h : List.Forall₂ (SegOk ν) L V) : ∀ p, (∀ m < (L.map (·.1)).sum,
    ν .port (3328 + (p + m)) + ν (bx (118 + (p + m) / 1088) 3) ((p + m) % 1088) = tb (cat V) m) → ∀ l ∈ sixB L p, ev ν l = 0 := by
  induction h with
  | nil => exact fun _ _ => nofun
  | @cons a v L V e _ ih =>
    intro p g
    have t : ∀ m, tb (cat (v :: V)) m = if m < a.1 then tb (v.2 % 2 ^ v.1) m else tb (cat V) (m - a.1) := fun m => by
      rw [cat, add_comm, tb, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), e.1, apply_ite b2]; rfl
    simp only [List.map_cons, List.sum_cons, t] at g
    simp only [sixB, List.forall_mem_append, List.forall_mem_map, List.mem_range]
    refine ⟨fun j l => ?_, ih _ fun m l => by rw [add_assoc, g _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]⟩
    rw [ev_cons, ev_cons, ← add_assoc, g j (by omega), if_pos l, ← e.2]
    cases a.2 with
    | none => simp [ev, tb, b2]
    | some y => simp [ev, tb_fld l, CharTwo.add_self_eq_zero]
theorem word_back (h1 : ν .one 0 = 1) (G : ∀ n < 30, ∀ z < 64, bv ν (lnB n (512 + z)) = inv8 (bv ν (lnB n z))) (FK : ∀ i < 16, ∀ r < 13, ∀ f ∈ keyF r i, Zb ν f)
    (F0 : ∀ j < 7, ∀ i < 16, Zb ν (fstF j i) ∧ ∀ r < 14, Zb ν (rndF r j i)) {hm} (hp : ν .port = tb po)
    (e : le 112 (po / 2 ^ 13568) = lk hm (bs (ν (ar 59)) 0 32) (bs (ν (bx 0 3)) 512 48)) {j b} (hj : j < 7) (l : b < 128) : ev ν (pcF (hmM hm j) j b) = 0 := by
  have a := congrArg (fun x : Byte => tb x.1 (b % 8)) (st_ok h1 G FK hj (F0 j hj) 14 (by omega) (b / 8) (by omega))
  simp only [tb_get _ _ (by omega : b % 8 < 8), tb_bv _ (by omega : b % 8 < 8), Nat.div_add_mod, stB, if_true, seqB, ev, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, add_assoc] at a
  have w := congrArg (fun s => b2 ((F.word s j).bit b)) e
  have u : ∀ f : ℕ → F, F.word ((List.range 7).flatMap fun j => (f j).bytes) j = f j := fun f => by
    refine (word_take ..).trans (Eq.trans (congrArg (F.word · 0) ?_) (wordEquiv.right_inv (f j)))
    interval_cases j <;> simp [List.range_succ, List.drop_append, List.take_append, List.drop_eq_nil_of_le, List.take_of_length_le, wordEquiv]
  simp only [lk, u] at w
  rw [F.bit_add, b2_xor, link_bit _ _ _ l, bit_word _ _ l, bit_word _ _ l, mul_zero, zero_add, ← tb, ← tb, aes_eq_fast, Fast.aes, ← a, le_bs, val_bs, tb_fld (by omega), ← hp,
    sum_congr rfl fun n m => by rw [val_bs, tb_fld (mem_range.1 m)], show 13568 + (128 * j + b) = 128 * (106 + j) + b by omega] at w
  simp only [pcF, ev, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, filter_sum, add_assoc]
  exact (add_left_comm ..).trans (CharTwo.add_eq_zero.mpr w)
variable (P : Pubs (ν .pub) c x) (C : ∀ b < 118, Call (fun _ => True) (ν (bx b 0)) (ν (bx b 0)) 1088) (A : ∀ r < 29, And8 (ν (an r)))
include C
theorem box2 {b t i} {u v : Str} (hb : b < 118) (lu : u.length ≤ 64) (lv : v.length ≤ 64) (eu : val u = fld (ν (bx b 0)) 0 512) (ev : val v = fld (ν (bx b 0)) 512 512)
    (g : Holds ν (tag b t i)) (l : i + 2 ^ 51 * t < 2 ^ 56) : val (H (two t i u v)) = fld (ν (bx b 0)) 1088 512 := vb ((C b hb).two lu lv eu ev (g.pad l) l).2
include A in
theorem seat_back {j b p y sib} (l : j < 4) (F : ∀ f ∈ seatF j b, Holds ν f) (e : fld (ν (bx 2 3)) 528 4 = p) (ls : (sib j).length = 64)
    (es : val (sib j) = fld (ν (bx (3 + j) 3)) 512 512) (h : (upAt p sib y j).length = 64 ∧ val (upAt p sib y j) = fld (ν (bx b 0)) 1088 512) :
    (upAt p sib y (j + 1)).length = 64 ∧ val (upAt p sib y (j + 1)) = fld (ν (bx (3 + j) 0)) 1088 512 := by
  simp only [seatF, List.forall_mem_cons] at F
  have k : ∀ s o u : F2, o + s * (o + u) = (if s = 1 then u else o) ∧ u + s * (o + u) = if s = 1 then o else u := by decide
  have g : ∀ n < 512, ν (an j) (1024 + n) = ν (bx 2 3) (528 + j) * (ν (bx b 0) (1088 + n) + ν (bx (3 + j) 3) (512 + n)) := fun n m => by
    rw [A j (by omega) n m, F.2.1.hd n m, ← zero_add n, F.1.hd n m]; simp [Src.ev]
  rw [upAt]
  refine ⟨H_len _, box2 C (by omega) (by split <;> omega) (by split <;> omega) ?_ ?_ F.2.2.2.2.1 (by omega)⟩ <;> rw [apply_ite val, es, h.2, ← e] <;>
    simp only [bit_fld l] <;> split <;> refine fld_ext fun n m => ?_ <;>
    simp only [F.2.2.1.hd n m, F.2.2.2.1.hd n m, Src.ev, g n m, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, k] <;> simp only [*, if_true, if_false]
include P
theorem cm_back {b j v} {ow a : Str} (hb : b < 118) (l : ow.length = 64) (l' : a.length = 32) (e : val ow = fld (ν (bx b 0)) 0 512) (e' : val a = fld (ν (bx b 0)) 512 256)
    (ej : fld (ν (bx b 0)) 768 8 = j) (ep : fld (ν (bx b 0)) 776 248 = fld (ν .pub) 264 248) (t : Holds ν (13, [.cp (bx b 0) 1075, .k 0x13E7]))
    (ev : fld (ν (bx b 0)) 1024 51 = v) : (H (cmc c ow a j v)).take 62 = bs (ν (bx b 0)) 1088 62 := by
  have := fld_lt (ν (bx b 0)) 1024 51
  refine (congrArg _ ((C b hb).two l.le (by simp [l', P.len.1]) e (val_cat (m := 264) (n := 248) (by simp [l']) (val_cat (m := 256) (n := 8) (by omega) e' ?_)
    (P.pid.2.2.symm.trans ep.symm)) (ev ▸ vtag t) (by omega)).2).trans (take_bs 62 (by omega))
  rw [val_le, ← ej]; exact Nat.mod_eq_of_lt (fld_lt ..)
include A in
theorem input_back {hm w s z j o a} (R : RelFull c hm x po w s z) (hj : j < 2) (ho : o ≤ 56) (ha : a ≤ 9) (F : ∀ f ∈ inF j o a, isTest f = false → Holds ν f)
    (AK : ∀ f ∈ akF o, Holds ν f) (DM : ∀ f ∈ dumF o (a + 3), Holds ν f) (hp : ν .port = tb po)
    (hy : ∀ h a i t, ν (.cell h a i t true) = if x.p = 1 then ν (.cell h a i t false) else fun _ => 0)
    (S : List.Forall₂ (fun g v => fld (ν g.1) g.2.1 g.2.2 = v % 2 ^ g.2.2) (segI j o) (valI c w s j))
    (SP : ∀ t < 40, fld (ν (bx (o + 9 + t) 0)) 0 1024 = pairV c w z j t % 2 ^ 1024) (kd : val w.kd = fld (ν (bx 2 0)) 1088 512) :
    (∀ f ∈ inF j o a, Holds ν f) ∧ (Holds ν (13, [.cp (an (a + 3)) 1075]) ∧ Holds ν (64, [.cp (an (a + 3)) 1088])) ∧
    (((w.ins j).cw c).length = 64 ∧ val ((w.ins j).cw c) = fld (ν (an a)) 1024 512) ∧ ((w.ins j).b < 4096 ∧ fld (ν (bx (o + 9) 3)) 496 12 = (w.ins j).b) ∧
    (∀ t < 40, fld (ν (bx (o + 9 + t) 3)) 0 512 = if (z.path j t).1 then fld (ν (bx (o + 9 + t) 0)) 512 512 else fld (ν (bx (o + 9 + t) 0)) 0 512) ∧
    ((w.ins j).real = true → ∀ f, frame 10 f (bs (ν (bx (o + 7) 0)) 0 128) = (w.ins j).o.yc c f) := by
  obtain ⟨⟨lak, lnk, lrc, la, lj, lv⟩, lbl, eak, eb, lp, rt⟩ := R.ins j hj
  have dm := R.rel.rel.dummy j hj; have y0 := (R.rel.rel.y0 j hj).2; have y1 := fun p => (R.rel.rel.y1 p j hj).2; have ou := R.rel.rel.outs j hj
  have pe := P.e.1
  have lb : (w.ins j).b < 4096 := by cases e : (w.ins j).real; exacts [by have := eb e; omega, (R.rel.rel.real j hj e).2.2.1]
  simp only [segI, valI, List.forall₂_cons, pairV] at S SP
  generalize w.ins j = i at *
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, -⟩ := S
  simp only [inF, akF, dumF, List.forall_mem_append, List.forall_mem_flatMap, pathF, List.mem_range] at F AK DM ⊢
  obtain ⟨F, w5, w6, wa, t0, t1, pa⟩ := F
  have nw : ∀ {r k}, isTest (cpy 496 r 512 (bx k 0) 1088) = false → isTest (16, [.cp r 1008, .k 4096]) = false → ∀ f ∈ wrd r k, isTest f = false := fun p q => by
    simp only [wrd, List.forall_mem_cons]; exact ⟨p, q, nofun⟩
  have ny : ∀ {b r e}, ∀ f ∈ yt b r e, isTest f = false := by simp only [yt, List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, nofun⟩
  replace w5 := fun f m => w5 f m (nw rfl rfl f m); replace w6 := fun f m => w6 f m (nw rfl rfl f m); replace wa := fun f m => wa f m (nw rfl rfl f m)
  replace t0 := fun f m => t0 f m (ny f m); replace t1 := fun f m => t1 f m (ny f m)
  simp only [List.forall_mem_cons] at F pa AK DM ⊢
  obtain ⟨a0, a1, a2, a3, b0, b1, c0, c1, c2', d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, g3, -, -, h0, h1, -, i0, i1, i2, j0, j1, -, k0, k1, -,
    l0, l1, l2, -⟩ := F
  have lpi := P.len.1
  have pd : ∀ {y : ℕ → F2} {s} {u : Str}, val u = fld y s 256 → fld y (s + 256) 256 = 0 → val u = fld y s 512 := fun p q => p.trans (fld_pad (m := 256) (n := 256) q).symm
  replace s1 := sv s1 (by omega); replace s2 := sv s2 (by omega); replace s5 := nv s5 lv; replace s6 := nv s6 lb
  have re : ν (bx (o + 7) 3) 512 = 1 ↔ i.real = true := by rw [← bit_fld (j := 0) one_pos, s7]; cases i.real <;> decide
  have ak := box2 C (by omega) (by omega) (R.rel.po.2.2.2 ▸ H_len _).le (pd (sv s0 (by omega)) AK.1.z) (kd.trans AK.2.1.cp.symm) AK.2.2.1 (by omega)
  have nk := box2 C (v := c.pid) (by omega) (by omega) (by omega) (pd s1 (a0 rfl).z) (pd (P.pid.1.symm.trans (a1 rfl).cp.symm) (a2 rfl).z) (a3 rfl) (by omega)
  have pk := box2 C (by omega) lak.le (H_len _).le ((congrArg val eak).trans (ak.trans AK.2.2.2.1.cp.symm)) (nk.trans (b0 rfl).cp.symm) (b1 rfl) (by omega)
  have ow := box2 C (by omega) (by omega) (H_len _).le (pd s2 (c0 rfl).z) (pk.trans (c1 rfl).cp.symm) (c2' rfl) (by omega)
  have ecm : i.o.cm c = _ := cm_back P C (by omega) (H_len _) la (ow.trans (d0 rfl).cp.symm) (sv s4 (by omega)) (nv s10 lj) (d1 rfl).cp (d2 rfl) s5
  have lw : ∀ b, (wd (i.o.cm c) b).length = 64 := by simp [wd, ecm]
  have bc : ∀ {r n}, Holds ν (n, [.cp r 0, .bc (bx (o + 7) 3) 512]) → ∀ j < n, ν r j = ν (bx (o + 7) 3) 512 := fun h j l => c2 (by simpa [Src.ev] using h j l)
  have cw : val (i.cw c) = fld (ν (an a)) 1024 512 := by
    rw [gate (A a (by omega)) le_rfl (bc (g0 rfl)), ← wrd_ok wa, ← ecm, InW.cw, apply_ite val, val_zero]; simp only [re]
  have lk : (i.key c).length = 32 := by unfold InW.key; split; exacts [by simp [Note.kx], (dm (Bool.eq_false_iff.2 ‹_›)).2]
  replace s3 := sv s3 (by omega)
  have eS : val (i.key c ++ c.pid) = _ := val_cat (m := 256) (n := 256) (by omega) s3 (P.pid.1.symm.trans (g1 rfl).cp.symm)
  have eU : val (if i.real then wd (i.o.cm c) 0 else []) = _ := Eq.trans (by unfold InW.cw; split <;> simp [val]) (cw.trans (g2 rfl).cp.symm)
  have lS : (i.key c ++ c.pid).length ≤ 64 := by simp [lk, lpi]
  have lU : (if i.real then wd (i.o.cm c) 0 else []).length ≤ 64 := by split <;> simp [lw]
  have y : ∀ f, i.yc c f = two (if ν (bx (o + 7) 3) 512 = 1 then 10 else 11) f (i.key c ++ c.pid) (if i.real then wd (i.o.cm c) 0 else []) := fun f => by
    simp only [re, InW.yc, InW.key]; split <;> rfl
  have pl := fun t (l : t < 40) => pair_len (lp t l) (climb_len (t := 23) (p := z.path j) (lw i.b) t)
  have ph := fun t l => halves (m := 512) (n := 512) (congrArg (8 * ·) (pl t l).1) (sv (SP t l) (by rw [List.length_append, (pl t l).1, (pl t l).2.1])).symm
  have up : ∀ t < 40, val (climb 23 (z.path j) (wd (i.o.cm c) i.b) (t + 1)) = fld (ν (bx (o + 9 + t) 0)) 1088 512 := fun t l => by
    rw [climb]
    exact box2 C (by omega) (pl t l).1.le (pl t l).2.1.le (ph t l).1 (ph t l).2 (by cases t; exacts [i2 rfl, (pa _ (by omega)).2.1 rfl]) (by omega)
  have nr : ∀ {s n}, Holds ν (n, [.cp (an (a + 3)) s, .bc (bx (o + 7) 3) 512, .k (2 ^ n - 1)]) → ∀ m < n, ν (an (a + 3)) (s + m) = ν (bx (o + 7) 3) 512 + 1 :=
    fun h m l => by simpa [Src.ev, tb_ones l] using h.hd m l
  have dr : ν (bx (o + 7) 3) 512 + 1 = 1 → i.real = false := fun q => Bool.eq_false_iff.2 fun r => by rw [re.2 r] at q; exact absurd q (by decide)
  refine ⟨⟨⟨a0 rfl, a1 rfl, a2 rfl, a3 rfl, b0 rfl, b1 rfl, c0 rfl, c1 rfl, c2' rfl, d0 rfl, d1 rfl, d2 rfl, e0 rfl, e1 rfl, e2 rfl, f0 rfl, f1 rfl, f2 rfl, g0 rfl,
    g1 rfl, g2 rfl, g3 rfl, hfl ?_, hfl ?_, h0 rfl, h1 rfl, hz ?_, i0 rfl, i1 rfl, i2 rfl, j0 rfl, j1 rfl, hz ?_, k0 rfl, k1 rfl, hz ?_, l0 rfl, l1 rfl, l2 rfl, hfl ?_, nofun⟩,
    w5, w6, wa, t0, t1, fun t l => ⟨(pa t l).1 rfl, (pa t l).2.1 rfl, nofun⟩⟩, ⟨hold fun n l => ?_, hold fun n l => ?_⟩,
    ⟨by unfold InW.cw; split <;> simp [lw], cw⟩, ⟨lb, s6⟩, fun t l => ?_, fun r f => ?_⟩
  · exact hp ▸ port_t (y0.trans (congrArg H (y _))) ((C (o + 7) (by omega)).two lS lU eS eU (yt_ok t0 P.e.2.1 (by omega)) (by split <;> omega)).2
  · rw [hy, hp]; split
    · exact port_t ((y1 ‹_›).trans (congrArg H (y _))) ((C (o + 8) (by omega)).two lS lU (eS.trans (fld_ext fun n l => ((g3 rfl).at (by omega)).symm))
        (eU.trans (fld_ext fun n l => by simpa using ((g3 rfl).at (j := 512 + n) (by omega)).symm)) (yt_ok t1 P.e.2.2 (by omega)) (by split <;> omega)).2
    · rw [fld_sub (s := 1024) (n := 1024) _ (by omega), fld_tb, R.y1 ‹_›, Nat.zero_div]; exact fld_zero fun _ _ => rfl
  · rw [gate (A _ (by omega)) (by omega) (bc (h1 rfl))]
    refine ite_eq_right_iff.2 fun r => fld_zero fun n l => ?_
    rw [InW.key, if_pos (re.1 r), Note.kx, val_take, val_xor _ _ (by simp), p256,
      box2 C (by omega) (by omega) (lw 0).le (pd (s1.trans (e0 rfl).cp.symm) (e1 rfl).z) (ecm ▸ wrd_ok w5) (e2 rfl) (by omega),
      box2 C (by omega) (by omega) (lw 0).le (pd (s2.trans (f0 rfl).cp.symm) (f1 rfl).z) (ecm ▸ wrd_ok w6) (f2 rfl) (by omega),
      ← fld_k (y := fun n => ν (bx (o + 5) 0) n + ν (bx (o + 6) 0) n) (s := 1088) fun n l => by rw [tb_xor, tb_fld (by omega), tb_fld (by omega)]] at s3
    rw [(h0 rfl).hd n l]; simp [Src.ev, ← show _ = ν (bx (o + 7) 0) n by simpa using fld_bit s3 l, CharTwo.add_self_eq_zero]
  · rw [gate (A _ (by omega)) (by omega) (bc (j1 rfl))]
    refine ite_eq_right_iff.2 fun r => fld_zero fun n l => ?_
    have := up 39 (by omega)
    rw [rt (re.1 r), ← P.str.2.2.1] at this
    rw [(j0 rfl).hd n l]; simp [Src.ev, fld_bit this l, CharTwo.add_self_eq_zero]
  · rw [gate (A _ (by omega)) (by omega) fun m l => zero_add m ▸ nr (k1 rfl) m l]
    exact ite_eq_right_iff.2 fun r => (k0 rfl).cp.trans (s5.trans (dm (dr r)).1)
  · have q : ∀ n < 256, ν (bx (105 + j) 0) (768 + n) = ν .pub (256 + n) + tb j n := fun n l => c2 (by simpa [Src.ev] using l1 rfl n l)
    refine (vb (ou.2.2.2.trans (cm_back P C (by omega) ou.1 P.len.2.1 (sv s8 (by omega)) (P.str.1.symm.trans (l0 rfl).cp.symm) ((fld_k (w := j) fun n l => ?_).trans (by omega))
      (fld_ext fun n l => ?_) (l2 rfl) (nv s9 ou.2.1)))).symm.trans (P.str.2.2.2 j hj).symm
    · rw [q n (by omega), ← tb_fld (y := ν .pub) l, P.pid.2.1]; simp [tb, b2]
    · have := q (8 + n) (by omega)
      rw [tb, Nat.testBit_lt_two_pow (hj.trans_le (Nat.le_self_pow (by omega) 2))] at this
      simpa only [← add_assoc, b2, Bool.false_eq_true, if_false, add_zero] using this
  · rw [show 1075 + n = 1024 + (51 + n) by omega, A _ (by omega) _ (by omega), ← add_assoc, DM.1.hd n l]; exact mul_zero _
  · rw [show 1088 + n = 1024 + (64 + n) by omega, A _ (by omega) _ (by omega), ← add_assoc, nr DM.2.2.2.1 n l]
    refine (by decide : ∀ p q : F2, (p = 1 → q = 0) → p * q = 0) _ _ fun r => (DM.2.2.1.hd n l).trans ?_
    exact hnum (l := [_]) (l' := [_]) ((num_cut (by omega)).trans (s6.trans ((eb (dr r)).trans (P.e.2.1.symm.trans num_cp.symm)))) n l
  · rw [← (ph t l).1, ← show _ = fld _ 512 512 from (ph t l).2, ← apply_ite val, ← (pl t l).2.2]
    cases t with
    | zero => exact (val_wd (y := ν (bx (o + 9) 3)) (s := 0) (by simp [ecm]) ((vb ecm).trans (i0 rfl).cp.symm)
        ((fld_add _ 496 12 4).trans (by rw [show fld (ν (bx (o + 9) 3)) (496 + 12) 4 = _ from (i1 rfl).k, s6]; rfl))).symm
    | succ t => exact ((pa t (by omega)).1 rfl).cp.trans (up t (by omega)).symm
  · rw [InW.key, if_pos r] at eS lS; rw [if_pos r] at eU
    rw [Note.yc, two]
    generalize i.o.kx c ++ c.pid = u at eS lS
    exact congrArg (frame 10 f) (eq_bs (by simp [lw]; omega) (val_cat (a := u ++ zero (64 - u.length)) (m := 512) (n := 512) (by simp; omega)
      (by rw [val_append, val_zero]; exact eS) eU)).symm
end ByteValidator
