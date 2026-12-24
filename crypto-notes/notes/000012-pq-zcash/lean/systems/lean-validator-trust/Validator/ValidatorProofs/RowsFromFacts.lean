import Validator.ValidatorProofs.Call
/-! From the facts to the relation. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option exponentiation.threshold 600
namespace ByteValidator
/-- The public words. -/
structure Pubs (P : ℕ → F2) (c : Cfg) (x : Stmt) : Prop where
  len : c.pid.length = 31 ∧ x.al.length = 32 ∧ x.id.length = 64 ∧ x.rt.length = 64 ∧ ∀ j, (x.cm j).length = 62
  pid : fld P 0 256 = val c.pid ∧ fld P 256 8 = 0 ∧ fld P 264 248 = val c.pid
  str : fld P 512 256 = val x.al ∧ fld P 768 512 = val x.id ∧ fld P 2304 512 = val x.rt ∧ ∀ j < 2, fld P (1280 + 512 * j) 496 = val (x.cm j)
  e : x.e < 1023 ∧ fld P 2816 64 = x.e ∧ fld P 2944 64 = x.e + 1
  v : fld P 3072 64 = x.fee ∧ fld P 3328 64 = x.vp ∧ fld P 3456 64 = x.vn
  n : (x.n + 4096 * x.g < 2 ^ 24 ∧ fld P 3584 64 = x.n + 4096 * x.g) ∧ x.n + 4096 * prev x.n x.g < 2 ^ 24 ∧ fld P 3712 64 = x.n + 4096 * prev x.n x.g
theorem val_zf (n s) : val (zf n s) = val s := by simp [zf, val_append]
theorem pubs_ok {c : Cfg} {x : Stmt} (f : Stmt.Fits {x with stub := zero 420}) (e : x.pid = c.pid) : Pubs (tb (val x.pubs)) c x := by
  obtain ⟨a, b, -⟩ := f
  simp only [List.map_cons, List.cons.injEq] at a b
  obtain ⟨b0, -, -, b3, b4, -, -, -, -, -, -, -, -, b13, b14, b15, -⟩ := b
  obtain ⟨L, hL, eL⟩ : ∃ L : List Str, x.pubs = L.flatten ∧ L = _ := ⟨_, rfl, rfl⟩
  have k := flat_fld L
  rw [show L.map List.length = [32, 32, 32, 64, 64, 64, 64, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] by simp [eL, zf, b0, b3, b4, b13, b14, b15], ← hL, eL] at k
  generalize tb (val x.pubs) = P at k
  have w : ∀ {s N}, fld P s 128 = val (le 16 N) → N < 2 ^ 64 → fld P s 64 = N := fun {s N} h l => by
    rw [← s.add_zero, fld_sub (n := 128) 0 (by omega), h, val_le]; omega
  have k1 : fld P 256 256 = 0 + 256 * val x.pid := k 1
  have p := val_lt x.pid
  have p0 := val_lt x.cm0
  have p1 := val_lt x.cm1
  rw [b0] at p; rw [b13] at p0; rw [b14] at p1
  have q : prev x.n x.g < 2048 := by unfold prev; split <;> omega
  refine ⟨⟨e ▸ b0, b4, b3, b15, fun j => by unfold Stmt.cm; split <;> assumption⟩, e ▸ ⟨(k 0).trans (val_zf ..), (fld_sub (s := 256) (n := 256) 0 (by omega)).trans
    (by rw [k1]; omega), (fld_sub (s := 256) (n := 256) 8 (by omega)).trans (by rw [k1]; omega)⟩, ⟨k 2, k 3, k 6, fun j l => ?_⟩,
    ⟨by omega, w (k 7) (by omega), w (k 8) (by omega)⟩, ⟨w (k 9) (by omega), w (k 11) (by omega), w (k 12) (by omega)⟩,
    ⟨by omega, w (k 13) (by omega)⟩, by omega, w (k 14) (by omega)⟩
  interval_cases j
  · exact (fld_sub (s := 1280) (n := 512) 0 (by omega)).trans (by rw [show fld P 1280 512 = _ from k 4]; simp only [List.getD_cons_succ, List.getD_cons_zero, val_zf]; change _ = val x.cm0; omega)
  · exact (fld_sub (s := 1792) (n := 512) 0 (by omega)).trans (by rw [show fld P 1792 512 = _ from k 5]; simp only [List.getD_cons_succ, List.getD_cons_zero, val_zf]; change _ = val x.cm1; omega)
variable {ν : Row → ℕ → F2} {Kn : Str → Prop} {c : Cfg} {x : Stmt}
theorem gate0 {y n} (A : And8 y) (hn : n ≤ 512) (h : ∀ j < n, y j = 1) (z : fld y 1024 n = 0) {j} (l : j < n) : y (512 + j) = 0 := by
  rw [gate A hn h, if_pos rfl] at z
  rw [← tb_fld (y := y) l, z]; simp [tb, b2]
theorem vtag {r} (h : Holds ν (13, [.cp r 1075, .k 0x13E7])) : fld (ν r) 1024 64 = padw 7 (fld (ν r) 1024 51) :=
  (fld_add _ 1024 51 13).trans (by rw [show fld (ν r) (1024 + 51) 13 = _ from h.k, padw]; omega)
theorem val_wd {y : ℕ → F2} {s b} {cm : Str} (l : cm.length = 62) (a : val cm = fld y s 496) (e : fld y (s + 496) 16 = b + 4096) :
    val (wd cm b) = fld y s 512 := val_cat (m := 496) (n := 16) (by omega) a (by rw [val_le, ← e]; exact Nat.mod_eq_of_lt (fld_lt ..))
theorem wrd_ok {r k} (h : ∀ f ∈ wrd r k, Holds ν f) : val (wd (bs (ν (bx k 0)) 1088 62) 0) = fld (ν r) 512 512 :=
  val_wd (bs_len ..) ((val_bs ..).trans (h _ (.head _)).cp.symm) (h _ (.tail _ (.head _))).k
theorem yt_ok {b re s e} (h : ∀ f ∈ yt b re s, Holds ν f) (p : fld (ν .pub) s 64 = e) (l : e < 1024) :
    fld (ν (bx b 0)) 1024 64 = padw (if ν (bx re 3) 512 = 1 then 10 else 11) e := by
  simp only [yt, List.forall_mem_cons] at h
  have a := h.1.cp
  have d := h.2.1 0 one_pos
  have f := h.2.2.1.ck
  rw [← s.add_zero, fld_sub (s := s) (n := 64) 0 (by omega), p] at a
  rw [fld_sub (s := s) (n := 64) 52 (by omega), p, Nat.div_eq_of_lt (by omega)] at f
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero] at d
  rw [← tb_fld (y := ν .pub) (s := s) (by omega : 51 < 64), p, tb, Nat.testBit_lt_two_pow (by omega)] at d
  have g := (by decide : ∀ a b : F2, a + (b + (0 + 1)) = 0 → a.val = if b = 1 then 0 else 1) _ _ d
  rw [fld_add _ 1024 51 13, fld_add _ (1024 + 51) 1 12, fld_one, a, show fld (ν (bx b 0)) (1024 + 51 + 1) 12 = 0x9F5 from f, g, padw]
  split <;> omega
theorem ptag {r s N} (h : Holds ν (64, [.cp r 1024, .cp .pub s, .k (padw 13 0)])) (p : N < 2 ^ 24 ∧ fld (ν .pub) s 64 = N) : fld (ν r) 1024 64 = padw 13 N := by
  have : N ^^^ 2 ^ 24 * 0x9F68000000 = 2 ^ 24 * 0x9F68000000 + N := Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ p.1, Nat.testBit_two_pow_mul]
    split
    · rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
    · rw [decide_eq_true (by omega), Nat.testBit_lt_two_pow (p.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_xor, Bool.true_and]
  rw [h.ck, p.2, show padw 13 0 = 2 ^ 24 * 0x9F68000000 from rfl, this, padw]; omega
def inw (ν : Row → ℕ → F2) (o : ℕ) : InW := ⟨ν (bx (o + 7) 3) 512 = 1, ⟨bs (ν (bx (o + 2) 0)) 0 64, bs (ν (bx (o + 1) 0)) 0 32, bs (ν (bx (o + 3) 0)) 0 32,
  bs (ν (bx (o + 4) 0)) 512 32, fld (ν (bx (o + 4) 0)) 768 8, fld (ν (bx (o + 4) 0)) 1024 51⟩, fld (ν (bx (o + 9) 3)) 496 12, bs (ν (bx (o + 7) 0)) 0 32⟩
variable (P : Pubs (ν .pub) c x) (B : ∀ b < 118, Box Kn (ν (bx b 0)) (ν (bx b 3))) (A : ∀ r < 29, And8 (ν (an r)))
include P B
theorem cm_ok {b j} {ow a : Str} (hb : b < 118) (l : ow.length = 64) (l' : a.length = 32) (e : val ow = fld (ν (bx b 0)) 0 512) (e' : val a = fld (ν (bx b 0)) 512 256)
    (ej : fld (ν (bx b 0)) 768 8 = j) (ep : fld (ν (bx b 0)) 776 248 = fld (ν .pub) 264 248) (t : Holds ν (13, [.cp (bx b 0) 1075, .k 0x13E7])) :
    Kn (cmc c ow a j (fld (ν (bx b 0)) 1024 51)) ∧ (H (cmc c ow a j (fld (ν (bx b 0)) 1024 51))).take 62 = bs (ν (bx b 0)) 1088 62 := by
  have := fld_lt (ν (bx b 0)) 1024 51
  refine ((B b hb).1.two l.le (by simp [l', P.len.1]) e (val_cat (m := 264) (n := 248) (by simp [l']) (val_cat (m := 256) (n := 8) (by omega) e' ?_)
    (P.pid.2.2.symm.trans ep.symm)) (vtag t) (by omega)).imp_right fun q => (congrArg _ q).trans (take_bs 62 (by omega))
  rw [val_le, ← ej]; exact Nat.mod_eq_of_lt (fld_lt ..)
include A in
theorem input {j o a po} (hj : j < 2) (ho : o ≤ 56) (ha : a ≤ 9) (F : ∀ f ∈ inF j o a, Holds ν f) (hp : ν .port = tb po)
    (hy : x.p = 1 → ∀ h a i s, ν (.cell h a i s true) = ν (.cell h a i s false))
    (rd : ∀ f < x.e, (inw ν o).b ≤ f → ∀ A B : Str, A.length ≤ 64 → B.length ≤ 64 → val A = fld (ν (bx (o + 7) 0)) 0 512 → val B = fld (ν (bx (o + 7) 0)) 512 512 →
      Absent Kn (x.recs.getD f []) (name (H (two 10 f A B)))) : let i := inw ν o
    (i.real = true → i.o.Fits ∧ (∀ s ∈ [i.o.nkc c, i.o.pkc c, i.o.owc c, i.o.call c], Kn s) ∧ i.b < 4096 ∧
      Climbs Kn 23 (wd (i.o.cm c) i.b) 40 x.rt ∧ ∀ f, i.b ≤ f → f < x.e → Absent Kn (x.recs.getD f []) (i.o.nf c f)) ∧
    (i.real = false → i.o.v = 0 ∧ i.s.length = 32) ∧ (Kn (i.yc c x.e) ∧ (portsOf po).y0 j = H (i.yc c x.e)) ∧
    (x.p = 1 → Kn (i.yc c (x.e + 1)) ∧ (portsOf po).y1 j = H (i.yc c (x.e + 1))) ∧
    ((i.cw c).length = 64 ∧ val (i.cw c) = fld (ν (an a)) 1024 512) ∧
    let s := cmc c (bs (ν (bx (105 + j) 0)) 0 64) x.al j (fld (ν (bx (105 + j) 0)) 1024 51); Kn s ∧ x.cm j = (H s).take 62 := by
  intro i
  simp only [inF, List.forall_mem_append, List.forall_mem_flatMap, pathF, List.mem_range] at F
  obtain ⟨F, w5, w6, wa, t0, t1, pa⟩ := F
  simp only [List.forall_mem_cons] at F pa
  obtain ⟨a0, a1, a2, a3, b0, b1, c0, c1, c2', d0, d1, d2, e0, e1, e2, f0, f1, f2, g0, g1, g2, g3, g4, g5, h0, h1, h2, i0, i1, i2, j0, j1, j2, k0, k1, k2,
    l0, l1, l2, l3, -⟩ := F
  have lp := P.len.1
  have nk := (B (o + 1) (by omega)).1.two (t := 4) (i := 0) (a := i.o.nk) (b := c.pid) (by simp [i, inw]) (by omega)
    ((val_bs ..).trans (fld_pad (m := 256) (n := 256) a0.z).symm) ((P.pid.1.symm.trans a1.cp.symm).trans (fld_pad (m := 256) (n := 256) a2.z).symm)
    (a3.pad (by omega)) (by omega)
  have pk := (B (o + 2) (by omega)).1.two (t := 5) (i := 0) (a := i.o.ak) (b := H (i.o.nkc c)) (bs_len ..).le (H_len _).le (val_bs ..)
    ((congrArg val nk.2).trans ((val_bs ..).trans b0.cp.symm)) (b1.pad (by omega)) (by omega)
  have ow := (B (o + 3) (by omega)).1.two (t := 6) (i := 0) (a := i.o.rcm) (b := H (i.o.pkc c)) (by simp [i, inw]) (H_len _).le
    ((val_bs ..).trans (fld_pad (m := 256) (n := 256) c0.z).symm) ((congrArg val pk.2).trans ((val_bs ..).trans c1.cp.symm)) (c2'.pad (by omega)) (by omega)
  obtain ⟨cm, ecm : i.o.cm c = _⟩ := cm_ok P B (ow := H (i.o.owc c)) (a := i.o.a) (by omega) (H_len _) (bs_len ..)
    ((congrArg val ow.2).trans ((val_bs ..).trans d0.cp.symm)) (val_bs ..) rfl d1.cp d2
  have lw : ∀ b, (wd (i.o.cm c) b).length = 64 := by simp [wd, ecm]
  have bc : ∀ {r n}, Holds ν (n, [.cp r 0, .bc (bx (o + 7) 3) 512]) → ∀ j < n, ν r j = ν (bx (o + 7) 3) 512 := fun h j l => c2 (by simpa [Src.ev] using h j l)
  have cw : val (i.cw c) = fld (ν (an a)) 1024 512 := by
    rw [gate (A a (by omega)) le_rfl (bc g0), ← wrd_ok wa, ← ecm, InW.cw, apply_ite val, val_zero]; simp only [i, inw, decide_eq_true_eq]
  have y : ∃ S U : Str, S.length ≤ 64 ∧ U.length ≤ 64 ∧ val S = fld (ν (bx (o + 7) 0)) 0 512 ∧ val U = fld (ν (bx (o + 7) 0)) 512 512 ∧
      ∀ f, i.yc c f = two (if ν (bx (o + 7) 3) 512 = 1 then 10 else 11) f S U := by
    have z := P.pid.1.symm.trans g1.cp.symm
    have u := cw.trans g2.cp.symm
    by_cases re : ν (bx (o + 7) 3) 512 = 1
    · have re' : i.real = true := decide_eq_true re
      rw [InW.cw, if_pos re'] at u
      have q1 := ((B (o + 5) (by omega)).1.two (t := 8) (i := 0) (a := i.o.nk) (by simp [i, inw]) (lw 0).le
        (((val_bs ..).trans e0.cp.symm).trans (fld_pad (m := 256) (n := 256) e1.z).symm) (ecm ▸ wrd_ok w5) (e2.pad (by omega)) (by omega)).2
      have q2 := ((B (o + 6) (by omega)).1.two (t := 9) (i := 0) (a := i.o.rcm) (by simp [i, inw]) (lw 0).le
        (((val_bs ..).trans f0.cp.symm).trans (fld_pad (m := 256) (n := 256) f1.z).symm) (ecm ▸ wrd_ok w6) (f2.pad (by omega)) (by omega)).2
      refine ⟨i.o.kx c ++ c.pid, _, by simp [Note.kx, lp], (lw 0).le, val_cat (m := 256) (n := 256) (by simp [Note.kx]) ?_ z, u,
        fun f => by rw [InW.yc, if_pos re', if_pos re]; rfl⟩
      rw [Note.kx, val_take, val_xor _ _ (by simp), q1, q2, val_bs, val_bs, p256]
      refine (fld_k fun n l => ?_).symm
      have := h0 n l
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero] at this
      rw [gate0 (A _ (by omega)) (by omega) (fun j l => (bc h1 j l).trans re) h2.z l, zero_add] at this
      rw [tb_xor, tb_fld (by omega), tb_fld (by omega), c2 this]
    · have re' : ¬ i.real = true := fun q => re (of_decide_eq_true q)
      rw [InW.cw, if_neg re', val_zero] at u
      exact ⟨i.s ++ c.pid, [], by simp [i, inw, lp], by simp, val_cat (m := 256) (n := 256) (by simp [i, inw]) (val_bs ..) z, u,
        fun f => by rw [InW.yc, if_neg re', if_neg re]; rfl⟩
  obtain ⟨S, U, lS, lU, eS, eU, y⟩ := y
  have pe := P.e.1
  refine ⟨fun re => ⟨⟨bs_len .., bs_len .., bs_len .., bs_len .., fld_lt .., fld_lt ..⟩, by simp only [List.forall_mem_cons]; exact ⟨nk.1, pk.1, ow.1, cm, nofun⟩,
    fld_lt _ _ 12, ?_, fun f l l' => ?_⟩, fun re => ⟨?_, bs_len ..⟩, ?_, fun p => ?_, ⟨by unfold InW.cw; split <;> simp [lw], cw⟩, ?_⟩
  · have := climbs (Kn := Kn) (o := 1088) (τ := 23) (I := fun t => ν (bx (o + 9 + t) 0)) (O := fun t => ν (bx (o + 9 + t) 0))
      (y := fun t => t.rec (bs (ν (bx (o + 9) 3)) 0 64) fun t _ => bs (ν (bx (o + 9 + t) 0)) 1088 64) (by omega) 40 (by omega) fun t l =>
        ⟨(B _ (by omega)).1, by cases t; exacts [i2.pad (by omega), (pa _ (by omega)).2.1.pad (by omega)], by
          cases t with
          | zero => exact (B _ (by omega)).2
          | succ t => have := (bs_ext (k := 64) (pa t (by omega)).1.cp).symm; exact (B (o + 9 + t + 1) (by omega)).2.imp this.trans this.trans, rfl⟩
    rw [eq_bs (lw _) (val_wd (y := ν (bx (o + 9) 3)) (s := 0) (by simp [ecm]) (by rw [ecm, val_bs]; exact i0.cp.symm)
      ((fld_add _ 496 12 4).trans (by rw [show fld (ν (bx (o + 9) 3)) (496 + 12) 4 = _ from i1.k]; rfl))),
      eq_bs (y := ν (bx (o + 48) 0)) (s := 1088) P.len.2.2.2.1 (P.str.2.2.1.symm.trans (fld_ext fun n l => ?_))]
    · exact this
    have := j0 n l
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero] at this
    rw [gate0 (A _ (by omega)) (by omega) (fun j l => (bc j1 j l).trans (of_decide_eq_true re)) j2.z l, zero_add] at this
    exact (c2 this).symm
  · have := y f
    rw [InW.yc, if_pos re, if_pos (of_decide_eq_true re)] at this
    rw [Note.nf, this]; exact rd f l' l _ _ lS lU eS eU
  · refine k0.cp.symm.trans (fld_zero fun n l => gate0 (A _ (by omega)) (by omega) (fun j l => ?_) k2.z l)
    have := k1 j l
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, zero_add, tb_ones l] at this
    exact (by decide : ∀ a b : F2, a + (b + 1) = 0 → b ≠ 1 → a = 1) _ _ this (of_decide_eq_false re)
  · rw [y]
    exact ((B (o + 7) (by omega)).1.two lS lU eS eU (yt_ok t0 P.e.2.1 (by omega)) (by split <;> omega)).imp_right fun q =>
      (le_bs ..).trans ((bs_ext (hp ▸ g4.cp.symm)).trans q.symm)
  · rw [y]
    have := g5.cp
    rw [hy p, hp] at this
    exact ((B (o + 8) (by omega)).1.two lS lU (eS.trans (fld_ext fun n l => (g3.at (by omega)).symm))
      (eU.trans (fld_ext fun n l => by simpa using (g3.at (j := 512 + n) (by omega)).symm)) (yt_ok t1 P.e.2.2 (by omega)) (by split <;> omega)).imp_right fun q =>
      (le_bs ..).trans ((bs_ext this.symm).trans q.symm)
  · have z : ∀ n < 256, ν (bx (105 + j) 0) (768 + n) = ν .pub (256 + n) + tb j n := fun n l => c2 (by simpa [Src.ev] using l1 n l)
    refine (cm_ok P B (by omega) (bs_len ..) P.len.2.1 (val_bs ..) (P.str.1.symm.trans l0.cp.symm) ((fld_k (w := j) fun n l => ?_).trans (by omega))
      (fld_ext fun n l => ?_) l2).imp_right fun q => (eq_bs (P.len.2.2.2.2 j) ((P.str.2.2.2 j hj).symm.trans l3.cp.symm)).trans q.symm
    · rw [z n (by omega), ← tb_fld (y := ν .pub) l, P.pid.2.1]; simp [tb, b2]
    · have := z (8 + n) (by omega)
      rw [tb, Nat.testBit_lt_two_pow (hj.trans_le (Nat.le_self_pow (by omega) 2))] at this
      simpa only [← add_assoc, b2, Bool.false_eq_true, if_false, add_zero] using this
omit B in
include A in
theorem bal (F : ∀ f ∈ balF, Holds ν f) : (fld (ν (bx 111 0)) 256 64 + fld (ν (bx 105 0)) 1024 51 + fld (ν (bx 106 0)) 1024 51 + x.fee + x.vp) % 2 ^ 64 =
    (fld (ν (bx 112 0)) 256 64 + fld (ν (bx 11 0)) 1024 51 + fld (ν (bx 60 0)) 1024 51 + x.vn) % 2 ^ 64 := by
  simp only [balF, List.forall_mem_append] at F
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := F
  have u := fun {s y z} h => ad_ok (s := s) (x := y) (z := z) (A 14 (by omega)) h
  have v := fun {s y z} h => ad_ok (s := s) (x := y) (z := z) (A 15 (by omega)) h
  have b1 := u (by omega) a1; have b2 := u (by omega) a2; have b3 := u (by omega) a3; have b4 := u (by omega) a4; have b5 := u (by omega) a5
  have b6 := v (by omega) a6; have b7 := v (by omega) a7
  have b8 := (a8 _ (.head _)).num; have b9 := (a8 _ (.tail _ (.head _))).num
  simp only [num_cp, num_cut (by omega : 51 ≤ 64), P.v] at b1 b2 b3 b4 b5 b6 b7 b9
  omega
omit P B in
theorem val_sm (y : ℕ → F2) : val (bs y 0 32 ++ le 8 (fld y 256 64) ++ bs y 320 24) = fld y 0 512 :=
  val_cat (m := 320) (n := 192) (by simp) (val_cat (m := 256) (n := 64) (by simp) (val_bs ..) (val_bs y 256 8)) (val_bs ..)
include A in
theorem rel {po} (F : ∀ f ∈ inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ balF)), Holds ν f) (hp : ν .port = tb po)
    (hy : x.p = 1 → ∀ h a i s, ν (.cell h a i s true) = ν (.cell h a i s false))
    (rd : ∀ j < 2, ∀ f < x.e, fld (ν (bx (7 + 49 * j + 9) 3)) 496 12 ≤ f → ∀ A B : Str, A.length ≤ 64 → B.length ≤ 64 → val A = fld (ν (bx (7 + 49 * j + 7) 0)) 0 512 →
      val B = fld (ν (bx (7 + 49 * j + 7) 0)) 512 512 → Absent Kn (x.recs.getD f []) (name (H (two 10 f A B)))) : ∃ v, Rel c Kn x (portsOf po) v := by
  simp only [List.forall_mem_append] at F
  obtain ⟨F0, F1, G, Fb⟩ := F
  have I := fun j (l : j < 2) => input (o := 7 + 49 * j) (a := 5 + 4 * j) P B A l (by omega) (by omega) (by interval_cases j; exacts [F0, F1]) hp hy (rd j l)
  simp only [planF, List.forall_mem_cons] at G
  obtain ⟨a0, a1, b0, b1, b2, c0, c1, c2, d0, d1, e0, e1, e2, f0, f1, -⟩ := G
  let v : Wit := ⟨bs (ν (bx 111 0)) 0 32, bs (ν (bx 111 0)) 320 24, bs (ν (bx 112 0)) 0 32, bs (ν (bx 112 0)) 320 24, bs (ν (bx 108 0)) 0 64,
    bs (ν (bx 113 0)) 512 64, bs (ν (bx 112 0)) 512 64, fld (ν (bx 111 0)) 256 64, fld (ν (bx 112 0)) 256 64, fun j => bs (ν (bx (105 + j) 0)) 0 64,
    fun j => fld (ν (bx (105 + j) 0)) 1024 51, fun j => inw ν (7 + 49 * j)⟩
  have D0 := (B 108 (by omega)).1.two (a := v.fe) (bs_len ..).le P.len.2.2.1.le (val_bs ..) (P.str.2.1.symm.trans a0.cp.symm) (a1.pad (by omega)) (by omega)
  have D1 := (B 109 (by omega)).1.two (a := H (v.D0 x)) (H_len _).le (I 0 (by omega)).2.2.2.2.1.1.le ((congrArg val D0.2).trans ((val_bs ..).trans b0.cp.symm))
    ((I 0 (by omega)).2.2.2.2.1.2.trans b1.cp.symm) (b2.pad (by omega)) (by omega)
  have D2 := (B 110 (by omega)).1.two (a := H (v.D1 c x)) (H_len _).le (I 1 (by omega)).2.2.2.2.1.1.le ((congrArg val D1.2).trans ((val_bs ..).trans c0.cp.symm))
    ((I 1 (by omega)).2.2.2.2.1.2.trans c1.cp.symm) (c2.pad (by omega)) (by omega)
  have D3 := (B 113 (by omega)).1.two (a := H (v.D2 c x)) (b := v.kd) (H_len _).le (bs_len ..).le ((congrArg val D2.2).trans ((val_bs ..).trans d0.cp.symm))
    (val_bs ..) (d1.pad (by omega)) (by omega)
  have n := P.n
  have B0 := (B 111 (by omega)).1.two (b := H (v.D3 c x)) (by simp) (H_len _).le (val_sm _) ((congrArg val D3.2).trans ((val_bs ..).trans e0.cp.symm))
    (ptag e1 n.1) (by omega)
  have B1 := (B 112 (by omega)).1.two (b := v.Dp) (by simp) (bs_len ..).le (val_sm _) (val_bs ..) (ptag f0 n.2) (by omega)
  exact ⟨v, fun j l => (I j l).1, fun j l => (I j l).2.1, fun j l => (I j l).2.2.1, fun p j l => (I j l).2.2.2.1 p,
    fun j l => ⟨bs_len .., fld_lt .., (I j l).2.2.2.2.2⟩, bal P A Fb, ⟨by simp [v], fld_lt .., fld_lt ..⟩,
    by simp only [List.forall_mem_cons]; exact ⟨D0.1, D1.1, D2.1, D3.1, B0.1, B1.1, nofun⟩,
    (le_bs ..).trans ((bs_ext (hp ▸ e2.cp.symm)).trans B0.2.symm), (le_bs ..).trans ((bs_ext (hp ▸ f1.cp.symm)).trans B1.2.symm)⟩
omit P B
theorem Holds.cut {r s r' t n} (h : Holds ν (64, [.cp r s, .cut r' t n])) (l : n ≤ 64) : fld (ν r) s 64 = fld (ν r') t n :=
  num_cp.symm.trans ((Holds.num (l := [_]) h).trans (num_cut l))
theorem padN_len' (d) : (padN d).length = 64 := by cases d <;> rw [padN] <;> exact H_len _
theorem bs_val {s : Str} {k} (l : s.length = k) : bs (tb (val s)) 0 k = s := by rw [← le_bs, pow_zero, Nat.div_one, ← l, le_val]
end ByteValidator
