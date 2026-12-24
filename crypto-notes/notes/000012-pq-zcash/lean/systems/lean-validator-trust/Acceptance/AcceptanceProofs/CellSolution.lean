import Acceptance.AcceptanceProofs.CellTests
/-! Block 0: all tests hold on a solution of the defining steps. -/
open Finset
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 1100
set_option maxRecDepth 4000
namespace ByteValidator
theorem pubs3_ok {x : Stmt} (f : Stmt.Fits {x with stub := zero 420}) : let P := tb (val x.pubs)
    (∀ i < 8, fld P (2816 + 128 * i + 64) 64 = 0) ∧ fld P 1776 16 = 0 ∧ fld P 2288 16 = 0 := by
  obtain ⟨a, b, -⟩ := f
  simp only [List.map_cons, List.cons.injEq] at a b
  obtain ⟨b0, -, -, b3, b4, -, -, -, -, -, -, -, -, b13, b14, b15, -⟩ := b
  obtain ⟨L, hL, eL⟩ : ∃ L : List Str, x.pubs = L.flatten ∧ L = _ := ⟨_, rfl, rfl⟩
  have k := flat_fld L
  rw [show L.map List.length = [32, 32, 32, 64, 64, 64, 64, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] by simp [eL, zf, b0, b3, b4, b13, b14, b15], ← hL, eL] at k
  generalize tb (val x.pubs) = P at k
  have w : ∀ {s N}, fld P s 128 = val (le 16 N) → N < 2 ^ 64 → fld P (s + 64) 64 = 0 := fun {s N} h l => by rw [fld_sub (n := 128) 64 (by omega), h, val_le]; omega
  have u : ∀ {s} {d : Str}, fld P s 512 = val (zf 64 d) → d.length = 62 → fld P (s + 496) 16 = 0 := fun {s d} h l => by
    have := val_lt d; rw [l] at this; rw [fld_sub (n := 512) 496 (by omega), h, val_zf]; omega
  refine ⟨fun i l => ?_, u (k 4) b13, u (k 5) b14⟩
  interval_cases i
  exacts [w (k 7) (by omega), w (k 8) (by omega), w (k 9) (by omega), w (k 10) (by omega), w (k 11) (by omega), w (k 12) (by omega), w (k 13) (by omega),
    w (k 14) (by split <;> omega)]
variable {ν : Row → ℕ → F2} {c : Cfg} {x : Stmt} {po : ℕ} {hm : Str} {w : Wit} {s : Seat} {z : More}
def Set' (ν : Row → ℕ → F2) (g : Row × ℕ × ℕ) (v : ℕ) : Prop := fld (ν g.1) g.2.1 g.2.2 = v % 2 ^ g.2.2
/-- What the steps give. -/
structure Sol (ν : Row → ℕ → F2) (c : Cfg) (x : Stmt) (po : ℕ) (w : Wit) (s : Seat) (z : More) : Prop where
  one : ν .one 0 = 1
  pub : ν .pub = tb (val x.pubs)
  hp : ν .port = tb po
  hy : ∀ h a i t, ν (.cell h a i t true) = if x.p = 1 then ν (.cell h a i t false) else fun _ => 0
  O : ∀ b < 118, ∀ j < 512, ν (bx b 0) (1088 + j) = outOf (ν (bx b 0)) 1088 j
  W : ∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = outOf (ν (bx (118 + q) 0)) 1600 j
  A : ∀ r < 29, And8 (ν (an r))
  G : ∀ n < 30, ∀ z < 64, bv ν (lnB n (512 + z)) = inv8 (bv ν (lnB n z))
  D : ∀ f ∈ baseF, isTest f = false → Holds ν f
  N : ∀ f ∈ moreD, Holds ν f
  S0 : List.Forall₂ (Set' ν) (segI 0 7) (valI c w s 0)
  S1 : List.Forall₂ (Set' ν) (segI 1 56) (valI c w s 1)
  SG : List.Forall₂ (Set' ν) segG (valG x w s z)
  SP : ∀ j < 2, ∀ t < 40, fld (ν (bx (7 + 49 * j + 9 + t) 0)) 0 1024 = pairV c w z j t % 2 ^ 1024
  aes : ∀ f ∈ aesB, Zb ν f
  pl : ∀ d < 5, ev ν (placeF d) = 0
theorem nt {L : List Fact} (h : L.all (!isTest ·) = true) (D : ∀ f ∈ L, isTest f = false → Holds ν f) : ∀ f ∈ L, Holds ν f :=
  fun f m => D f m (by simpa using List.all_eq_true.mp h f m)
theorem stream_ok (W : ∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = outOf (ν (bx (118 + q) 0)) 1600 j) {a : St} (e : a = perm (stOf (ν (bx 118 0)) 1600))
    (l : ∀ q < 9, Holds ν (cpy 1600 (bx (118 + (q + 1)) 0) 0 (bx (118 + q) 3) 0)) : ∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = bits (Nat.repeat perm q a) (nIx j)
  | 0, h, j, m => by rw [W 0 h j m, e]; rfl
  | q + 1, h, j, m => by
    rw [W _ h j m, outOf, Nat.repeat, bits_inj (a₁ := stOf _ 1600) (a₂ := Nat.repeat perm q a) (funext fun n => by
      rw [← nIx_ixN n, bits_stOf _ _ (ixN_lt n), if_pos (ixN_lt n), ← stream_ok W e l q (by omega) _ (ixN_lt n)]
      simpa using (l q (by omega)).at (ixN_lt n))]
theorem seg_in {j o} (S : List.Forall₂ (Set' ν) (segI j o) (valI c w s j)) : List.Forall₂ (SegOk ν) (swI j o) (swIn c w s j) := by
  simp only [segI, valI, swI, swIn, List.forall₂_cons, Set', SegOk, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Option.elim, true_and] at S ⊢
  simp only [S, true_and]; exact ⟨rfl, .nil⟩
theorem hd_val {y : ℕ → F2} {t u : Str} {m a r} (l : t.length = 32) (h : fld y 0 256 = val t % 2 ^ 256) (b : fld y 256 64 = m) (k : u = le 2 a ++ le 2 r ++ zero 20)
    (d : fld y 320 16 = a) (e : fld y 336 16 = r) (f : fld y 352 160 = 0) : val (t ++ le 8 m ++ u) = fld y 0 512 := by
  rw [eq_bs l (sv h (by omega)), ← b, k, ← d, ← e, ← u_eq f]; exact val_sm _
theorem mul_eight_congr {a b : ℕ} (h : a = b) : 8 * a = 8 * b := congrArg _ h
set_option maxHeartbeats 400000 in
theorem tests (V : Sol ν c x po w s z) (R : RelFull c hm x po w s z) (fit : Stmt.Fits {x with stub := zero 420}) (pid : x.pid = c.pid) :
    ((∀ f ∈ baseF, Holds ν f) ∧ (∀ f ∈ moreT, Holds ν f) ∧ (∀ l ∈ sixB swS 0, ev ν l = 0) ∧ ∀ j < 7, ∀ b < 128, ev ν (pcF (hmM hm j) j b) = 0) ∧
    (∀ b < 118, fld (ν (bx b 3)) 0 512 = if selP z b then fld (ν (bx b 0)) 512 512 else fld (ν (bx b 0)) 0 512) ∧
    ∀ j < 2, ((w.ins j).b < 4096 ∧ fld (ν (bx (7 + 49 * j + 9) 3)) 496 12 = (w.ins j).b) ∧
      ((w.ins j).real = true → ∀ f, frame 10 f (bs (ν (bx (7 + 49 * j + 7) 0)) 0 128) = (w.ins j).o.yc c f) := by
  have P := V.pub ▸ pubs_ok fit pid; have Q := V.pub ▸ pubs2_ok fit; have Z := V.pub ▸ pubs3_ok fit
  have A := V.A; have hp := V.hp; have D := V.D; have N := V.N; have SG := V.SG; have S0 := V.S0; have S1 := V.S1
  have C : ∀ b < 118, Call (fun _ => True) (ν (bx b 0)) (ν (bx b 0)) 1088 := fun b l =>
    (call_out _).move rfl rfl rfl (fld_ext fun j m => by rw [V.O b l j m, zero_add])
  simp only [baseF, factsSeat, balF, moreD, moreT, List.forall_mem_append, List.forall_mem_map, List.mem_range, List.mem_filter] at D N ⊢
  obtain ⟨F0, F1, B, ⟨a1, a2, a3, a4, a5, a6, a7, -⟩, G, E, S, k0, k1, q0, q1, q2, q3, a8, a9⟩ := D
  obtain ⟨N, m0, m1, a10, lk, mx⟩ := N
  replace a1 := nt rfl a1; replace a2 := nt rfl a2; replace a3 := nt rfl a3; replace a4 := nt rfl a4; replace a5 := nt rfl a5; replace a6 := nt rfl a6
  replace a7 := nt rfl a7; replace a8 := nt rfl a8; replace a9 := nt rfl a9; replace k0 := nt rfl k0; replace k1 := nt rfl k1
  replace q0 := nt rfl q0; replace q1 := nt rfl q1; replace q2 := nt rfl q2; replace q3 := nt rfl q3
  have ln := R.rel.rel.len; have lm := R.len
  simp only [planF, keyG, feF, stepF, List.forall_mem_cons, segG, valG, segI, valI, List.forall₂_cons, Set', List.map_cons, List.cons.injEq] at B G E S N SG S0 S1 ln lm ⊢
  obtain ⟨b0, b1, b2', b3, b4, b5, b6, b7, b8, b9, c0, c1, -, c2', -⟩ := B
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, -⟩ := G
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, f0, f1, f2, f3, f4, f5, f6, f7, -⟩ := E
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, y1, y2, y3, y4, -⟩ := S
  obtain ⟨n0, n1, n2, n3, n4, n5, -⟩ := N
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, u0, u1, u2, u3, u4, -⟩ := SG
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := R.nums
  obtain ⟨⟨eu, eu'⟩, w1, w2, w3, w4, w5⟩ := R.rel.u
  have nm := R.rel.nums; have po' := R.rel.po; have qn := Q.n; have pn := P.n
  have tm : fld (ν (bx 2 0)) 1024 16 = s.tm := (fld_add _ 1024 1 15).trans (by rw [n0.k, show fld (ν (bx 2 0)) (1024 + 1) 15 = _ from u0]; clear * - r4 w5; omega)
  have rt := sv s0 (mul_eight_congr po'.1)
  have kd : val w.kd = fld (ν (bx 2 0)) 1088 512 := vb (po'.2.2.2.trans ((C 2 (by decide)).two po'.1.le po'.2.1.le rt (sv t1 (mul_eight_congr po'.2.1))
    ((fld_add _ 1024 16 48).trans (by rw [show fld (ν (bx 2 0)) (1024 + 16) 48 = _ from (g6 rfl).k, tm, padw]; clear * -; omega)) (by clear * - w5; omega)).2)
  obtain ⟨F0, ⟨d0, d1⟩, cw0, i0, p0, j0⟩ := input_back P C A R (by decide) (by decide) (by decide) F0 k0 m0 hp V.hy V.S0 (V.SP 0 (by decide)) kd
  obtain ⟨F1, ⟨d2, d3⟩, cw1, i1, p1, j1⟩ := input_back P C A R (by decide) (by decide) (by decide) F1 k1 m1 hp V.hy V.S1 (V.SP 1 (by decide)) kd
  have x1 := fun j l => (congrArg _ (add_assoc 3968 64 j)).trans (Q.g1.2.2 j l)
  have x2 := fun j l => (congrArg _ (add_assoc 4096 64 j)).trans (Q.g2.2 j l)
  have Z0 := fun j l => ((z0 rfl).at l).trans (Q.g2.1 j l)
  have Z1 : ∀ j < 16, ν (an 14) (512 + j) = ν (bx 112 0) (320 + j) := fun j l => by simpa [Src.ev, x2 j (l.trans (by decide))] using (z1 rfl).hd j l
  have Z6 : ∀ j < 16, ν (an 14) (576 + j) = ∑ i ∈ range j, ν (bx 2 3) (512 + i) := fun j l => by simpa [Src.ev] using (z6 rfl).hd j l
  have Z7 : ∀ j < 16, ν (an 14) (592 + j) = ν (bx 112 0) (320 + j) + ν (an 14) (1024 + j) := fun j l => by simpa [Src.ev] using (z7 rfl).hd j l
  have Z9 := fun j l => ((z9 rfl).at (Nat.lt_succ_of_lt l)).trans (Q.g1.1 j l)
  have Y0 := ((z9 rfl).at (j := 16) (by decide)).trans Q.g1.2.1
  have Y1 : ∀ j < 16, ν (an 14) (640 + j) = ν (bx 112 0) (336 + j) := fun j l => by simpa [Src.ev, x1 j (l.trans (by decide))] using (y1 rfl).hd j l
  have Y2 : ν (an 14) 656 = ν (bx 2 3) 532 := by simpa [Src.ev, show ν .pub 4048 = 0 from x1 16 (by decide)] using (y2 rfl).hd 0 one_pos
  have Y3 : ∀ j < 16, ν (bx 111 0) (320 + j) = ν (bx 2 3) (512 + j) + (ν (an 14) (1024 + j) + ν (bx 112 0) (320 + j)) := fun j l => by simpa [Src.ev] using (y3 rfl).hd j l
  have PL := fun d l => place_ok (V.pl d l)
  have ps : s.ps < 16 := by cases e : s.on; exacts [r6 e ▸ by decide, (R.rel.on e).2.1]
  have pe : fld (ν (bx 2 3)) 512 16 = s.pe := nv t9 (by unfold Seat.pe; split; exacts [Nat.pow_lt_pow_right (by decide) ps, by decide])
  have fg : (if x.g = 0 then 1 else 0 : F2) = 1 ↔ x.g = 0 := by simp
  obtain ⟨on, eps, y5, y6, acc⟩ := step_back (on := s.on) (A 14 (by decide)) Z0 Z1 (fun _ => (z3 rfl).at) (fun _ => (z4 rfl).at) Z6 Z7 Z9 Y0 Y1 Y2 Y3 PL pe ps r6
    (fun e => (nv s9 w4).trans (R.rel.close (fg.1 e))) fun e => ⟨if_neg (R.rel.on e).1.not_ge, fun n => nv s8 w3 ▸ (R.rel.on e).2.2.1 (mt fg.2 n)⟩
  have rem := (step_ok (t := ν (bx 2 0)) (A 14 (by decide)) Z0 Z1
    (fun j l => by simpa [Src.ev, show ν .pub (4176 + j) = 0 from (congrArg _ (add_assoc 4160 16 j)).trans (x2 _ (Nat.add_lt_add_left l 16))] using (z2 rfl).hd j l)
    (fun _ => (z3 rfl).at) (fun _ => (z4 rfl).at) (fun j l => by simpa [Src.ev] using (z5 rfl).hd j l) Z6 Z7 (fun j l => by simpa [Src.ev] using (z8 rfl).hd j l)
    Z9 Y0 Y1 Y2 Y3 (fun j l => by simpa [Src.ev] using (y4 rfl).hd j l) y5 y6 PL).2.2.1
  have ob : b2 s.on = 1 ↔ s.on = true := by cases s.on <;> decide
  simp only [fg, pe, nv s8 w3, ← r5] at acc
  simp only [fg, tm, nv s9 w4, on, ob, ← R.rel.rem] at rem
  have c3 : fld _ 512 64 = _ := (fld_pad (m := 51) (n := 13) (e6 rfl).z).trans (nv s2 r2)
  have c4 : fld _ 576 64 = _ := (fld_pad (m := 56) (n := 8) (e7 rfl).z).trans (nv s3 (by clear * - r1 r2; omega))
  have c5 : fld _ 640 64 = _ := (fld_pad (m := 56) (n := 8) (e8 rfl).z).trans (nv s4 r3)
  have ou := fun j l => R.rel.rel.outs j l
  have fe := box2 C (u := if x.g = 0 then w.ow 0 else zero 64) (v := le 8 s.w ++ le 8 s.cap ++ le 8 s.lmax) (by decide) (by split <;> simp [ou]) (by simp) (by
      rw [(e5 rfl).cp, gate (b := if x.g = 0 then 1 else 0) (A 13 (by decide)) le_rfl fun n l => ?_, (e4 rfl).cp, apply_ite val, val_zero,
        sv S0.2.2.2.2.2.2.2.2.1 (by simp [ou])]
      · simp only [fg]
      obtain ⟨j, b, e⟩ : ∃ j < 128, n = 0 + j ∨ n = 128 + j ∨ n = 256 + j ∨ n = 384 + j := ⟨n % 128, by clear * - l; omega⟩
      rw [← Q.g0 j b]
      rcases e with rfl | rfl | rfl | rfl
      exacts [(e0 rfl).at b, (e1 rfl).at b, (e2 rfl).at b, (e3 rfl).at b])
    ((val_cat (m := 128) (n := 64) (by simp) (val_cat (m := 64) (n := 64) (by simp) (c3 ▸ val_bs _ 512 8) (c4 ▸ val_bs _ 576 8)) (c5 ▸ val_bs _ 640 8)).trans
      (fld_pad (m := 192) (n := 320) (e9 rfl).z).symm) (f0 rfl) (by decide)
  have D0 := box2 C (by decide) ln.1.2.2.2.2.1.le P.len.2.2.1.le ((congrArg val R.rel.fe.2).trans (fe.trans (f1 rfl).cp.symm)) (P.str.2.1.symm.trans (b0 rfl).cp.symm) (b1 rfl) (by decide)
  have D1 := box2 C (by decide) (H_len _).le cw0.1.le (D0.trans (b2' rfl).cp.symm) (cw0.2.trans (b3 rfl).cp.symm) (b4 rfl) (by decide)
  have D2 := box2 C (by decide) (H_len _).le cw1.1.le (D1.trans (b5 rfl).cp.symm) (cw1.2.trans (b6 rfl).cp.symm) (b7 rfl) (by decide)
  have D3 := box2 C (by decide) (H_len _).le ln.1.2.2.2.2.2.1.le (D2.trans (b8 rfl).cp.symm) (kd.trans (f2 rfl).cp.symm) (b9 rfl) (by decide)
  have D4 := box2 C (by decide) R.rel.Dp.1.le ln.1.2.2.2.2.2.1.le (sv t0 (mul_eight_congr R.rel.Dp.1)) (kd.trans (f3 rfl).cp.symm) (f4 rfl) (by decide)
  have B0 := ((C 111 (by decide)).two (by simp [ln]) (H_len _).le (hd_val ln.1.1 s1 (nv s5 ln.2.1) eu (nv acc w1) rem (f6 rfl).z) (D3.trans (c0 rfl).cp.symm)
    (ptag (c1 rfl) pn.1) (by clear * - pn; omega)).2
  have B1 := ((C 112 (by decide)).two (by simp [ln]) ln.1.2.2.2.2.2.2.1.le (hd_val ln.1.2.2.1 s6 (nv s7 ln.2.2) eu' (nv s8 w3) (nv s9 w4) (f7 rfl).z)
    ((congrArg val R.rel.Dp.2.2).trans (D4.trans (f5 rfl).cp.symm)) (ptag (c2' rfl) pn.2) (by clear * - pn; omega)).2
  have eY := sv t2 (mul_eight_congr lm.1.1)
  have vk := vb (C 0 (by decide) 1 56 (le 8 1 ++ s.Y) (by simp [lm]) ((val_cat (m := 64) (n := 384) (by simp) ((val_le ..).trans (g0 rfl).k.symm)
    (eY.trans (g1 rfl).cp.symm)).trans (fld_pad (m := 448) (n := 576) (g2 rfl).z).symm) ((g3 rfl).pad (by decide)) (by decide)).2
  have sb := fun t l => congrArg (8 * ·) (lm.2 t l)
  have top := (seat_back (y := H (two 2 0 (H (vkc s.Y)) s.uw)) C A (by decide) q3 eps (lm.2 3 (by decide)) (sv t7 (sb 3 (by decide))) (seat_back C A (by decide) q2 eps (lm.2 2 (by decide)) (sv t6 (sb 2 (by decide)))
    (seat_back C A (by decide) q1 eps (lm.2 1 (by decide)) (sv t5 (sb 1 (by decide))) (seat_back C A (by decide) q0 eps (lm.2 0 (by decide)) (sv t4 (sb 0 (by decide)))
      ⟨H_len _, box2 C (u := H (vkc s.Y)) (by decide) (H_len _).le lm.1.2.1.le (vk.trans (g4 rfl).cp.symm) (sv t3 (mul_eight_congr lm.1.2.1)) (g5 rfl) (by decide)⟩)))).2
  have U := fun {s y z} h => ad_ok (s := s) (x := y) (z := z) (A 14 (by decide)) h
  have U' := fun {s y z} h => ad_ok (s := s) (x := y) (z := z) (A 15 (by decide)) h
  have h1 := U (by decide) a1; have h2 := U (by decide) a2; have h3 := U (by decide) a3; have h4 := U (by decide) a4; have h5 := U (by decide) a5
  have h6 := U' (by decide) a6; have h7 := U' (by decide) a7; have h8 := U' (by decide) a8; have h9 := U' (by decide) a9; have h10 := U' (by decide) a10
  simp only [num_cp, num_cut (by decide : 51 ≤ 64), num_cut (by decide : 56 ≤ 64), P.v, Q.n.1, s2, s3, s5, s7, u2, u3, u4,
    show fld (ν (bx 11 0)) 1024 51 = _ from nv S0.2.2.2.2.2.1 (R.ins 0 (by decide)).1.2.2.2.2.2, show fld (ν (bx 60 0)) 1024 51 = _ from nv S1.2.2.2.2.2.1 (R.ins 1 (by decide)).1.2.2.2.2.2,
    show fld (ν (bx 105 0)) 1024 51 = _ from nv S0.2.2.2.2.2.2.2.2.2.1 (ou 0 (by decide)).2.1,
    show fld (ν (bx 106 0)) 1024 51 = _ from nv S1.2.2.2.2.2.2.2.2.2.1 (ou 1 (by decide)).2.1] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have bl := R.rel.rel.bal
  have ar : num' ν (sm 14 448) = num' ν (sm 15 0) ∧ num' ν (sm 15 64) = s.w % 2 ^ 51 ∧ num' ν (sm 15 128) = s.cap % 2 ^ 56 ∧ num' ν (sm 15 256) = s.lmax % 2 ^ 56 ∧
    num' ν (sm 15 192) = s.w % 2 ^ 51 := by clear * - h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 bl nm r1 r2 r3; omega
  have ae := V.aes
  simp only [aesB, List.forall_mem_flatMap, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_range] at ae
  refine ⟨⟨⟨F0, F1, ⟨b0 rfl, b1 rfl, b2' rfl, b3 rfl, b4 rfl, b5 rfl, b6 rfl, b7 rfl, b8 rfl, b9 rfl, c0 rfl, c1 rfl, hfl (hp ▸ port_t R.rel.rel.B.2.1 B0), c2' rfl,
      hfl (hp ▸ port_t R.rel.rel.B.2.2 B1), nofun⟩, ⟨a1, a2, a3, a4, a5, a6, a7, hnum ar.1, hnum (by rw [num_cut (by decide), s2, ar.2.1]), nofun⟩,
    ⟨g0 rfl, g1 rfl, g2 rfl, g3 rfl, g4 rfl, g5 rfl, g6 rfl, g7 rfl, g8 rfl, hz ?_, nofun⟩,
    ⟨e0 rfl, e1 rfl, e2 rfl, e3 rfl, e4 rfl, e5 rfl, e6 rfl, e7 rfl, e8 rfl, e9 rfl, f0 rfl, f1 rfl, f2 rfl, f3 rfl, f4 rfl, f5 rfl, f6 rfl, f7 rfl,
      hnum (by rw [num_cut (by decide), s3, ar.2.2.1]), hnum (by rw [num_cut (by decide), s4, ar.2.2.2.1]), nofun⟩,
    ⟨z0 rfl, z1 rfl, z2 rfl, z3 rfl, z4 rfl, z5 rfl, z6 rfl, z7 rfl, z8 rfl, z9 rfl, y1 rfl, y2 rfl, y3 rfl, y4 rfl, hold y5, hold y6, nofun⟩, k0, k1, q0, q1, q2, q3, a8, a9⟩,
    ⟨⟨d0, d1, d2, d3, hnum (by rw [num_cut (by decide), s2, ar.2.2.2.2]), hz P.pid.2.1, hz Z.2.1, hz Z.2.2, hz (by rw [hp, fld_tb, R.sealed.2.1]), nofun⟩, fun i l => hz (Z.1 i l)⟩,
    six_ok (V := sw c w s z) ?_ 0 fun m l => ?_, fun j l b => word_back V.one V.G (fun i l => (ae i l).1) (fun j l i m => ⟨((ae i m).2 j (l.trans (by decide))).1,
      fun r n => ((ae i m).2 j (l.trans (by decide))).2 r (by clear * - l n; omega)⟩) hp (eq_bs lm.1.1 eY ▸ eq_bs lm.1.2.2.1 (sv t8 (mul_eight_congr lm.1.2.2.1)) ▸ R.pc) l⟩, fun b l => ?_, fun j l => ?_⟩
  · rw [gate (A _ (by decide)) le_rfl fun n l => (by simpa [Src.ev, on] using (g7 rfl).hd n l : _ = b2 s.on)]
    refine ite_eq_right_iff.2 fun r => fld_zero fun n l => ?_
    rw [R.seat (ob.1 r), rt] at top
    rw [(g8 rfl).hd n l]; simp [Src.ev, show ν (bx 2 0) n = _ by simpa using fld_bit top l, CharTwo.add_self_eq_zero]
  · have z : ∀ {y : ℕ → F2}, fld y 352 160 = 0 → fld y 352 32 = 0 := fun h => (fld_sub (s := 352) (n := 160) 0 (by decide)).trans (by rw [h]; rfl)
    refine List.rel_append ?_ (List.rel_append (seg_in V.S0) (List.rel_append (seg_in V.S1) ?_)) <;>
      simp only [List.forall₂_cons, SegOk, Option.elim, true_and, s0, s1, c3, c4, c5, s5, acc, rem, z (f6 rfl).z, z (f7 rfl).z, s6, s7, s8, s9, t0, t1, t2, t3, t4, t5, t6,
        t7, t8, t9, tm, List.forall₂_nil_left_iff, and_true] <;> clear * - r1 r2 r3 w2 w5 <;> omega
  · have l : m < 10176 := l
    clear * - l V R hp lm lk n1 n2 n3 n4 n5 u1
    rw [zero_add, hp, tb, R.sealed.2.2 m l, b2_xor, stream_eq_fast, Fast.stream, bits_at _ (by omega) (by omega), stream_ok V.W (sponge_out (d := z.ke ++ zero (64 - z.ke.length) ++ z.nu) (by omega)
      (fun n a b => by have := n5.hd (n - 1088) (by omega); rwa [Nat.add_sub_cancel' a] at this) (by simp [lm]) (val_cat (m := 512) (n := 512) (by simp [lm])
        (by rw [val_append, val_zero]; exact (sv u1 (mul_eight_congr lm.1.2.2.2.1)).trans (fld_pad (m := 256) (n := 256) n1.z).symm)
        (((vb (R.sealed.1.symm.trans (le_bs ..))).trans (hp ▸ n2.cp.symm)).trans (fld_pad (m := 256) (n := 256) n3.z).symm)) (n4.pad (by omega)) (by omega)) lk _ (by omega) _ (by omega),
      show 64 * (m % 1088 / 64) + m % 64 = m % 1088 by omega, add_right_comm, two, CharTwo.add_self_eq_zero, zero_add, tb]
  · clear * - mx l p0 p1
    cases e : isPath b
    · rw [selP, e]; exact (mx b ⟨l, by rw [e]; rfl⟩).cp
    · rw [selP, e, Bool.true_and]
      simp only [isPath, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨t, u, rfl | rfl⟩ : ∃ t < 40, b = 7 + 9 + t ∨ b = 56 + 9 + t := ⟨if b < 56 then b - 16 else b - 65, by split <;> omega⟩
      exacts [by rw [if_pos (c := _ < 56) (by omega), Nat.add_sub_cancel_left]; exact p0 t u, by rw [if_neg (c := _ < 56) (by omega), Nat.add_sub_cancel_left]; exact p1 t u]
  · interval_cases j; exacts [⟨i0, j0⟩, ⟨i1, j1⟩]
end ByteValidator
