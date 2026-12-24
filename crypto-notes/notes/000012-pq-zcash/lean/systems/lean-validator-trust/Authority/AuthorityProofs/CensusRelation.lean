import Authority.AuthorityProofs.RowsInterface
import Authority.AuthorityProofs.AesRows
/-! The constraints found by the second check of the tables (ApprovalTables/Census.lean) imply RelSeat, the relation for plans, accounts and seats. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option exponentiation.threshold 600
namespace ByteValidator
structure PubsBits (P : ℕ → F2) (x : Stmt) : Prop where
  n : fld P 3200 64 = x.l ∧ x.l < 2 ^ 25 ∧ x.fee < 2 ^ 51
  g0 : ∀ j < 128, P (3840 + j) = if x.g = 0 then 1 else 0
  g1 : (∀ j < 16, P (3968 + j) = if x.g = 0 then 1 else 0) ∧ (P (3968 + 16) = if x.R ≤ x.g then 1 else 0) ∧ ∀ j < 17, P (3968 + (64 + j)) = 0
  g2 : (∀ j < 32, P (4096 + j) = if x.g = 0 then 1 else 0) ∧ ∀ j < 32, P (4096 + (64 + j)) = 0
theorem pubs2_ok {x : Stmt} (f : Stmt.Fits {x with stub := zero 420}) : PubsBits (tb (val x.pubs)) x := by
  obtain ⟨a, b, -⟩ := f
  simp only [List.map_cons, List.cons.injEq] at a b
  obtain ⟨b0, -, -, b3, b4, -, -, -, -, -, -, -, -, b13, b14, b15, -⟩ := b
  obtain ⟨L, hL, eL⟩ : ∃ L : List Str, x.pubs = L.flatten ∧ L = _ := ⟨_, rfl, rfl⟩
  have k := flat_fld L
  rw [show L.map List.length = [32, 32, 32, 64, 64, 64, 64, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16] by simp [eL, zf, b0, b3, b4, b13, b14, b15], ← hL, eL] at k
  generalize tb (val x.pubs) = P at k
  have w : ∀ {s N}, fld P s 128 = val (le 16 N) → ∀ j < 128, P (s + j) = tb (N % 256 ^ 16) j := fun h j l => by rw [← tb_fld (y := P) l, h, val_le]
  have k0 := w (s := 3840) (k 15); have k1 := w (s := 3968) (k 16); have k2 := w (s := 4096) (k 17)
  refine ⟨⟨(fld_sub (s := 3200) (n := 128) 0 (by omega)).trans (by rw [show fld P 3200 128 = val (le 16 x.l) from k 10, val_le]; omega), by omega, by omega⟩,
    fun j l => (k0 j l).trans ?_, ⟨fun j l => (k1 j (by omega)).trans ?_, (k1 16 (by omega)).trans ?_, fun j l => (k1 _ (by omega)).trans ?_⟩,
    fun j l => (k2 j (by omega)).trans ?_, fun j l => (k2 _ (by omega)).trans ?_⟩ <;> split_ifs <;> (try revert j) <;> decide +kernel
theorem bit_fld {y s n j} (h : j < n) : (fld y s n).testBit j = true ↔ y (s + j) = 1 := by rw [← tb_fld (y := y) h, tb]; cases (fld y s n).testBit j <;> decide
/-- The step of the seat, on bits: Z the AND row, D the place, X, X' the words of B, B', t the mask. -/
theorem step_ok {Z D X X' t : ℕ → F2} {f s : F2} (A : And8 Z) (z0 : ∀ j < 32, Z (0 + j) = f) (z1 : ∀ j < 16, Z (512 + j) = X' (320 + j))
    (z2 : ∀ j < 16, Z (528 + j) = X' (336 + j) + t (1024 + j)) (z3 : ∀ j < 16, Z (64 + j) = D (512 + j)) (z4 : ∀ j < 16, Z (80 + j) = D (512 + j))
    (z5 : ∀ j < 16, Z (96 + j) = D 532) (z6 : ∀ j < 16, Z (576 + j) = ∑ i ∈ range j, D (512 + i)) (z7 : ∀ j < 16, Z (592 + j) = X' (320 + j) + Z (1024 + j))
    (z8 : ∀ j < 16, Z (608 + j) = X' (336 + j) + ((if j < 15 then X' (337 + j) else 0) + (Z (1040 + j) + if j < 15 then Z (1041 + j) else 0)))
    (z9 : ∀ j < 16, Z (128 + j) = f) (y0 : Z 144 = s) (y1 : ∀ j < 16, Z (640 + j) = X' (336 + j)) (y2 : Z 656 = D 532)
    (y3 : ∀ j < 16, X (320 + j) = D (512 + j) + (Z (1024 + j) + X' (320 + j))) (y4 : ∀ j < 16, X (336 + j) = Z (1120 + j) + (Z (1040 + j) + X' (336 + j)))
    (y5 : ∀ j < 32, Z (1088 + j) = 0) (y6 : ∀ j < 17, Z (1152 + j) = 0) (pl : ∀ d < 5, D (528 + d) = ∑ n ∈ range 16, tb (n + 16) d * D (512 + n)) :
    (f = 1 → fld X' 336 16 = 0) ∧ (f = 0 → ∀ i, (fld X' 320 16).testBit i = true → (fld X 320 16).testBit i = true) ∧
    fld X 336 16 = (if f = 1 then fld t 1024 16 else fld X' 336 16) / (if D 532 = 1 then 2 else 1) ∧
    (D 532 = 1 → s = 0 ∧ (f = 0 → (fld X' 320 16).testBit (fld D 528 4) = false) ∧ (fld X 320 16).testBit (fld D 528 4) = true) := by
  have a : ∀ o j, o + j < 512 → Z (1024 + o + j) = Z (o + j) * Z (512 + o + j) := fun o j l => by simpa only [add_assoc] using A _ l
  have a0 : ∀ j < 16, Z (1024 + j) = f * X' (320 + j) := fun j l => (a 0 j (by omega)).trans (by rw [z0 j (by omega), z1 j l])
  have a1 : ∀ j < 16, Z (1040 + j) = f * (X' (336 + j) + t (1024 + j)) := fun j l => (a 16 j (by omega)).trans (by rw [← z0 (16 + j) (by omega), z2 j l, zero_add])
  have np : ∀ j < 16, D (512 + j) * (X' (320 + j) + f * X' (320 + j)) = 0 := fun j l => by
    rw [← a0 j l, ← z7 j l, ← z4 j l, ← a 80 j (by omega), ← y5 (16 + j) (by omega), ← add_assoc]
  refine ⟨fun e => fld_zero fun j l => ?_, fun e i h => ?_, ?_, fun on => ?_⟩
  · rw [← y6 j (by omega), a 128 j (by omega), z9 j l, y1 j l, e, one_mul]
  · have l : i < 16 := not_le.mp fun l => by rw [Nat.testBit_lt_two_pow ((fld_lt ..).trans_le (Nat.pow_le_pow_right (by decide) l))] at h; exact nomatch h
    have := np i l
    rw [bit_fld l] at h ⊢
    rw [y3 i l, a0 i l]; rw [e, h] at this ⊢; simpa using this
  · have r : fld (fun j => Z (1040 + j) + X' (336 + j)) 0 16 = if f = 1 then fld t 1024 16 else fld X' 336 16 := by
      have k : ∀ f a b : F2, (f = 1 → f * (a + b) + a = b) ∧ (f ≠ 1 → f * (a + b) + a = a) := by decide
      split <;> refine fld_ext fun j l => ?_ <;> simp only [zero_add, a1 j l]
      exacts [(k ..).1 ‹_›, (k ..).2 ‹_›]
    have b : ∀ j < 16, X (336 + j) = D 532 * Z (608 + j) + (Z (1040 + j) + X' (336 + j)) := fun j l => by rw [y4 j l, a 96 j (by omega), z5 j l]
    have k : ∀ a b c d : F2, 1 * (a + (b + (c + d))) + (c + a) = d + b := by decide
    rw [← r]
    split
    · rename_i on
      have := fld_lt (fun j => Z (1040 + j) + X' (336 + j)) 0 16
      rw [fld_pad (s := 336) (m := 15) (n := 1) (fld_zero fun j l => by rw [Nat.lt_one_iff.mp l, add_zero, b 15 (by omega), z8 15 (by omega), on, k]; rfl),
        fld_ext (y' := fun j => Z (1040 + j) + X' (336 + j)) (t := 0 + 1) fun j l => by
          rw [b j (by omega), z8 j (by omega), on, k, if_pos l, if_pos l]; simp only [zero_add, ← add_assoc], fld_sub (n := 16) 1 (by omega)]
      omega
    · exact (fld_ext fun j l => by rw [b j l, (by decide : ∀ p : F2, p ≠ 1 → p = 0) (D 532) ‹_›, zero_mul, zero_add, zero_add]).trans (Nat.div_one _).symm
  · obtain ⟨i, l, q⟩ := (onehot (e := fun i => D (512 + i)) (n := 16) fun j l => by rw [← z6 j l, ← z3 j l, ← a 64 j (by omega), y5 j (by omega)]).2
      (((sum_congr rfl fun n m => by rw [(by decide +kernel : ∀ n < 16, tb (n + 16) 4 = 1) n (mem_range.1 m), one_mul]).symm.trans (pl 4 (by omega)).symm).trans on)
    have e : D (512 + i) = 1 := by simpa [l] using q fun n => if n = i then 1 else 0
    have := np i l
    rw [show fld D 528 4 = i from (fld_k (w := i + 16) fun d m => (pl d (by omega)).trans (q _)).trans (by omega), ← Bool.not_eq_true, bit_fld l, bit_fld l, y3 i l, a0 i l, e]
    rw [e, one_mul] at this
    refine ⟨?_, fun z => by rw [z, zero_mul, add_zero] at this; rw [this]; decide, by rw [add_comm (f * _), this, add_zero]⟩
    rw [← y6 16 (by omega), A 144 (by omega), y0, y2, on, mul_one]
variable {ν : Row → ℕ → F2} {Kn : Str → Prop} {c : Cfg} {x : Stmt}
theorem Holds.hd {n r s l} (h : Holds ν (n, .cp r s :: l)) (j) (m : j < n) : ν r (s + j) = (l.map (·.ev ν j)).sum := c2 (h j m)
theorem place_ok {d} (h : ev ν (placeF d) = 0) : ν (bx 2 3) (528 + d) = ∑ n ∈ range 16, tb (n + 16) d * ν (bx 2 3) (512 + n) := by
  have e : ∀ n (f : ℕ → F2), ((List.range n).map f).sum = ∑ i ∈ range n, f i := fun _ _ => rfl
  simp only [placeF, ev, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, filter_sum, e] at h
  exact (c2 h).trans (sum_congr rfl fun n _ => by rw [tb, b2]; split <;> simp)
def wit (ν : Row → ℕ → F2) : Wit := ⟨bs (ν (bx 111 0)) 0 32, bs (ν (bx 111 0)) 320 24, bs (ν (bx 112 0)) 0 32, bs (ν (bx 112 0)) 320 24, bs (ν (bx 108 0)) 0 64,
    bs (ν (bx 113 0)) 512 64, bs (ν (bx 112 0)) 512 64, fld (ν (bx 111 0)) 256 64, fld (ν (bx 112 0)) 256 64, fun j => bs (ν (bx (105 + j) 0)) 0 64,
    fun j => fld (ν (bx (105 + j) 0)) 1024 51, fun j => inw ν (7 + 49 * j)⟩
def seat (ν : Row → ℕ → F2) : Seat := ⟨fun j => bs (ν (bx (7 + 49 * j) 0)) 0 32, fld (ν (bx 107 0)) 512 64, fld (ν (bx 107 0)) 576 64, fld (ν (bx 107 0)) 640 64,
  fld (ν (bx 111 0)) 320 16, fld (ν (bx 111 0)) 336 16, fld (ν (bx 112 0)) 320 16, fld (ν (bx 112 0)) 336 16, fld (ν (bx 2 0)) 1024 16, fld (ν (bx 2 3)) 528 4,
  bs (ν (bx 114 0)) 0 64, bs (ν (bx 2 0)) 0 64, bs (ν (bx 2 0)) 512 64, bs (ν (bx 0 3)) 512 48, bs (ν (bx 1 0)) 512 64, bs (ν (ar 59)) 0 32, ν (bx 2 3) 532 = 1⟩
theorem u_eq {y : ℕ → F2} (h : fld y 352 160 = 0) : bs y 320 24 = le 2 (fld y 320 16) ++ le 2 (fld y 336 16) ++ zero 20 :=
  (eq_bs (by simp) (val_cat (m := 32) (n := 160) (by simp) (val_cat (m := 16) (n := 16) (by simp) (val_bs y 320 2) (val_bs y 336 2)) ((val_zero _).trans h.symm))).symm
variable (P : Pubs (ν .pub) c x) (B : ∀ b < 118, Box Kn (ν (bx b 0)) (ν (bx b 3))) (A : ∀ r < 29, And8 (ν (an r)))
include B A
theorem seat_up {j b y} (l : j < 4) (F : ∀ f ∈ seatF j b, Holds ν f) (h : ClimbsAt Kn (seat ν).ps y j (bs (ν (bx b 0)) 1088 64)) :
    ClimbsAt Kn (seat ν).ps y (j + 1) (bs (ν (bx (3 + j) 0)) 1088 64) := by
  simp only [seatF, List.forall_mem_cons] at F
  obtain ⟨a, e⟩ := (B (3 + j) (by omega)).1.two (bs_len ..).le (bs_len ..).le (val_bs _ 0 64) (val_bs _ 512 64) (F.2.2.2.2.1.pad (by omega)) (by omega)
  have k : ∀ s o u : F2, (s = 1 → u + s * (o + u) = o) ∧ (¬ s = 1 → o + s * (o + u) = o) := by decide
  have g : ∀ n < 512, ν (an j) (1024 + n) = ν (bx 2 3) (528 + j) * (ν (bx b 0) (1088 + n) + ν (bx (3 + j) 3) (512 + n)) := fun n m => by
    rw [A j (by omega) n m, F.2.1.hd n m, ← zero_add n, F.1.hd n m]; simp [Src.ev]
  refine ⟨_, _, bs_len .., bs_len .., a, e.symm, (congrArg (ClimbsAt Kn _ y j) ?_).mp h⟩
  split <;> rename_i t <;> rw [show (seat ν).ps.testBit j = true ↔ _ from bit_fld l] at t <;> refine bs_ext (fld_ext fun n m => ?_)
  · rw [F.2.2.2.1.hd n m]; simpa [Src.ev, g n m] using ((k ..).1 t).symm
  · rw [F.2.2.1.hd n m]; simpa only [Src.ev, g n m, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using ((k ..).2 t).symm
include P
theorem rel' {po} (F : ∀ f ∈ inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ balF)), Holds ν f) (hp : ν .port = tb po)
    (hy : x.p = 1 → ∀ h a i s, ν (.cell h a i s true) = ν (.cell h a i s false))
    (rd : ∀ j < 2, ∀ f < x.e, fld (ν (bx (7 + 49 * j + 9) 3)) 496 12 ≤ f → ∀ A B : Str, A.length ≤ 64 → B.length ≤ 64 → val A = fld (ν (bx (7 + 49 * j + 7) 0)) 0 512 →
      val B = fld (ν (bx (7 + 49 * j + 7) 0)) 512 512 → Absent Kn (x.recs.getD f []) (name (H (two 10 f A B)))) : Rel c Kn x (portsOf po) (wit ν) := by
  simp only [List.forall_mem_append] at F
  obtain ⟨F0, F1, G, Fb⟩ := F
  have I := fun j (l : j < 2) => input (o := 7 + 49 * j) (a := 5 + 4 * j) P B A l (by omega) (by omega) (by interval_cases j; exacts [F0, F1]) hp hy (rd j l)
  simp only [planF, List.forall_mem_cons] at G
  obtain ⟨a0, a1, b0, b1, b2, c0, c1, c2, d0, d1, e0, e1, e2, f0, f1, -⟩ := G
  let v := wit ν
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
  exact ⟨fun j l => (I j l).1, fun j l => (I j l).2.1, fun j l => (I j l).2.2.1, fun p j l => (I j l).2.2.2.1 p,
    fun j l => ⟨bs_len .., fld_lt .., (I j l).2.2.2.2.2⟩, bal P A Fb, ⟨by simp [wit], fld_lt .., fld_lt ..⟩,
    by simp only [List.forall_mem_cons]; exact ⟨D0.1, D1.1, D2.1, D3.1, B0.1, B1.1, nofun⟩,
    (le_bs ..).trans ((bs_ext (hp ▸ e2.cp.symm)).trans B0.2.symm), (le_bs ..).trans ((bs_ext (hp ▸ f1.cp.symm)).trans B1.2.symm)⟩
theorem rel2 {q pc} {Lk : Str → Str → Str → Prop} (Q : PubsBits (ν .pub) x) (R : Rel c Kn x q (wit ν)) (Fb : ∀ f ∈ balF, Holds ν f) (F : ∀ f ∈ factsSeat, Holds ν f)
    (pl : ∀ d < 5, ev ν (placeF d) = 0) (L : Lk (seat ν).k (seat ν).Y pc) : RelSeat c Kn Lk x q pc (wit ν) (seat ν) := by
  simp only [factsSeat, balF, List.forall_mem_append] at F Fb
  obtain ⟨G, E, S, a0, a1, s0, s1, s2, s3, d0, d1⟩ := F
  simp only [keyG, feF, stepF, List.forall_mem_cons] at G E S
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, -⟩ := G
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, -⟩ := E
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, y1, y2, y3, y4, y5, y6, -⟩ := S
  have kd : val (wit ν).kd = fld (ν (bx 2 0)) 1088 512 := (val_bs ..).trans f2.cp
  have p1 := fun j l => (congrArg _ (add_assoc 3968 64 j)).trans (Q.g1.2.2 j l)
  have p2 := fun j l => (congrArg _ (add_assoc 4096 64 j)).trans (Q.g2.2 j l)
  obtain ⟨t0, t1, t2, t3⟩ := step_ok (X := ν (bx 111 0)) (X' := ν (bx 112 0)) (D := ν (bx 2 3)) (t := ν (bx 2 0)) (A 14 (by omega))
    (fun j l => (z0.at l).trans (Q.g2.1 j l)) (fun j l => by simpa [Src.ev, p2 j (by omega)] using z1.hd j l)
    (fun j l => by simpa [Src.ev, show ν .pub (4176 + j) = 0 from (congrArg _ (add_assoc 4160 16 j)).trans (p2 _ (by omega))] using z2.hd j l)
    (fun _ => z3.at) (fun _ => z4.at) (fun j l => by simpa [Src.ev] using z5.hd j l) (fun j l => by simpa [Src.ev] using z6.hd j l)
    (fun j l => by simpa [Src.ev] using z7.hd j l) (fun j l => by simpa [Src.ev] using z8.hd j l) (fun j l => (z9.at (by omega)).trans (Q.g1.1 j l))
    ((z9.at (j := 16) (by omega)).trans Q.g1.2.1) (fun j l => by simpa [Src.ev, p1 j (by omega)] using y1.hd j l)
    (by simpa [Src.ev, show ν .pub 4048 = 0 from p1 16 (by omega)] using y2.hd 0 one_pos) (fun j l => by simpa [Src.ev] using y3.hd j l)
    (fun j l => by simpa [Src.ev] using y4.hd j l) y5.hd y6.hd fun d l => place_ok (pl d l)
  have tm := fld_lt (ν (bx 2 0)) 1024 16
  refine ⟨R, fun j l _ => ⟨bs_len .., ?_⟩, ?_, ?_, ⟨⟨u_eq f6.z, u_eq f7.z⟩, fld_lt .., fld_lt .., fld_lt .., fld_lt .., tm⟩, ⟨bs_len .., ?_⟩, ⟨bs_len .., bs_len .., ?_⟩,
    fun e => t0 (if_pos e), fun e => t1 (if_neg e), t2.trans (by simp [seat]), fun on => ?_⟩
  · have a : ∀ f ∈ akF (7 + 49 * j), Holds ν f := by interval_cases j; exacts [a0, a1]
    simp only [akF, List.forall_mem_cons] at a
    exact ((B (7 + 49 * j) (by omega)).1.two (by simp [seat]) (bs_len ..).le ((val_bs ..).trans (fld_pad (m := 256) (n := 256) a.1.z).symm)
      (kd.trans a.2.1.cp.symm) (a.2.2.1.pad (by omega)) (by omega)).imp_right fun q => (bs_ext a.2.2.2.1.cp).trans q.symm
  · refine ((B 107 (by omega)).1.two (by split <;> simp [wit]) (by simp) ?_ ((val_cat (m := 128) (n := 64) (by simp) (val_cat (m := 64) (n := 64) (by simp)
      (val_bs _ 512 8) (val_bs _ 576 8)) (val_bs _ 640 8)).trans (fld_pad (m := 192) (n := 320) e9.z).symm) (f0.pad (by omega)) (by omega)).imp_right
      fun q => (bs_ext f1.cp).trans q.symm
    rw [e5.cp, gate (b := if x.g = 0 then 1 else 0) (A 13 (by omega)) le_rfl fun n l => ?_, e4.cp]
    · split <;> simp [wit, val_bs]
    obtain ⟨j, b, e⟩ : ∃ j < 128, n = 0 + j ∨ n = 128 + j ∨ n = 256 + j ∨ n = 384 + j := ⟨n % 128, by omega⟩
    rw [← Q.g0 j b]
    rcases e with rfl | rfl | rfl | rfl
    exacts [e0.at b, e1.at b, e2.at b, e3.at b]
  · have v := fun {s y z} h => ad_ok (s := s) (x := y) (z := z) (A 15 (by omega)) h
    have b0 := v (by omega) Fb.2.2.2.2.2.2.1; have b1 := v (by omega) d0; have b2 := v (by omega) d1
    have b3 := (Fb.2.2.2.2.2.2.2 _ (.tail _ (.head _))).num; have b4 := f8.num; have b5 := f9.num
    simp only [num_cp, num_cut (by omega : 51 ≤ 64), num_cut (by omega : 56 ≤ 64), P.v, Q.n.1] at b0 b1 b2 b3 b4 b5
    have c0 : fld _ 512 64 = _ := fld_pad (m := 51) (n := 13) e6.z
    have c1 : fld _ 576 64 = _ := fld_pad (m := 56) (n := 8) e7.z
    have c2 : fld _ 640 64 = _ := fld_pad (m := 56) (n := 8) e8.z
    have := Q.n; have := fld_lt (ν (bx 105 0)) 1024 51; have := fld_lt (ν (bx 107 3)) 512 56; have := fld_lt (ν (bx 107 3)) 640 56
    simp only [wit, seat, add_zero]
    omega
  · exact ((B 114 (by omega)).1.two (bs_len ..).le (bs_len ..).le (val_bs ..) (kd.trans f3.cp.symm) (f4.pad (by omega)) (by omega)).imp_right
      fun q => (bs_ext f5.cp).trans q.symm
  · exact ((B 2 (by omega)).1.two (i := 1 * 2 ^ 40 + fld (ν (bx 2 0)) 1024 16) (bs_len ..).le (bs_len ..).le (val_bs ..) (val_bs ..)
      ((fld_add _ 1024 16 48).trans (by rw [show fld (ν (bx 2 0)) (1024 + 16) 48 = _ from g6.k, padw]; omega)) (by omega)).imp_right fun q => (bs_ext f2.cp).trans q.symm
  · replace on := of_decide_eq_true on
    obtain ⟨u0, u1, u2⟩ := t3 on
    have vk := (B 0 (by omega)).1 1 56 (le 8 1 ++ (seat ν).Y) (by simp [seat]) ((val_cat (m := 64) (n := 384) (by simp) ((val_le ..).trans g0.k.symm)
      ((val_bs ..).trans g1.cp.symm)).trans (fld_pad (m := 448) (n := 576) g2.z).symm) (g3.pad (by omega)) (by omega)
    have kp := (B 1 (by omega)).1.two (a := H (vkc (seat ν).Y)) (b := (seat ν).uw) (H_len _).le (bs_len ..).le
      ((congrArg val vk.2).trans ((val_bs ..).trans g4.cp.symm)) (val_bs ..) (g5.pad (by omega)) (by omega)
    refine ⟨not_le.mp fun l => one_ne_zero ((if_pos l).symm.trans u0), fld_lt _ _ 4, fun e => u1 (if_neg e), u2, ⟨bs_len .., bs_len .., vk.1, kp.1⟩, ?_, bs_len .., L⟩
    rw [show (seat ν).rt = bs (ν (bx (3 + 3) 0)) 1088 64 from bs_ext (fld_ext fun n l => ?_)]
    · exact seat_up B A (by omega) s3 (seat_up B A (by omega) s2 (seat_up B A (by omega) s1 (seat_up B A (by omega) s0 kp.2)))
    have := g8.hd n l
    rw [gate0 (A 4 (by omega)) le_rfl (fun j l => by simpa [Src.ev, on] using g7.hd j l) g9.z l] at this
    exact (c2 (by simpa [Src.ev] using this.symm)).symm
end ByteValidator
