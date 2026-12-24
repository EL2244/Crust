import Acceptance.AcceptanceProofs.CensusClauses
import Validator.ValidatorProofs.LeafDecode
/-! Rows give the clauses of RelFull. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1100
set_option maxRecDepth 4000
namespace ByteValidator
variable {ν : Row → ℕ → F2} {c : Cfg} {x : Stmt} {po : ℕ} {hm : Str}
def Gap.Ok (r : Gap) (u y : Str) : Prop := (∀ t < 4, (r.k t).length = 32) ∧ r.t < 3 ∧ r.x < 342 ∧ (val (r.k r.t) < val y ∧ val y < val (r.k (r.t + 1))) ∧
  (∀ t < 19, (r.p t).2.length = 64) ∧ climb 25 r.p (H (frame 24 0 r.leaf)) 19 = if r.x < ntops u then topAt u r.x else padN 19
theorem fm (y s n) : fld y s n % 2 ^ n = fld y s n := Nat.mod_eq_of_lt (fld_lt ..)
theorem take31 : moreD.take 31 = moreD.take 12 ++ (dumF 7 8 ++ (dumF 56 12 ++ (ad 15 192 [.cut (bx 107 0) 576 56] [.cut (bx 107 3) 576 56] ++
    (List.range 9).map fun q => cpy 1600 (bx (118 + (q + 1)) 0) 0 (bx (118 + q) 3) 0))) := rfl
theorem pad_ok (W : ∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = outOf (ν (bx (118 + q) 0)) 1600 j) (N : ∀ f ∈ moreD.take 12, Holds ν f)
    (lk : ∀ q < 9, Holds ν (cpy 1600 (bx (118 + (q + 1)) 0) 0 (bx (118 + q) 3) 0)) {m} (l : m < 10176) :
    b2 (stream (two 22 1 (bs (ν (bx 118 0)) 0 32) (bs (ν (bx 118 0)) 512 32)) m) = ν (bx (118 + m / 1088) 3) (m % 1088) := by
  simp only [moreD, List.cons_append, List.take_succ_cons, List.forall_mem_cons] at N
  obtain ⟨-, n1, -, n3, n4, n5, -⟩ := N
  rw [stream_eq_fast, Fast.stream, bits_at _ (by omega) (by omega), show 64 * (m % 1088 / 64) + m % 64 = m % 1088 by omega, two]
  exact (stream_ok W (sponge_out (by omega) (fun n a b => by have := n5.hd (n - 1088) (by omega); rwa [Nat.add_sub_cancel' a] at this) (by simp [zf])
    (val_cat (m := 512) (n := 512) (by simp [zf]) ((val_zf ..).trans ((val_bs _ 0 32).trans (fld_pad (m := 256) (n := 256) n1.z).symm))
      ((val_bs _ 512 32).trans (fld_pad (m := 256) (n := 256) n3.z).symm)) (n4.pad (by omega)) (by omega)) lk _ (by omega) _ (by omega)).symm
theorem full_of (P : Pubs (ν .pub) c x) (Q : PubsBits (ν .pub) x) (B : ∀ b < 118, Box (fun _ => True) (ν (bx b 0)) (ν (bx b 3))) (A : ∀ r < 29, And8 (ν (an r)))
    (hp : ν .port = tb po) (hy : x.p = 1 → ∀ h a i s, ν (.cell h a i s true) = ν (.cell h a i s false))
    (W : ∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = outOf (ν (bx (118 + q) 0)) 1600 j)
    (F : ∀ f ∈ inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ balF)), Holds ν f) (F2 : ∀ f ∈ factsSeat, Holds ν f) (F3 : ∀ f ∈ factsWide, Holds ν f)
    (pl : ∀ d < 5, ev ν (placeF d) = 0) (S : ∀ l ∈ sixB swS 0, ev ν l = 0) (pc : le 112 (po / 2 ^ 13568) = lk hm (seat ν).k (seat ν).Y)
    (y1 : x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0)
    (rd : ∀ j < 2, ∀ f < x.e, fld (ν (bx (7 + 49 * j + 9) 3)) 496 12 ≤ f → ∀ A B : Str, A.length ≤ 64 → B.length ≤ 64 → val A = fld (ν (bx (7 + 49 * j + 7) 0)) 0 512 →
      val B = fld (ν (bx (7 + 49 * j + 7) 0)) 512 512 → Absent (fun _ => True) (x.recs.getD f []) (name (H (two 10 f A B))) ∧
        ∃ r : Gap, r.Ok (x.recs.getD f []) (name (H (two 10 f A B)))) : ∃ z, RelFull c hm x po (wit ν) (seat ν) z := by
  have r1 := fun j l f a b S U d e g h => (rd j l f a b S U d e g h).1
  have R := rel2 (Lk := fun _ _ _ => True) (pc := []) P B A Q (rel' P B A F hp hy r1) (fun f m => F f (by simp only [List.mem_append, m, or_true])) F2 pl trivial
  have Fi : ∀ j < 2, ∀ f ∈ inF j (7 + 49 * j) (5 + 4 * j), Holds ν f := fun j l f m => F f (by
    interval_cases j; exacts [List.mem_append_left _ m, List.mem_append_right _ (List.mem_append_left _ m)])
  have ky := fun j (l : j < 2) => key_ok P B A (by omega) (by omega) (Fi j l) (input P B A l (by omega) (by omega) (Fi j l) hp hy (r1 j l)).2.2.2.2.1.2
  choose pa p1 p2 using fun j => show ∃ p : ℕ → Bool × Str, (∀ i, (p i).2.length = 64) ∧ (j < 2 → ((wit ν).ins j).real = true →
      climb 23 p (wd (((wit ν).ins j).o.cm c) ((wit ν).ins j).b) 40 = x.rt) by
    by_cases h : j < 2 ∧ ((wit ν).ins j).real = true
    exacts [(R.rel.real j h.1 h.2).2.2.2.1.path.imp fun p u => ⟨u.1, fun _ _ => u.2 p fun _ _ => rfl⟩,
      ⟨fun _ => (false, zero 64), fun _ => rfl, fun a b => absurd ⟨a, b⟩ h⟩]
  have := Nonempty.intro idle
  choose! ga g1 using fun j f (l : j < 2) (re : ((wit ν).ins j).real = true) (a : ((wit ν).ins j).b ≤ f) (b : f < x.e) =>
    (rd j l f b a _ _ (by simp [Note.kx, P.len.1]) (by simp [wd, Note.cm]) (ky j l re).2.1 (ky j l re).2.2).2
  simp only [factsSeat, factsWide, List.forall_mem_append] at F2 F3
  obtain ⟨G, E, S', a0, a1, s0, s1, s2, s3, -⟩ := F2
  obtain ⟨N, T⟩ := F3
  simp only [take31, List.forall_mem_append, List.forall_mem_map, List.mem_range] at N
  obtain ⟨N, d0, d1, ca, lk⟩ := N
  have pd := @pad_ok _ W N lk
  simp only [keyG, feF, stepF, moreD, moreT, List.cons_append, List.take_succ_cons, List.forall_mem_cons] at G E S' N T
  obtain ⟨g0, g1', g2, g3, g4, g5, -, g7, g8, g9, -⟩ := G
  obtain ⟨-, -, -, -, -, -, e6, e7, e8, -, -, -, f2, -, -, -, f6, f7, -⟩ := E
  obtain ⟨z0, z1, -, z3, -, -, z6, -, -, -, -, -, y3, -, y5, -⟩ := S'
  obtain ⟨n0, -, n2, -⟩ := N
  obtain ⟨-, t0, -, t1, t2, -, -, -, t3, -⟩ := T
  obtain ⟨h0, h1⟩ := hot (D := ν (bx 2 3)) (fun j l => by
    have := A 14 (by omega) (64 + j) (by omega)
    rw [← add_assoc, ← add_assoc, y5.hd j (by omega), z3.at l, z6.hd j l] at this
    simpa [Src.ev] using this.symm) fun d l => place_ok (pl d l)
  have pe : (seat ν).pe = fld (ν (bx 2 3)) 512 16 := by rw [h0]; simp [Seat.pe, seat]
  have nu : le 32 (po / 2 ^ 3072) = bs (ν (bx 118 0)) 512 32 := (le_bs ..).trans (bs_ext (hp ▸ n2.cp.symm))
  refine ⟨⟨bs (ν (bx 118 0)) 0 32, bs (ν (bx 118 0)) 512 32, fun t => bs (ν (bx (3 + t) 3)) 512 64, pa, ga⟩, R,
    fun j l => ⟨⟨bs_len .., bs_len .., bs_len .., bs_len .., fld_lt .., fld_lt ..⟩, bs_len .., ?_, ?_, fun t _ => p1 j t, p2 j l⟩, fun j l re f a b => g1 j f l re a b, y1,
    ⟨?_, (fld_pad (m := 51) (n := 13) e6.z).trans_lt (fld_lt ..), (fld_pad (m := 56) (n := 8) e8.z).trans_lt (fld_lt ..), ?_, ?_, fun u => h1 (of_decide_eq_false u)⟩,
    ⟨by simp [seat], fun _ _ => bs_len ..⟩, fun on => ?_, pc, nu, (fld_tb ..).symm.trans (hp ▸ t3.z), fun m l => ?_⟩
  · have a : ∀ f ∈ akF (7 + 49 * j), Holds ν f := by interval_cases j; exacts [a0, a1]
    simp only [akF, List.forall_mem_cons] at a
    exact (bs_ext a.2.2.2.1.cp).trans ((B (7 + 49 * j) (by omega)).1.two (by simp [seat]) (bs_len ..).le ((val_bs ..).trans (fld_pad (m := 256) (n := 256) a.1.z).symm)
      (((val_bs ..).trans f2.cp).trans a.2.1.cp.symm) (a.2.2.1.pad (by omega)) (by omega)).2.symm
  · interval_cases j; exacts [dum_ok P A (by omega) d0 t0, dum_ok P A (by omega) d1 t1]
  · have b0 := ad_ok (A 15 (by omega)) (by omega) ca; have b1 := t2.num
    simp only [num_cut (by omega : 51 ≤ 64), num_cut (by omega : 56 ≤ 64)] at b0 b1
    have c0 : fld _ 512 64 = _ := fld_pad (m := 51) (n := 13) e6.z
    have c1 : fld _ 576 64 = _ := fld_pad (m := 56) (n := 8) e7.z
    have := fld_lt (ν (bx 107 0)) 576 56; have := fld_lt (ν (bx 107 3)) 576 56
    simp only [seat]
    omega
  · have : fld _ _ 16 = _ := fld_add (ν (bx 2 0)) 1024 1 15
    have := n0.k
    simp only [seat]
    omega
  · refine (fld_k fun j l => ?_).trans (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (pe ▸ fld_lt ..) (by split; exacts [by decide, fld_lt ..])))
    have a := A 14 (by omega) j (by omega); have b := z0.at (j := j) (by omega); have d := z1.hd j l
    rw [zero_add, Q.g2.1 j (by omega)] at b
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, show ν .pub (4160 + j) = 0 from
      (congrArg _ (add_assoc 4096 64 j)).trans (Q.g2.2 j (by omega))] at d
    rw [y3.hd j l, tb_xor, pe, tb_fld l]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Src.ev, add_zero, a, b, d]
    split
    · simp [tb, b2, CharTwo.add_self_eq_zero]
    · simp only [seat, tb_fld l, zero_mul, zero_add]
  · replace on := of_decide_eq_true on
    have vk := (B 0 (by omega)).1 1 56 (le 8 1 ++ (seat ν).Y) (by simp [seat]) ((val_cat (m := 64) (n := 384) (by simp) ((val_le ..).trans g0.k.symm)
      ((val_bs ..).trans g1'.cp.symm)).trans (fld_pad (m := 448) (n := 576) g2.z).symm) (g3.pad (by omega)) (by omega)
    have kp := (B 1 (by omega)).1.two (a := H (vkc (seat ν).Y)) (b := (seat ν).uw) (H_len _).le (bs_len ..).le
      ((congrArg val vk.2).trans ((val_bs ..).trans g4.cp.symm)) (val_bs ..) (g5.pad (by omega)) (by omega)
    refine (seat_at B A (by omega) s3 (seat_at B A (by omega) s2 (seat_at B A (by omega) s1 (seat_at B A (by omega) s0 kp.2)))).trans (bs_ext (fld_ext fun n l => ?_))
    have := g8.hd n l
    rw [gate0 (A 4 (by omega)) le_rfl (fun j l => by simpa [Src.ev, on] using g7.hd j l) g9.z l] at this
    exact c2 (by simpa [Src.ev] using this.symm)
  · have si : ∀ j < 2, List.Forall₂ (SegOk ν) (swI j (7 + 49 * j)) (swIn c (wit ν) (seat ν) j) := fun j l => by
      have k : val ((inw ν (7 + 49 * j)).key c) = fld (ν (bx (7 + 49 * j + 7) 0)) 0 256 := by unfold InW.key; split; exacts [(ky j l ‹_›).1, val_bs ..]
      simp only [segI, swI, swIn, wit, k, List.forall₂_cons, SegOk, List.map_cons, List.map_nil, List.cons_append, List.nil_append, Option.elim, true_and]
      simp only [seat, inw, val_bs, Nat.reduceMul, fm, true_and, fld_one, (by decide : ∀ p : F2, (decide (p = 1)).toNat % 2 ^ 1 = p.val)]
      exact ⟨rfl, .nil⟩
    have z : ∀ {y : ℕ → F2}, fld y 352 160 = 0 → fld y 352 32 = 0 := fun h => (fld_sub (s := 352) (n := 160) 0 (by decide)).trans (by rw [h]; rfl)
    have := six_of (V := sw c (wit ν) (seat ν) ⟨bs (ν (bx 118 0)) 0 32, bs (ν (bx 118 0)) 512 32, fun t => bs (ν (bx (3 + t) 3)) 512 64, pa, ga⟩) (by
      refine List.rel_append ?_ (List.rel_append (si 0 (by omega)) (List.rel_append (si 1 (by omega)) ?_)) <;>
        simp only [List.forall₂_cons, SegOk, Option.elim, true_and, pe, List.forall₂_nil_left_iff, and_true] <;>
        simp only [wit, seat, val_bs, Nat.reduceMul, Nat.reduceAdd, fm, z f6.z, z f7.z, Nat.zero_mod, and_self]) 0 S m l
    refine b2_inj ?_
    rw [b2_xor, pd l, ← tb, ← tb, ← this, zero_add, hp, add_comm (tb ..), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
namespace Tables
variable {T : Tables} {w : Fin T.nw → Fin 64 → F2[X]} {k : T.Ok}
theorem wide {a i} (f : ∀ f ∈ wideL i, Holds (T.nu x po w 0 a) f.2) (n) (l : n < 1600) :
    T.nu x po w 0 0 (.cell 0 a i 3 false) n = outOf (T.nu x po w 0 0 (.cell 0 a i 0 false)) 1600 n := by
  have J : ∀ {r r'}, (∀ g < 3, Holds (T.nu x po w 0 a) (cpy 512 r (512 * g) r' (512 * g))) → Holds (T.nu x po w 0 a) (cpy 64 r 1536 r' 1536) →
      ∀ n < 1600, T.nu x po w 0 a r n = T.nu x po w 0 a r' n := fun u v n l => by
    by_cases h : n < 1536
    · have := (u (n / 512) (by omega)).at (j := n % 512) (by omega); rwa [Nat.div_add_mod] at this
    · have := v.at (j := n - 1536) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this
  simp only [wideL, jn, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range] at f
  obtain ⟨j0, j1, j2, u, v, g⟩ := f
  have r := rowsRounds (R := fun s => T.bit w (a, i + 1, 4 * 0 + s)) (fun s l => J (r := .loc (i + 1) s 1) (r' := .loc (i + 1) (s + 1) 2) (fun g u => by
    interval_cases s <;> interval_cases g; exacts [j0.1, j0.2.1, j0.2.2.1, j1.1, j1.2.1, j1.2.2.1, j2.1, j2.2.1, j2.2.2.1]) (by
    interval_cases s; exacts [j0.2.2.2.1, j1.2.2.2.1, j2.2.2.2.1])) 3 (by omega)
  rw [nu_cell, nu_cell, ← J (fun e l => (g e l).2.1) v n l, outOf, bits_perm, Seal.Kp.perm]
  refine congrFun ((fwd_eq (by omega) r).trans (congrArg (kp.st · 12) (_root_.funext fun m => ?_))) _
  rw [← nIx_ixN m, bits_stOf _ _ (ixN_lt m), if_pos (ixN_lt m), ← J (fun e l => (g e l).1) u _ (ixN_lt m)]; rfl
end Tables
attribute [local irreducible] Tables.lhas bitsWide in
theorem cenWide_of {T : Tables} (h : T.censusWide = true) : (∀ a < 5, T.c 0 (59 + a) = 5 ∧ T.P[59 + a]! = []) ∧ (∀ f ∈ wideL 0 ++ wideL 2, T.lhas 5 f = true) ∧
    ∀ l ∈ bitsWide (), ∃ e < T.ne, ∃ b < 128, nf (T.xat T.E[e]! b) = nf l := by
  simpa only [Tables.censusWide, rng2, Bool.and_eq_true, decide_eq_true_eq, nat_all, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem,
    List.mem_flatMap, List.mem_map, List.mem_range, and_assoc] using h
open Tables in
/-- **Rows force the clauses of RelFull.** -/
theorem rows_force {T : Tables} (k : T.Ok) {w} (cen : T.census = true) (cen2 : T.censusFacts hm = true) (cen3 : T.censusWide = true) (fit : Stmt.Fits {x with stub := zero 420})
    (pid : x.pid = c.pid) (hK : x.K = T.K) (y1 : x.p ≠ 1 → po / 2 ^ 1024 % 2 ^ 1024 = 0) (W : (inner x po k).Wit w) : ∃ v s z, RelFull c hm x po v s z := by
  have C := cen_of cen
  obtain ⟨m, X, R⟩ := C.X
  obtain ⟨m', D⟩ := cenFacts_of cen2
  obtain ⟨cl, lw, Z⟩ := cenWide_of cen3
  replace Z : ∀ l ∈ bitsWide (), ev (T.nu x po w 0 0) l = 0 := fun l u => let ⟨_, a, _, b, e⟩ := Z l u; by rw [← ev_nf, ← e, ev_nf]; exact cross W 0 0 a b
  rw [bitsWide, List.forall_mem_append, List.forall_mem_append, fbits_iff rfl] at Z
  refine ⟨_, _, full_of (ν := T.nu x po w 0 0) (pubs_ok fit pid) (pubs2_ok fit) (fun b l => (boxes C W b l).imp_left fun h t i d u v y z => ⟨trivial, (h t i d u v y z).2⟩)
    (ands C W) rfl (fun p h a i s => _root_.funext fun n => by simp [nu, p]) (fun q l => wide fun f u j v => ?_) (fun f m => xhas_ok W 0 0 (X f m))
    (fun f m => xhas_ok W 0 0 (D.f f m)) Z.1 (fun d l => yhas_ok W (D.pl d l)) Z.2.1 (port_ok rfl rfl (gates_ok W C D.g.1 D.g.2) (fun i l =>
      ⟨fun r a f b => bhas_ok W ((D.aes i l).1 r a f b), fun j a => ⟨bhas_ok W ((D.aes i l).2 j a).1, fun r b => bhas_ok W (((D.aes i l).2 j a).2 r b)⟩⟩)
      fun j a b l => yhas_ok W (D.pc j a b l)) y1 fun j l f lf lb A B lA lB eA eB => ?_⟩
  · have := cl (q / 2) (by omega)
    rw [← show (118 + q) / 2 = 59 + q / 2 by omega] at this
    rw [lhas_ok W k.n.1 (by omega) (this.1 ▸ lw f (by
      rcases Nat.mod_two_eq_zero_or_one (118 + q) with e | e <;> rw [e] at u <;> simp only [List.mem_append, u, true_or, or_true])) v, Nat.mul_zero, zero_add, this.2]; rfl
  have ek : x.e ≤ x.K ∧ x.K < 1023 ∧ x.recs.length = x.e := ⟨fit.1.2.1, fit.1.1, fit.1.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨q, q1, ⟨t, q2⟩, -, i, li, q4⟩ := reads_ok C W (R j l f (by omega)) (fun i => by rw [tw, if_pos lf]) (by omega) lb lA lB eA eB
  have := fit.2.2 (x.recs.getD f []) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  rw [bs_val (by split; exacts [by simp only [topAt, List.length_take, List.length_drop]; omega, padN_len' _])] at q4
  obtain ⟨p, p1, p2⟩ := q4.path
  exact ⟨⟨q, q1, ⟨t, q2⟩, trivial, _, (em _).imp (fun u => ⟨i, u, if_pos u⟩) (if_neg ·), q4.mono fun _ _ => trivial⟩,
    ⟨q, t, i, p⟩, q1, q2.1, li, q2.2, fun u _ => p1 u, p2 p fun _ _ => rfl⟩
end ByteValidator
#print axioms ByteValidator.rows_force
