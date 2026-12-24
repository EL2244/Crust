import Acceptance.AcceptanceProofs.FillWitness
import Hiding.Proofs.ReadRows
/-! `fill2`, the fill with cleared unread bits, is a witness. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace ByteValidator
attribute [local irreducible] tab padN empN
variable {ν : Row → ℕ → F2} {c : Cfg} {x : Stmt} {po : ℕ} {hm : Str} {w : Wit} {s : Seat} {z : More}
theorem mk_all2 (n v q) : ∀ m, entIx m = none → cellOf (strips2 n x w z v) q m = 0 := by
  have d : Mk default := fun _ _ => rfl
  refine tab_all (P := fun F : Array BRow => ∀ i : ℕ, Mk F[i]!) (fun _ => d) (fun a => ?_) _ _
  split <;> refine tab_all d fun i => ?_ <;> split_ifs <;> first | exact mk_tab _ | exact mk_call _ _ _ _ _
section
variable (n : ℕ) (v : Row → ℕ → B2) {a i t : ℕ} (ht : t < 4)
include ht
theorem cell02 (ha : a < 64) (hi : i < 4) (m) : cellOf (strips2 n x w z v) (a, i, 4 * 0 + t) m = (if i % 2 = 0 then tab 1600 (v (.cell 0 a i t false)) else
    callRow (stOfB (v (.cell 0 a (i - 1) 0 false)) (if a < 59 then 1088 else 1600)) t (b2B (selP z (2 * a + i / 2))) 0 0)[m]! := by
  simp only [cellOf, strips2, show 64 * ((4 * 0 + t) / 4) + a = a by omega, show (4 * 0 + t) % 4 = t by omega]
  rw [tab_get _ (by omega), if_pos ha, strip0, tab_get _ (by omega), show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega,
    show (4 * i + t) / 8 = i / 2 by omega]
theorem cellR2 {N} (hN : N < 2 * n) (m) : cellOf (strips2 n x w z v) (N % 64, i, 4 * (1 + N / 64) + t) m = ((stripR2 (le 128 (fldB (v (bx (7 + 49 * (N / n) + 7) 0)) 0 1024))
    (N % n) (w.ins (N / n)).b (gapOf x w z (N / n) (N % n)) fun i => if 64 + N < 80 ∧ i < 16 then v (bx 118 0) (16 * i + N) else 0)[4 * i + t]!)[m]! := by
  simp only [cellOf, strips2, show 64 * ((4 * (1 + N / 64) + t) / 4) + N % 64 = 64 + N by omega, show (4 * (1 + N / 64) + t) % 4 = t by omega]
  rw [tab_get _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem stripR_call2 (d f β r om) (hi : i < 22) : (stripR2 d f β r om)[4 * i + t]! = callRow (stOfB (tbB (readIn d f r i)) 1088) t
    (b2B (if i = 2 then r.t = 2 else 2 < i && (r.p (i - 3)).1)) (b2B (i = 2 && r.t = 1)) (om i) := by
  rw [stripR2, tab_get _ (by omega), if_pos (by omega), show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega]
end
theorem stripR_glue2 (d f β r om) : let g := cutRow 1408 (tbB (glue0 d f β)) fun n => if n < 19 then b2B (r.p n).1 else tbB r.x (n - 19)
    (stripR2 d f β r om)[4 * 22 + 0]! = g ∧ (stripR2 d f β r om)[4 * 22 + 1]! =
    cutRow 1536 (gapRow ((tab 1088 (tbB (readIn d f r 2)))[·]!) (fun j => g[1024 + max j 1]! + tbB 1 j) r.t) (fun _ => 0) ∧
    (stripR2 d f β r om)[4 * 22 + 2]! = cutRow 1536 (topRow2 (g[·]!) f β r.x) fun _ => 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [stripR2, tab_get _ (by omega)] <;> rfl
namespace Tables
variable {T : Tables}
/-- The cells of `fill2`, and the valuation that reads them. -/
def XF2 (T : Tables) (x : Stmt) (w : Wit) (z : More) (v : Row → ℕ → F2) : Cel → ℕ → F2 := cellOf (strips2 T.K x w z v)
def xi2 (T : Tables) (x : Stmt) (w : Wit) (z : More) (v : Row → ℕ → F2) : Row → ℕ → F2
  | .cell h a i t y, n => if !y || x.p = 1 then T.XF2 x w z v (a, i, 4 * h + t) n else 0
  | r, n => v r n
variable {v : Row → ℕ → F2} {m : Fin T.nw → Fin 64 → F2[X]}
theorem xi_cell2 (h a i t) : T.xi2 x w z v (.cell h a i t false) = T.XF2 x w z v (a, i, 4 * h + t) := rfl
theorem xi_g02 : ∀ a, g0 a = true → T.xi2 x w z v a.1 a.2 = v a.1 a.2
  | (.cell h a i t y, n), e => by
    simp only [g0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
    obtain ⟨⟨⟨⟨⟨rfl, p⟩, q⟩, r⟩, rfl⟩, u⟩ := e
    exact (cell02 T.K v r p (by omega) n).trans (by rw [if_pos (by omega)]; exact tab_get _ u)
  | (.one, _), _ | (.pub, _), _ | (.port, _), _ | (.loc .., _), _ => rfl
theorem xi_bx2 {b t n} (hb : b < 128) (ht : t < 4) (hn : n < 1600) : v (bx b t) n = T.xi2 x w z v (bx b t) n :=
  (xi_g02 (bx b t, n) (by simp [g0, bx]; omega)).symm
theorem key_eq2 {o} (h : o < 128) : le 128 (fldB (v (bx o 0)) 0 1024) = bs (T.xi2 x w z v (bx o 0)) 0 128 :=
  congrArg _ ((fldB_eq ..).trans (fld_ext fun _ _ => xi_bx2 h (by omega) (by omega)))
theorem glue_at2 {N} (hN : N < 2 * T.K) (j2 : N / T.K < 2) (n) (l : n < 1408) : T.xi2 x w z v (.cell (1 + N / 64) (N % 64) 22 0 false) n =
    tb (glue0 (bs (T.xi2 x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128) (N % T.K) (w.ins (N / T.K)).b) n :=
  (cellR2 T.K v (by omega) hN n).trans (by rw [(stripR_glue2 ..).1, cut_lo l (by omega), key_eq2 (T := T) (x := x) (w := w) (z := z) (by omega)]; rfl)
variable (k : T.Ok) (Φ : T.Full hm)
include k Φ
theorem bit_at2 {h a i t} (hh : h < T.be) (ha : a < 64) (hi : i < 23) (ht : t < 4)
    (e : (if h = 0 then 3 < i || i % 2 = 0 && (t = 2 || t = 1 && i = 2) else i = 22 && t = 3) = false) :
    T.bit (T.rowsOf (T.XF2 x w z v) m) (a, i, 4 * h + t) = T.XF2 x w z v (a, i, 4 * h + t) :=
  bit_rows k Φ.sl ha (by omega) ((Φ.has h hh t ht i hi).resolve_left (by rw [e]; decide)) (mk_all2 _ _ _)
theorem call02 {a i} (ha : a < 64) (hi : i < 2) : let ν := T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a
    (CallAt ν (2 * i + 1) (T.xi2 x w z v (bx (2 * a + i) 0)) (if a < 59 then 1088 else 1600) ∧ ν (.loc (2 * i + 1) 0 0) 1663 = b2 (selP z (2 * a + i))) ∧
    (∀ n < 1600, ν (.loc (2 * i) 0 0) n = T.xi2 x w z v (bx (2 * a + i) 0) n) ∧ ∀ n < 1600, ν (.loc (2 * i) 3 0) n = T.xi2 x w z v (bx (2 * a + i) 3) n := by
  have e : ∀ t, bx (2 * a + i) t = .cell 0 a (2 * i) t false := fun t => by rw [bx, show (2 * a + i) / 2 = a by omega, show (2 * a + i) % 2 = i by omega]
  refine ⟨(callAt (y := v (bx (2 * a + i) 0)) (s2 := 0) (om := 0) (fun _ _ _ => rfl) (fun t l n => ?_) fun n l => xi_bx2 (by omega) (by omega) (by split at l <;> omega)).1,
    fun n _ => by rw [nu_loc, bit_at2 k Φ k.n.1 ha (by omega) (by omega) (by interval_cases i <;> rfl), e, xi_cell2],
    fun n _ => by rw [nu_loc, bit_at2 k Φ k.n.1 ha (by omega) (by omega) (by interval_cases i <;> rfl), e, xi_cell2]⟩
  rw [bit_at2 k Φ k.n.1 ha (by omega) l (by interval_cases i <;> rfl), e]
  exact (cell02 T.K v l ha (by omega) n).trans (by rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]; rfl)
variable (V : Sol (T.xi2 x w z v) c x po w s z) (R : RelFull c hm x po w s z) (fit : Stmt.Fits {x with stub := zero 420}) (pid : x.pid = c.pid) (hK : x.K = T.K)
include V R fit pid
theorem boxes_back2 {a} (ha : a < 59) : ∀ f ∈ boxL 0 ++ boxL 2, Holds (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a) f.2 := by
  have : ∀ i < 2, ∀ f ∈ boxL (2 * i), Holds (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a) f.2 := fun i l => by
    obtain ⟨⟨p, q⟩, r, t⟩ := call02 (x := x) (po := po) (w := w) (z := z) (v := v) (m := m) k Φ (by omega : a < 64) l
    rw [if_pos ha] at p
    exact box_back (vw 0 a) p r t (V.O _ (by omega)) fun j u => by rw [q]; exact half ((tests V R fit pid).2.1 _ (by omega)) j u
  exact List.forall_mem_append.2 ⟨this 0 (by omega), this 1 (by omega)⟩
omit R fit pid in
theorem wides_back2 {a} (ha : 59 ≤ a ∧ a < 64) : ∀ f ∈ wideL 0 ++ wideL 2, Holds (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a) f.2 := by
  have : ∀ i < 2, ∀ f ∈ wideL (2 * i), Holds (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a) f.2 := fun i l => by
    obtain ⟨⟨p, -⟩, r, t⟩ := call02 (x := x) (po := po) (w := w) (z := z) (v := v) (m := m) k Φ ha.2 l
    rw [if_neg (by omega)] at p
    exact wide_back p r t (by rw [show 2 * a + i = 118 + (2 * a + i - 118) by omega]; exact V.W _ (by omega))
  exact List.forall_mem_append.2 ⟨this 0 (by omega), this 1 (by omega)⟩
include hK
theorem reads_back2 {N} (hN : N < 2 * T.K) : let ν := T.nu x po (T.rowsOf (T.XF2 x w z v) m) (1 + N / 64) (N % 64)
    (∀ y ∈ ((2, 9, 320), 64, [.cp (.loc 2 0 7) 0]) :: readL, Holds ν y.2) ∧
    ∀ j < 512, ν (.loc 21 3 4) j + tb T.e0 j = ∑ i ∈ range 342, tb (T.tw x (N % T.K) i) j * ν (.loc 22 2 0) (64 + i) := by
  have n := Φ.n
  have j2 : N / T.K < 2 := Nat.div_lt_of_lt_mul (by omega)
  have lf := Nat.mod_lt N n.2.2
  have lK : x.K < 1023 := fit.1.1
  obtain ⟨⟨lb, -⟩, ey⟩ := (tests V R fit pid).2.2 _ j2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := gap_ok (f := N % T.K) Φ.e0 R j2 ey
  have row := fun i t (p : i < 23) (q : t < 4) (u : (i = 22 && t = 3) = false) y => (congrFun (bit_at2 (x := x) (w := w) (z := z) (v := v) (m := m) k Φ
    (by omega : 1 + N / 64 < T.be) (Nat.mod_lt N (by decide)) p q ((if_neg (by omega)).trans u)) y).trans (cellR2 T.K v q hN y)
  simp only [key_eq2 (T := T) (x := x) (w := w) (z := z) (by omega : 7 + 49 * (N / T.K) + 7 < 128)] at row
  generalize bs (T.xi2 x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128 = d, (bs_len _ _ _ : List.length (bs (T.xi2 x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128) = 128) = ld at *
  have cl := fun i (l : i < 22) => callAt (ν := T.nu x po (T.rowsOf (T.XF2 x w z v) m) (1 + N / 64) (N % 64)) (fun _ _ _ => rfl) (fun t q y =>
    (row i t (by omega) q (by simp; omega) y).trans (congrArg (·[y]!) (stripR_call2 q _ _ _ _ _ l))) fun _ _ => rfl
  obtain ⟨g0, g1, g2⟩ := stripR_glue2 d (N % T.K) (w.ins (N / T.K)).b (gapOf x w z (N / T.K) (N % T.K)) fun i => if 64 + N < 80 ∧ i < 16 then v (bx 118 0) (16 * i + N) else 0
  exact read_back2 ld (by omega) lb a1 a2 a3 a4 a5 a6 (vw _ _) (fun i l => (cl i l).1) (cl 2 (by omega)).2 (fun _ l => cut_lo l (by omega)) (fun _ l => (tab_get (tbB _) l).symm) rfl rfl
    (fun y _ => (congrFun (nu_loc ..) y).trans ((row 22 0 (by omega) (by omega) rfl y).trans (congrArg (·[y]!) g0)))
    (fun y l => (congrFun (nu_loc ..) y).trans ((row 22 1 (by omega) (by omega) rfl y).trans ((congrArg (·[y]!) g1).trans (cut_lo l (by omega)))))
    fun y l => (congrFun (nu_loc ..) y).trans ((row 22 2 (by omega) (by omega) rfl y).trans ((congrArg (·[y]!) g2).trans (cut_lo l (by omega))))
theorem cross_all2 : ∀ l ∈ testB hm T.K, ev (T.xi2 x w z v) l = 0 := by
  obtain ⟨⟨a, b, d, e⟩, -, g⟩ := tests V R fit pid
  have n := Φ.n
  have lK : x.K < 1023 := fit.1.1
  simp only [testB, rng2, List.forall_mem_append, fbits_iff V.one, List.mem_filter, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, readF, List.forall_mem_cons]
  refine ⟨⟨fun f m => a f m.1, b⟩, d, e, fun i p y q => CharTwo.add_eq_zero.mpr ?_, fun N l => ?_⟩
  · have := cellR2 (x := x) (w := w) (z := z) (i := i) T.K v (by omega : 0 < 4) (by omega : y < 2 * T.K) 1620
    rw [stripR_call2 (by omega) _ _ _ _ _ (by omega), crow, show y % 64 = y by omega, show 1 + y / 64 = 1 by omega] at this
    exact (this.trans (if_pos (c := 64 + y < 80 ∧ i < 16) (t := v (bx 118 0) (16 * i + y)) (e := 0) ⟨by omega, p⟩)).trans ((xi_bx2 (b := 118) (t := 0) (n := 16 * i + y) (by omega) (by omega) (by omega)).trans (add_zero _).symm)
  · have j2 : N / T.K < 2 := Nat.div_lt_of_lt_mul (by omega)
    have lf := Nat.mod_lt N n.2.2
    obtain ⟨p, -, q, r⟩ := glue_fld2 (bs_len ..) (by omega) (g _ j2).1.1 (glue_at2 (x := x) (w := w) (z := z) (v := v) l j2)
    exact ⟨hfl (p.symm.trans (val_bs ..)), hold fun j u => by rw [← tb_fld (y := T.xi2 x w z v _) u, q]; exact (add_zero _).symm,
      hnum (l := [_]) (num_cp.trans (r.trans ((g _ j2).1.2.symm.trans (num_cut (by omega)).symm))), nofun⟩
theorem wit_back2 (o : ∀ n, v .one n = 1) (L : ∀ l ∈ linB (), ev (T.xi2 x w z v) l = 0) : (inner x po k).Wit (T.rowsOf (T.XF2 x w z v) m) := by
  have n := Φ.n
  rintro (⟨⟨h, hh⟩, ⟨a, ha⟩, ⟨t, ht⟩, ⟨p, hp⟩, ⟨u, hu⟩⟩ | ⟨e, he⟩)
  swap
  · refine cross_back he fun b => xfull_ok Φ.X (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨L, cross_all2 k Φ V R fit pid hK⟩⟩) ?_ he
    rintro ⟨_ | _ | _ | ⟨h, a, i, t, y⟩ | _, n⟩ q
    exacts [(o n).symm, (congrFun V.pub n).symm, (congrFun V.hp n).symm, by
      simp only [okA', Bool.and_eq_true, decide_eq_true_eq] at q
      exact ite_congr rfl (fun _ => congrFun (bit_rows k Φ.sl q.1.1 q.1.2 q.2 (mk_all2 _ _ _)) n) fun _ => rfl, nomatch q]
  cases h with
  | zero =>
    obtain ⟨q, r⟩ := Φ.c0 a ha
    have go : ∀ {cl sk F}, T.c 0 a = cl → T.lfull cl sk F = true → (∀ f ∈ F, Holds (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a) f.2) → (t, p) ∉ sk → _ := fun e l y g =>
      have := lfull_ok rfl (e ▸ l) y ht hp g
      local_back (k := k) hh ha ht hp hu this.1 fun n l => (this.2 n l).trans (by rw [show 64 * 0 + a = a by omega, r]; rfl)
    have s1 : T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 a (.loc 0 1 0) = T.xi2 x w z v (ar a) := (nu_loc ..).trans (bit_at2 k Φ hh ha (by omega) (by omega) rfl)
    split_ifs at q with b d
    · have G : ∀ y < 64, bv (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 0) (lnB a (512 + y)) = inv8 (bv (T.nu x po (T.rowsOf (T.XF2 x w z v) m) 0 0) (lnB a y)) := fun y l => by
        have := V.G a b y l
        simp only [bv, lnB, ev, List.map_cons, List.map_nil, ← s1, ← nu_cell] at this ⊢
        exact this
      by_cases g : (t, p) ∈ [(0, 2), (0, 3)]
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at g
        rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [gate_back (p := 0) (by omega) ha hu ⟨q, r⟩ Φ.g.1 G, gate_back (p := 1) (by omega) ha hu ⟨q, r⟩ Φ.g.2 G]
      · exact go q Φ.l1 (boxes_back2 k Φ V R fit pid (by omega)) g
    · refine go q Φ.l3 (List.forall_mem_cons.2 ⟨and_back (vw 0 a) (fun y _ => congrFun s1 y) ?_, boxes_back2 k Φ V R fit pid d⟩) nofun
      rw [show a = 30 + (a - 30) by omega]; exact V.A _ (by omega)
    · exact go q Φ.l5 (wides_back2 k Φ V (by omega)) nofun
  | succ h =>
    have q := Φ.cR (64 * h + a) (by omega)
    have r := reads_back2 (m := m) k Φ V R fit pid hK (N := 64 * h + a) (by omega)
    rw [show 1 + (64 * h + a) / 64 = h + 1 by omega, show (64 * h + a) % 64 = a by omega] at q r
    rw [show 64 + (64 * h + a) = 64 * (h + 1) + a by omega] at q
    by_cases g : (t, p) ∈ [(21, 13)]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 g)
      have e := Φ.root
      simp only [lhas, nat_all, Bool.and_eq_true, decide_eq_true_eq, zero_add] at e
      refine local_back hh ha ht hp hu (by rw [q.1]; exact e.1.2) fun y l => ?_
      have := r.2 y l
      rw [nu_loc] at this
      rw [q.1, e.2 y l, ev_at rfl, q.2, n.1]; exact root_back this
    · have := lfull_ok rfl Φ.l4 r.1 ht hp g
      rw [← q.1] at this
      exact local_back hh ha ht hp hu this.1 fun y l => (this.2 y l).trans (by
        rw [q.2, List.filter_cons_of_neg fun e => g (List.mem_singleton.2 (Prod.ext (of_decide_eq_true e).1.symm (of_decide_eq_true e).2.symm))]; rfl)
end Tables
attribute [local irreducible] strips2 runS fsteps linB in
/-- **The fill with cleared unread bits meets the tables.** -/
theorem rowsK (T : Tables) (k : T.Ok) (c hm x po w s z) (m : Fin T.nw → Fin 64 → F2[X]) (full : T.full hm = true) (fit : Stmt.Fits {x with stub := zero 420})
    (pid : x.pid = c.pid) (hK : x.K = T.K) (R : RelFull c hm x po w s z) : (Tables.inner x po k).Wit (T.rowsOf (cellOf (fill2 T.K c x po w s z)) m) := by
  have Φ := Tables.full_of full
  have S := tri_ok (baseOf c x po w s z) Φ.tri
  have b : ∀ r, isCell r = false → rdv (baseOf c x po w s z) (runS (fsteps (linB ())) (baseOf c x po w s z)) r = baseOf c x po w s z r :=
    fun r e => funext fun n => if_neg (by rw [e]; decide)
  rw [show fill2 T.K c x po w s z = strips2 T.K x w z (rdv (baseOf c x po w s z) (runS (fsteps (linB ())) (baseOf c x po w s z))) by rw [fill2, baseOf]]
  generalize rdv _ _ = v at S b
  have S := fun y l => (S y l).imp_right fun h => (h (T.xi2 x w z v) Tables.xi_g02).trans (evB_eq (ν := T.xi2 x w z v) _)
  refine Tables.wit_back2 k Φ (sol_of (fun r e => Eq.trans ?_ (b r e)) (fun h a i t => ?_) S) R fit pid hK (congrFun (b _ rfl)) (steps_ok S).1
  · cases r <;> first | rfl | exact nomatch e
  · split <;> exact funext fun n => by simp [Tables.xi2, *]
end ByteValidator
#print axioms ByteValidator.rowsK
