import Validator.ValidatorProofs.RowsFromFacts
/-! Rows = relation. -/
open Finset Polynomial
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option exponentiation.threshold 600
namespace ByteValidator
variable {x : Stmt}
theorem glue_ok {ν h a o f} (Y : ∀ z ∈ readF h a o f, Holds ν z) (lf : f < 1024) : let G := ν (.cell h a 22 0 false)
    fld (ν (bx (o + 7) 0)) 0 512 = fld G 0 512 ∧ fld (ν (bx (o + 7) 0)) 512 512 = fld G 512 512 ∧ fld G 1280 64 = f ∧
    fld G 1344 64 = fld (ν (bx (o + 9) 3)) 496 12 := by
  simp only [readF, List.forall_mem_cons] at Y
  exact ⟨fld_ext fun n l => (Y.1.at (by omega)).symm, fld_ext fun n l => by simpa only [zero_add] using (Y.1.at (j := 512 + n) (by omega)).symm,
    Y.2.1.k.trans (Nat.mod_eq_of_lt (by omega)), Y.2.2.1.cut (by omega)⟩
theorem root_aux {ν r e0 f n h a} {S : Finset ℕ} {tw : ℕ → ℕ → ℕ} {bt : Cel → ℕ → F2} {z : LFact} (e : ((21, 13, 0), 512, [.cp r 0, .k e0]) = z)
    (t : (z.2.2.map (·.ev ν n)).sum = (([⟨22, 2, 21, 13, f⟩].filter fun y : TP => y.to = z.1.1 ∧ y.pl = z.1.2.1).map fun y =>
      ∑ i ∈ S, tb (tw y.f i) (z.1.2.2 + n) * bt (a, y.i, 4 * h + y.s) (64 + i)).sum) :
    ν r n + tb e0 n = ∑ i ∈ S, tb (tw f i) n * bt (a, 22, 4 * h + 2) (64 + i) := by subst e; simpa [Src.ev] using t
theorem call_mem {i z} (l : i < 22) (m : z ∈ callL i) : z ∈ readL :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr l, m⟩))
namespace Tables
variable {T : Tables} {po : ℕ} {w : Fin T.nw → Fin 64 → F2[X]} {k : T.Ok}
structure Cen (T : Tables) : Prop where
  tn : T.TN = 342
  has : ∀ b, T.has (128 * 0 + (2 * (b % 2) + 1)) = true
  sl : ∀ n < T.g.size, T.slot[T.g[n]!]! = n
  cl : ∀ a < 59, T.c 0 a = (if a < 30 then 1 else 3) ∧ T.P[a]! = []
  box : ∀ a b, ∀ f ∈ boxL (2 * (b % 2)), T.lhas (if a < 30 then 1 else 3) f = true
  and : T.lhas 3 (andL 0 1) = true
  root : T.lhas 4 ((21, 13, 0), 512, [.cp (.loc 21 3 4) 0, .k T.e0]) = true
  read : ∀ f ∈ readL, T.lhas 4 f = true
  X : ∃ m, (∀ f ∈ inF 0 7 5 ++ (inF 1 56 9 ++ (planF ++ balF)), T.xhas m f = true) ∧ ∀ j < 2, ∀ f < T.K, T.reads m j f = true
theorem cen_of (h : T.census = true) : T.Cen := by
  rw [census] at h
  generalize T.cands = m at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_all, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨tn, h1⟩, h3⟩, sl⟩, cl⟩, ⟨l1, l3⟩, l4⟩, X⟩, R⟩ := h
  refine ⟨tn, fun b => ?_, sl, cl, fun a b f m => ?_, l3 _ (.head _), l4 _ (.head _), fun f m => l4 f (.tail _ m), m, X, fun j l f g => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one b with e | e <;> rw [e] <;> assumption
  · have : f ∈ boxL 0 ++ boxL 2 := by rcases Nat.mod_two_eq_zero_or_one b with e | e <;> rw [e] at m <;> simp only [List.mem_append, m, true_or, or_true]
    split; exacts [l1 f this, l3 f (.tail _ this)]
  · interval_cases j; exacts [(R f g).1, (R f g).2]
theorem vw (h a i s n) : let ν := T.nu x po w h a
    ν (.loc i s 5) n = ν (.loc i s 0) 1663 * (ν (.loc i s 3) n + ν (.loc i s 3) (512 + n)) ∧
    ν (.loc i s 6) n = ν (.loc i s 0) 1662 * (ν (.loc i s 3) n + ν (.loc i s 3) (256 + n)) ∧ ν (.loc i s 7) n = ν (.loc i s 0) 1663 * ν (.loc i s 0) 1662 ∧
    ν (.loc i s 8) n = ν (.loc i s 0) n * ν (.loc i s 0) (512 + n) := by simp only [nu, view, and_self]
theorem nu_loc (h a i s) : T.nu x po w h a (.loc i s 0) = T.bit w (a, i, 4 * h + s) := _root_.funext fun n => by simp only [nu, view]
theorem nu_cell (h a i s) : T.nu x po w 0 0 (.cell h a i s false) = T.nu x po w h a (.loc i s 0) := _root_.funext fun n => by simp [nu, view]
theorem no_root : ∀ z ∈ readL, 21 = z.1.1 → ¬ 13 = z.1.2.1 := by decide +kernel
variable (C : T.Cen) (W : (inner x po k).Wit w)
include C W
theorem rows_hold_low {a f} (l : a < 59) (e : T.lhas (if a < 30 then 1 else 3) f = true) : Holds (T.nu x po w 0 a) f.2 := fun j m => by
  rw [lhas_ok W k.n.1 (by omega) ((C.cl a l).1 ▸ e) m, show 64 * 0 + a = a by omega, (C.cl a l).2]; rfl
theorem boxes (b) (l : b < 118) : Box (T.Known w) (T.nu x po w 0 0 (bx b 0)) (T.nu x po w 0 0 (bx b 3)) := by
  have : ∀ f ∈ boxL (2 * (b % 2)), Holds (T.nu x po w 0 (b / 2)) f.2 := fun f m => rows_hold_low C W (by omega) (C.box _ b f m)
  rw [bx, bx, nu_cell, nu_cell]
  exact box (vw 0 (b / 2)) (call k C.sl (by omega) (by omega) (C.has b) fun f m => this f (List.mem_append_left _ m)) this
theorem ands (r) (l : r < 29) : And8 (T.nu x po w 0 0 (an r)) := by
  rw [an, nu_cell]
  exact and8 (vw 0 (30 + r)) (rows_hold_low C W (by omega) (by rw [if_neg (by omega)]; exact C.and))
section
variable {h a f : ℕ} (hh : h < T.be) (ha : a < 64) (c4 : T.c h a = 4) (p : T.P[64 * h + a]! = [⟨22, 2, 21, 13, f⟩])
include hh ha c4 p
theorem rows_hold_read : ∀ z ∈ readL, Holds (T.nu x po w h a) z.2 := fun z m j l => by
  rw [lhas_ok W hh ha (c4 ▸ C.read z m) l, p, List.filter_cons_of_neg (by simpa using no_root z m)]; rfl
theorem root_ok {n} (l : n < 512) : T.nu x po w h a (.loc 21 3 4) n + tb T.e0 n = ∑ i ∈ range 342, tb (T.tw x f i) n * T.nu x po w h a (.loc 22 2 0) (64 + i) := by
  have r := C.root
  generalize e : (((21, 13, 0), 512, [.cp (.loc 21 3 4) 0, .k T.e0]) : LFact) = z at r
  have := lhas_ok W hh ha (c4 ▸ r) (j := n) (e ▸ l)
  rw [p, C.tn] at this
  rw [nu_loc]
  exact root_aux e this
end
omit C W in
theorem reads_of {m j f} (R : T.reads m j f = true) : ∃ h a, a < 64 ∧ (((h < T.be ∧ T.c h a = 4) ∧ T.P[64 * h + a]! = [⟨22, 2, 21, 13, f⟩]) ∧
    ∀ i < 22, T.has (128 * h + i) = true) ∧ ∀ z ∈ readF h a (7 + 49 * j) f, T.xhas m z = true := by
  simp only [reads, Bool.and_eq_true, decide_eq_true_eq, nat_all, List.all_eq_true] at R
  exact ⟨_, _, by omega, R⟩
theorem reads_ok {m j f} {tw : ℕ → ℕ} {A B : Str} (R : T.reads m j f = true) (e : ∀ i, T.tw x f i = T.e0 ^^^ tw i) (lf : f < 1024)
    (lb : fld (T.nu x po w 0 0 (bx (7 + 49 * j + 9) 3)) 496 12 ≤ f) (lA : A.length ≤ 64) (lB : B.length ≤ 64)
    (eA : val A = fld (T.nu x po w 0 0 (bx (7 + 49 * j + 7) 0)) 0 512) (eB : val B = fld (T.nu x po w 0 0 (bx (7 + 49 * j + 7) 0)) 512 512) :
    ∃ k : ℕ → Str, (∀ i < 4, (k i).length = 32) ∧ (∃ i < 3, val (k i) < val (name (H (two 10 f A B))) ∧ val (name (H (two 10 f A B))) < val (k (i + 1))) ∧
      T.Known w (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3)) ∧ ∃ i < 342, Climbs (T.Known w) 25 (H (frame 24 0 (k 0 ++ k 1 ++ k 2 ++ k 3))) 19 (bs (tb (tw i)) 0 64) := by
  obtain ⟨h, a, ha, ⟨⟨⟨hh, c4⟩, p⟩, has⟩, Y⟩ := reads_of R
  obtain ⟨y0, y0', y1, y2⟩ := glue_ok (fun z m => xhas_ok W 0 0 (Y z m)) lf
  have F := rows_hold_read C W hh ha c4 p
  rw [nu_cell] at y0 y0' y1 y2
  exact read (vw h a) (e0 := T.e0) (fun i l => call k C.sl ha (by omega) (has i l) fun z m => F z (call_mem l m)) F
    (fun n l => by simpa only [e] using root_ok C W hh ha c4 p l) y1 y2 lb lf lA lB (eA.trans y0) (eB.trans y0')
end Tables
/-- **Rows = relation.** -/
theorem rows : RowsRel := by
  intro T k c x po w cen fit pid hK W
  have C := Tables.cen_of cen
  obtain ⟨m, X, R⟩ := C.X
  refine rel (ν := T.nu x po w 0 0) (pubs_ok fit pid) (Tables.boxes C W) (Tables.ands C W) (fun f m => Tables.xhas_ok W 0 0 (X f m)) rfl
    (fun p h a i s => _root_.funext fun n => by simp [Tables.nu, p]) fun j l f lf lb A B lA lB eA eB => ?_
  have ek : x.e ≤ x.K ∧ x.K < 1023 ∧ x.recs.length = x.e := ⟨fit.1.2.1, fit.1.1, fit.1.2.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨q, q1, q2, q3, i, -, q4⟩ := Tables.reads_ok C W (R j l f (by omega)) (fun i => by rw [Tables.tw, if_pos lf]) (by omega) lb lA lB eA eB
  refine ⟨q, q1, q2, q3, _, ?_, q4⟩
  by_cases t : i < ntops (x.recs.getD f [])
  · have := fit.2.2 (x.recs.getD f []) (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    exact .inl ⟨i, t, by rw [if_pos t]; exact bs_val (by simp only [topAt, List.length_take, List.length_drop]; omega)⟩
  · exact .inr (by rw [if_neg t]; exact bs_val (padN_len' _))
end ByteValidator
#print axioms ByteValidator.rows
