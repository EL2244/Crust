import Acceptance.AcceptanceProofs.CellSolution
/-! The fill is a witness. -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace ByteValidator
attribute [local irreducible] tab padN empN
variable {ν : Row → ℕ → F2} {c : Cfg} {x : Stmt} {po : ℕ} {hm : Str} {w : Wit} {s : Seat} {z : More}
theorem mem_rng2 {α n m} {f : ℕ → ℕ → α} {i j} (a : i < n) (b : j < m) : f i j ∈ rng2 n m f :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 a, List.mem_map_of_mem (List.mem_range.2 b)⟩
theorem sets_ok {j L} {V : List ℕ} (l : L.length = V.length) (h : ∀ f ∈ setF j L, Holds ν f) (e : ∀ i, ν (.loc i j 0) = tb V.toArray[i]!) :
    List.Forall₂ (Set' ν) L V := List.forall₂_iff_get.2 ⟨l, fun i a b => by
  have := (h _ (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.2 (show L[(L[i], i).2]? = some (L[i], i).1 from List.getElem?_eq_getElem a)))).cp
  rw [e, fld_tb] at this
  simpa [Set', b] using this⟩
theorem steps_ok {L} (S : ∀ y ∈ fsteps L, isCell y.1.1 = true ∧ ν y.1.1 y.1.2 = y.2.ev ν) : (∀ l ∈ L, ev ν l = 0) ∧
    (∀ b < 118, ∀ j < 512, ν (bx b 0) (1088 + j) = outOf (ν (bx b 0)) 1088 j) ∧ (∀ q < 10, ∀ j < 1600, ν (bx (118 + q) 3) j = outOf (ν (bx (118 + q) 0)) 1600 j) ∧
    (∀ r < 29, And8 (ν (an r))) ∧ ∀ n < 30, ∀ z < 64, bv ν (lnB n (512 + z)) = inv8 (bv ν (lnB n z)) := by
  simp only [fsteps, List.forall_mem_append, List.forall_mem_map] at S
  refine ⟨fun l m => ?_, fun b l j m => (S.2.1 _ (mem_rng2 l m)).2, fun b l j m => (S.2.2.1 _ (mem_rng2 l m)).2, fun b l j m => (S.2.2.2.1 _ (mem_rng2 l m)).2,
    fun n l y m => byte_ext fun u k => ?_⟩
  · cases l; exacts [rfl, CharTwo.add_eq_zero.mpr (S.1 _ m).2]
  · have := (S.2.2.2.2 _ (mem_rng2 (i := 64 * n + y) (by omega) k)).2
    rw [show (64 * n + y) / 64 = n by omega, show (64 * n + y) % 64 = y by omega] at this
    rw [tb_bv _ k]; exact (add_zero _).trans this
theorem sol_of (b : ∀ r, isCell r = false → ν r = baseOf c x po w s z r) (hy : ∀ h a i t, ν (.cell h a i t true) = if x.p = 1 then ν (.cell h a i t false) else fun _ => 0)
    (S : ∀ y ∈ fsteps (linB ()), isCell y.1.1 = true ∧ ν y.1.1 y.1.2 = y.2.ev ν) : Sol ν c x po w s z := by
  obtain ⟨L, o, W, A, G⟩ := steps_ok S
  have h1 : ν .one 0 = 1 := congrFun (b _ rfl) 0
  simp only [linB, List.forall_mem_append, fbits_iff h1, defF, List.mem_filter, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, pairF] at L
  obtain ⟨⟨d, n, s0, s1, s2, p0, p1⟩, ae, pl⟩ := L
  refine ⟨h1, b _ rfl, b _ rfl, hy, o, W, A, G, fun f m t => d f ⟨m, by rw [t]; rfl⟩, n, sets_ok rfl s0 fun i => b _ rfl, sets_ok rfl s1 fun i => b _ rfl,
    sets_ok rfl s2 fun i => b _ rfl, fun j l t m => ?_, ae, pl⟩
  have e : ν (.loc t j 1) = tb (tab 40 (pairV c w z j))[t]! := by interval_cases j <;> exact b _ rfl
  rw [Holds.cp (r' := .loc t j 1) (t := 0) (by interval_cases j; exacts [p0 t m, p1 t m]), e, tab_get _ m, fld_tb, pow_zero, Nat.div_one]
theorem tabD {α} [Inhabited α] (n) (f : ℕ → α) (i : ℕ) : (tab n f)[i]! = if i < n then f i else default := by
  split; exacts [tab_get _ ‹_›, getElem!_neg _ _ (by rwa [tab_size])]
theorem crow (A t s1 s2 om) (n : ℕ) : (callRow A t s1 s2 om)[n]! = if n < 1600 then bitB (mid A (3 * t)) n else
    if t = 0 then if n = 1663 then s1 else if n = 1662 then s2 else if n = 1620 then om else 0 else 0 := by
  rw [callRow, tabD]; split; · rfl
  rw [if_neg (by omega)]; split_ifs <;> first | omega | rfl
theorem callAt {R : ℕ → ℕ → F2} {i m} {y y' : ℕ → F2} {s1 s2 om : F2} (v : ∀ t q n, ν (.loc i t q) n = view kp (R t) (rcw t) n q)
    (r : ∀ t < 4, ∀ n : ℕ, R t n = (callRow (stOfB y m) t s1 s2 om)[n]!) (e : ∀ n < m, y n = y' n) :
    (CallAt ν i y' m ∧ ν (.loc i 0 0) 1663 = s1) ∧ ν (.loc i 0 0) 1662 = s2 := by
  obtain ⟨a, b, d⟩ := call_back (R := R) (A := stOf y m) fun t l => funext fun n =>
    (r t l _).trans ((crow ..).trans ((if_pos (ixN_lt n)).trans ((bitB_eq ..).trans (by rw [nIx_ixN, stOfB_eq]))))
  exact ⟨⟨⟨fun t l n => by rw [v, v, a t l], fun n l => (v ..).trans ((b n).trans ((bits_stOf _ _ l).trans (ite_congr rfl (e n) fun _ => rfl))),
    fun n => (v ..).trans ((d n).trans (congrFun (outOf_congr e) n))⟩, (v ..).trans ((r 0 (by omega) _).trans (crow ..))⟩, (v ..).trans ((r 0 (by omega) _).trans (crow ..))⟩
def Mk (r : BRow) : Prop := ∀ n, entIx n = none → r[n]! = 0
theorem ent_none {n} (h : entIx n = none) : 1600 ≤ n ∧ n ≠ 1663 ∧ n ≠ 1662 ∧ n ≠ 1620 := by unfold entIx at h; split_ifs at h; omega
theorem mk_call (A t s1 s2 om) : Mk (callRow A t s1 s2 om) := fun n h => by have := ent_none h; rw [crow]; split_ifs <;> first | omega | rfl
theorem mk_tab (f) : Mk (tab 1600 f) := fun n h => by have := ent_none h; rw [tabD, if_neg (by omega)]; rfl
theorem tab_all {α} [Inhabited α] {P : α → Prop} {n f} (d : P default) (h : ∀ i, P (f i)) (i : ℕ) : P (tab n f)[i]! := by rw [tabD]; split; exacts [h i, d]
theorem mk_all (n v q) : ∀ m, entIx m = none → cellOf (strips n x w z v) q m = 0 := by
  have d : Mk default := fun _ _ => rfl
  refine tab_all (P := fun F : Array BRow => ∀ i : ℕ, Mk F[i]!) (fun _ => d) (fun a => ?_) _ _
  split <;> refine tab_all d fun i => ?_ <;> split_ifs <;> first | exact mk_tab _ | exact mk_call _ _ _ _ _
section
variable (n : ℕ) (v : Row → ℕ → B2) {a i t : ℕ} (ht : t < 4)
include ht
theorem cell0 (ha : a < 64) (hi : i < 4) (m) : cellOf (strips n x w z v) (a, i, 4 * 0 + t) m = (if i % 2 = 0 then tab 1600 (v (.cell 0 a i t false)) else
    callRow (stOfB (v (.cell 0 a (i - 1) 0 false)) (if a < 59 then 1088 else 1600)) t (b2B (selP z (2 * a + i / 2))) 0 0)[m]! := by
  simp only [cellOf, strips, show 64 * ((4 * 0 + t) / 4) + a = a by omega, show (4 * 0 + t) % 4 = t by omega]
  rw [tab_get _ (by omega), if_pos ha, strip0, tab_get _ (by omega), show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega,
    show (4 * i + t) / 8 = i / 2 by omega]
theorem cellR {N} (hN : N < 2 * n) (m) : cellOf (strips n x w z v) (N % 64, i, 4 * (1 + N / 64) + t) m = ((stripR (le 128 (fldB (v (bx (7 + 49 * (N / n) + 7) 0)) 0 1024))
    (N % n) (w.ins (N / n)).b (gapOf x w z (N / n) (N % n)) fun i => if 64 + N < 80 ∧ i < 16 then v (bx 118 0) (16 * i + N) else 0)[4 * i + t]!)[m]! := by
  simp only [cellOf, strips, show 64 * ((4 * (1 + N / 64) + t) / 4) + N % 64 = 64 + N by omega, show (4 * (1 + N / 64) + t) % 4 = t by omega]
  rw [tab_get _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem stripR_call (d f β r om) (hi : i < 22) : (stripR d f β r om)[4 * i + t]! = callRow (stOfB (tbB (readIn d f r i)) 1088) t
    (b2B (if i = 2 then r.t = 2 else (r.p (i - 3)).1)) (b2B (r.t = 1)) (om i) := by
  rw [stripR, tab_get _ (by omega), if_pos (by omega), show (4 * i + t) / 4 = i by omega, show (4 * i + t) % 4 = t by omega]
end
theorem stripR_glue (d f β r om) : let g := tab 1600 (tbB (glue0 d f β)); (stripR d f β r om)[4 * 22 + 0]! = g ∧ (stripR d f β r om)[4 * 22 + 1]! =
    tab 1600 (gapRow ((tab 1088 (tbB (readIn d f r 2)))[·]!) (fun j => g[1024 + max j 1]! + tbB 1 j) r.t) ∧
    (stripR d f β r om)[4 * 22 + 2]! = tab 1600 (topRow (g[·]!) f β r.x) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [stripR, tab_get _ (by omega)] <;> rfl
theorem idle_up : ∀ d, climb 25 idle.p (H (frame 24 0 idle.leaf)) d = empN d
  | 0 => by rw [climb, empN]; rfl
  | d + 1 => by rw [climb, idle_up d, empN]; rfl
theorem name_in (y) : 0 < val (name y) ∧ val (name y) < 2 ^ 256 - 1 := by
  have := val_lt ((H (two 12 0 y [])).take 32)
  rw [show List.length _ = 32 by simp] at this
  rw [name, nmf, val_le]; omega
theorem gap_ok {T : Tables} (e0 : T.e0 = val (empN 19)) (R : RelFull c hm x po w s z) {j f d} (hj : j < 2)
    (e : (w.ins j).real = true → ∀ f, frame 10 f d = (w.ins j).o.yc c f) : let r := gapOf x w z j f; (∀ t < 4, (r.k t).length = 32) ∧ r.t < 3 ∧ r.x < 342 ∧
    (val (r.k r.t) < val (name (H (frame 10 f d))) ∧ val (name (H (frame 10 f d))) < val (r.k (r.t + 1))) ∧ (∀ t < 19, (r.p t).2.length = 64) ∧
    val (climb 25 r.p (H (frame 24 0 r.leaf)) 19) ^^^ T.e0 = if (w.ins j).b ≤ f then T.tw x f r.x else 0 := by
  unfold gapOf; split
  · rename_i h
    obtain ⟨a, b, d, g, p, q⟩ := R.read j hj h.1 f h.2.1 h.2.2
    exact ⟨a, b, d, e h.1 f ▸ g, p, by rw [q, if_pos h.2.1, Tables.tw, if_pos h.2.2, Nat.xor_comm]⟩
  · rename_i h
    refine ⟨fun t _ => by simp only [idle]; split <;> simp, by decide, by decide, ⟨(val_zero 32).trans_lt (name_in _).1, (name_in _).2.trans_eq ((val_le 32 (2 ^ 256 - 1)).trans (by decide)).symm⟩,
      fun t _ => padN_len' t, ?_⟩
    rw [idle_up, ← e0, Nat.xor_self]; split
    · rw [Tables.tw, if_neg fun l => h ⟨by_contra fun r => by have := (R.ins j hj).2.2.2.1 (Bool.eq_false_iff.2 r); omega, ‹_›, l⟩]; exact (Nat.xor_self _).symm
    · rfl
namespace Tables
structure Full (T : Tables) (hm : Str) : Prop where
  n : T.TN = 342 ∧ 64 * T.be = 64 + 2 * T.K ∧ 0 < T.K
  e0 : T.e0 = val (empN 19)
  sl : ∀ n < T.g.size, T.slot[T.g[n]!]! = n
  c0 : ∀ a < 64, T.c 0 a = (if a < 30 then 1 else if a < 59 then 3 else 5) ∧ T.P[a]! = []
  cR : ∀ n < 2 * T.K, T.c (1 + n / 64) (n % 64) = 4 ∧ T.P[64 + n]! = [⟨22, 2, 21, 13, n % T.K⟩]
  has : ∀ h < T.be, ∀ s < 4, ∀ i < 23, (if h = 0 then 3 < i || i % 2 = 0 && (s = 2 || s = 1 && i = 2) else i = 22 && s = 3) = true ∨ T.has (32 * (4 * h + s) + i) = true
  g : T.gate8 0 = true ∧ T.gate8 1 = true
  root : T.lhas 4 ((21, 13, 0), 512, [.cp (.loc 21 3 4) 0, .k T.e0]) = true
  l1 : T.lfull 1 [(0, 2), (0, 3)] (boxL 0 ++ boxL 2) = true
  l3 : T.lfull 3 [] (andL 0 1 :: (boxL 0 ++ boxL 2)) = true
  l5 : T.lfull 5 [] (wideL 0 ++ wideL 2) = true
  l4 : T.lfull 4 [(21, 13)] (((2, 9, 320), 64, [.cp (.loc 2 0 7) 0]) :: readL) = true
  tri : tri (fsteps (linB ())) = true
  X : T.xfull (.ofList (([] :: (linB () ++ testB hm T.K)).map nf)) = true
variable {T : Tables}
attribute [local irreducible] lfull lhas gate8 ByteValidator.tri xfull linB testB in
theorem full_of (h : T.full hm = true) : T.Full hm := by
  rw [full, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, nat_all] at a b
  exact ⟨⟨a.1.1.1.1.1.1.1, a.1.1.1.1.1.1.2, a.1.1.1.1.1.2⟩, a.1.1.1.1.2, a.1.1.1.2, a.1.1.2, a.1.2, fun h l s m i n => Bool.or_eq_true_iff.1 (a.2 h l s m i n),
    b.1.1.1.1.1, b.1.1.1.1.2, b.1.1.1.2, b.1.1.2, b.1.2, b.2, d, e⟩
/-- The cells of the fill, and the valuation that reads them. -/
def XF (T : Tables) (x : Stmt) (w : Wit) (z : More) (v : Row → ℕ → F2) : Cel → ℕ → F2 := cellOf (strips T.K x w z v)
def xi (T : Tables) (x : Stmt) (w : Wit) (z : More) (v : Row → ℕ → F2) : Row → ℕ → F2
  | .cell h a i t y, n => if !y || x.p = 1 then T.XF x w z v (a, i, 4 * h + t) n else 0
  | r, n => v r n
variable {v : Row → ℕ → F2} {m : Fin T.nw → Fin 64 → F2[X]}
theorem xi_cell (h a i t) : T.xi x w z v (.cell h a i t false) = T.XF x w z v (a, i, 4 * h + t) := rfl
theorem xi_g0 : ∀ a, g0 a = true → T.xi x w z v a.1 a.2 = v a.1 a.2
  | (.cell h a i t y, n), e => by
    simp only [g0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
    obtain ⟨⟨⟨⟨⟨rfl, p⟩, q⟩, r⟩, rfl⟩, u⟩ := e
    exact (cell0 T.K v r p (by omega) n).trans (by rw [if_pos (by omega)]; exact tab_get _ u)
  | (.one, _), _ | (.pub, _), _ | (.port, _), _ | (.loc .., _), _ => rfl
theorem xi_bx {b t n} (hb : b < 128) (ht : t < 4) (hn : n < 1600) : v (bx b t) n = T.xi x w z v (bx b t) n :=
  (xi_g0 (bx b t, n) (by simp [g0, bx]; omega)).symm
theorem key_eq {o} (h : o < 128) : le 128 (fldB (v (bx o 0)) 0 1024) = bs (T.xi x w z v (bx o 0)) 0 128 :=
  congrArg _ ((fldB_eq ..).trans (fld_ext fun _ _ => xi_bx h (by omega) (by omega)))
theorem glue_at {N} (hN : N < 2 * T.K) (j2 : N / T.K < 2) (n) (l : n < 1600) : T.xi x w z v (.cell (1 + N / 64) (N % 64) 22 0 false) n =
    tb (glue0 (bs (T.xi x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128) (N % T.K) (w.ins (N / T.K)).b) n :=
  (cellR T.K v (by omega) hN n).trans (by rw [(stripR_glue ..).1, tab_get _ l, key_eq (T := T) (x := x) (w := w) (z := z) (by omega)]; rfl)
variable (k : T.Ok) (Φ : T.Full hm)
include k Φ
theorem bit_at {h a i t} (hh : h < T.be) (ha : a < 64) (hi : i < 23) (ht : t < 4)
    (e : (if h = 0 then 3 < i || i % 2 = 0 && (t = 2 || t = 1 && i = 2) else i = 22 && t = 3) = false) :
    T.bit (T.rowsOf (T.XF x w z v) m) (a, i, 4 * h + t) = T.XF x w z v (a, i, 4 * h + t) :=
  bit_rows k Φ.sl ha (by omega) ((Φ.has h hh t ht i hi).resolve_left (by rw [e]; decide)) (mk_all _ _ _)
theorem call0 {a i} (ha : a < 64) (hi : i < 2) : let ν := T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a
    (CallAt ν (2 * i + 1) (T.xi x w z v (bx (2 * a + i) 0)) (if a < 59 then 1088 else 1600) ∧ ν (.loc (2 * i + 1) 0 0) 1663 = b2 (selP z (2 * a + i))) ∧
    (∀ n < 1600, ν (.loc (2 * i) 0 0) n = T.xi x w z v (bx (2 * a + i) 0) n) ∧ ∀ n < 1600, ν (.loc (2 * i) 3 0) n = T.xi x w z v (bx (2 * a + i) 3) n := by
  have e : ∀ t, bx (2 * a + i) t = .cell 0 a (2 * i) t false := fun t => by rw [bx, show (2 * a + i) / 2 = a by omega, show (2 * a + i) % 2 = i by omega]
  refine ⟨(callAt (y := v (bx (2 * a + i) 0)) (s2 := 0) (om := 0) (fun _ _ _ => rfl) (fun t l n => ?_) fun n l => xi_bx (by omega) (by omega) (by split at l <;> omega)).1,
    fun n _ => by rw [nu_loc, bit_at k Φ k.n.1 ha (by omega) (by omega) (by interval_cases i <;> rfl), e, xi_cell],
    fun n _ => by rw [nu_loc, bit_at k Φ k.n.1 ha (by omega) (by omega) (by interval_cases i <;> rfl), e, xi_cell]⟩
  rw [bit_at k Φ k.n.1 ha (by omega) l (by interval_cases i <;> rfl), e]
  exact (cell0 T.K v l ha (by omega) n).trans (by rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]; rfl)
variable (V : Sol (T.xi x w z v) c x po w s z) (R : RelFull c hm x po w s z) (fit : Stmt.Fits {x with stub := zero 420}) (pid : x.pid = c.pid) (hK : x.K = T.K)
include V R fit pid
theorem boxes_back {a} (ha : a < 59) : ∀ f ∈ boxL 0 ++ boxL 2, Holds (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a) f.2 := by
  have : ∀ i < 2, ∀ f ∈ boxL (2 * i), Holds (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a) f.2 := fun i l => by
    obtain ⟨⟨p, q⟩, r, t⟩ := call0 (x := x) (po := po) (w := w) (z := z) (v := v) (m := m) k Φ (by omega : a < 64) l
    rw [if_pos ha] at p
    exact box_back (vw 0 a) p r t (V.O _ (by omega)) fun j u => by rw [q]; exact half ((tests V R fit pid).2.1 _ (by omega)) j u
  exact List.forall_mem_append.2 ⟨this 0 (by omega), this 1 (by omega)⟩
omit R fit pid in
theorem wides_back {a} (ha : 59 ≤ a ∧ a < 64) : ∀ f ∈ wideL 0 ++ wideL 2, Holds (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a) f.2 := by
  have : ∀ i < 2, ∀ f ∈ wideL (2 * i), Holds (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a) f.2 := fun i l => by
    obtain ⟨⟨p, -⟩, r, t⟩ := call0 (x := x) (po := po) (w := w) (z := z) (v := v) (m := m) k Φ ha.2 l
    rw [if_neg (by omega)] at p
    exact wide_back p r t (by rw [show 2 * a + i = 118 + (2 * a + i - 118) by omega]; exact V.W _ (by omega))
  exact List.forall_mem_append.2 ⟨this 0 (by omega), this 1 (by omega)⟩
include hK
theorem reads_back {N} (hN : N < 2 * T.K) : let ν := T.nu x po (T.rowsOf (T.XF x w z v) m) (1 + N / 64) (N % 64)
    (∀ y ∈ ((2, 9, 320), 64, [.cp (.loc 2 0 7) 0]) :: readL, Holds ν y.2) ∧
    ∀ j < 512, ν (.loc 21 3 4) j + tb T.e0 j = ∑ i ∈ range 342, tb (T.tw x (N % T.K) i) j * ν (.loc 22 2 0) (64 + i) := by
  have n := Φ.n
  have j2 : N / T.K < 2 := Nat.div_lt_of_lt_mul (by omega)
  have lf := Nat.mod_lt N n.2.2
  have lK : x.K < 1023 := fit.1.1
  obtain ⟨⟨lb, -⟩, ey⟩ := (tests V R fit pid).2.2 _ j2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := gap_ok (f := N % T.K) Φ.e0 R j2 ey
  have row := fun i t (p : i < 23) (q : t < 4) (u : (i = 22 && t = 3) = false) y => (congrFun (bit_at (x := x) (w := w) (z := z) (v := v) (m := m) k Φ
    (by omega : 1 + N / 64 < T.be) (Nat.mod_lt N (by decide)) p q ((if_neg (by omega)).trans u)) y).trans (cellR T.K v q hN y)
  simp only [key_eq (T := T) (x := x) (w := w) (z := z) (by omega : 7 + 49 * (N / T.K) + 7 < 128)] at row
  generalize bs (T.xi x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128 = d, (bs_len _ _ _ : List.length (bs (T.xi x w z v (bx (7 + 49 * (N / T.K) + 7) 0)) 0 128) = 128) = ld at *
  have cl := fun i (l : i < 22) => callAt (ν := T.nu x po (T.rowsOf (T.XF x w z v) m) (1 + N / 64) (N % 64)) (fun _ _ _ => rfl) (fun t q y =>
    (row i t (by omega) q (by simp; omega) y).trans (congrArg (·[y]!) (stripR_call q _ _ _ _ _ l))) fun _ _ => rfl
  obtain ⟨g0, g1, g2⟩ := stripR_glue d (N % T.K) (w.ins (N / T.K)).b (gapOf x w z (N / T.K) (N % T.K)) fun i => if 64 + N < 80 ∧ i < 16 then v (bx 118 0) (16 * i + N) else 0
  exact read_back ld (by omega) lb a1 a2 a3 a4 a5 a6 (vw _ _) (fun i l => (cl i l).1) (cl 2 (by omega)).2 (fun _ => tab_get (tbB _)) (fun _ l => (tab_get (tbB _) l).symm) rfl rfl
    (fun y _ => (congrFun (nu_loc ..) y).trans ((row 22 0 (by omega) (by omega) rfl y).trans (congrArg (·[y]!) g0)))
    (fun y l => (congrFun (nu_loc ..) y).trans ((row 22 1 (by omega) (by omega) rfl y).trans ((congrArg (·[y]!) g1).trans (tab_get _ l))))
    fun y l => (congrFun (nu_loc ..) y).trans ((row 22 2 (by omega) (by omega) rfl y).trans ((congrArg (·[y]!) g2).trans (tab_get _ l)))
theorem cross_all : ∀ l ∈ testB hm T.K, ev (T.xi x w z v) l = 0 := by
  obtain ⟨⟨a, b, d, e⟩, -, g⟩ := tests V R fit pid
  have n := Φ.n
  have lK : x.K < 1023 := fit.1.1
  simp only [testB, rng2, List.forall_mem_append, fbits_iff V.one, List.mem_filter, List.forall_mem_flatMap, List.forall_mem_map, List.mem_range, readF, List.forall_mem_cons]
  refine ⟨⟨fun f m => a f m.1, b⟩, d, e, fun i p y q => CharTwo.add_eq_zero.mpr ?_, fun N l => ?_⟩
  · have := cellR (x := x) (w := w) (z := z) (i := i) T.K v (by omega : 0 < 4) (by omega : y < 2 * T.K) 1620
    rw [stripR_call (by omega) _ _ _ _ _ (by omega), crow, show y % 64 = y by omega, show 1 + y / 64 = 1 by omega] at this
    exact (this.trans (if_pos (c := 64 + y < 80 ∧ i < 16) (t := v (bx 118 0) (16 * i + y)) (e := 0) ⟨by omega, p⟩)).trans ((xi_bx (b := 118) (t := 0) (n := 16 * i + y) (by omega) (by omega) (by omega)).trans (add_zero _).symm)
  · have j2 : N / T.K < 2 := Nat.div_lt_of_lt_mul (by omega)
    have lf := Nat.mod_lt N n.2.2
    obtain ⟨p, -, q, r⟩ := glue_fld (bs_len ..) (by omega) (g _ j2).1.1 (glue_at (x := x) (w := w) (z := z) (v := v) l j2)
    exact ⟨hfl (p.symm.trans (val_bs ..)), hold fun j u => by rw [← tb_fld (y := T.xi x w z v _) u, q]; exact (add_zero _).symm,
      hnum (l := [_]) (num_cp.trans (r.trans ((g _ j2).1.2.symm.trans (num_cut (by omega)).symm))), nofun⟩
omit k Φ V R fit pid hK in
theorem root_back {ν r e0 f n h a} {S : Finset ℕ} {tw : ℕ → ℕ → ℕ} {bt : Cel → ℕ → F2} (t : ν r n + tb e0 n = ∑ i ∈ S, tb (tw f i) n * bt (a, 22, 4 * h + 2) (64 + i)) :
    ([.cp r 0, .k e0].map (Src.ev ν n)).sum = (([⟨22, 2, 21, 13, f⟩].filter fun y : TP => y.to = 21 ∧ y.pl = 13).map fun y =>
      ∑ i ∈ S, tb (tw y.f i) n * bt (a, y.i, 4 * h + y.s) (64 + i)).sum := by simpa [Src.ev] using t
theorem wit_back (o : ∀ n, v .one n = 1) (L : ∀ l ∈ linB (), ev (T.xi x w z v) l = 0) : (inner x po k).Wit (T.rowsOf (T.XF x w z v) m) := by
  have n := Φ.n
  rintro (⟨⟨h, hh⟩, ⟨a, ha⟩, ⟨t, ht⟩, ⟨p, hp⟩, ⟨u, hu⟩⟩ | ⟨e, he⟩)
  swap
  · refine cross_back he fun b => xfull_ok Φ.X (List.forall_mem_cons.2 ⟨rfl, List.forall_mem_append.2 ⟨L, cross_all k Φ V R fit pid hK⟩⟩) ?_ he
    rintro ⟨_ | _ | _ | ⟨h, a, i, t, y⟩ | _, n⟩ q
    exacts [(o n).symm, (congrFun V.pub n).symm, (congrFun V.hp n).symm, by
      simp only [okA', Bool.and_eq_true, decide_eq_true_eq] at q
      exact ite_congr rfl (fun _ => congrFun (bit_rows k Φ.sl q.1.1 q.1.2 q.2 (mk_all _ _ _)) n) fun _ => rfl, nomatch q]
  cases h with
  | zero =>
    obtain ⟨q, r⟩ := Φ.c0 a ha
    have go : ∀ {cl sk F}, T.c 0 a = cl → T.lfull cl sk F = true → (∀ f ∈ F, Holds (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a) f.2) → (t, p) ∉ sk → _ := fun e l y g =>
      have := lfull_ok rfl (e ▸ l) y ht hp g
      local_back (k := k) hh ha ht hp hu this.1 fun n l => (this.2 n l).trans (by rw [show 64 * 0 + a = a by omega, r]; rfl)
    have s1 : T.nu x po (T.rowsOf (T.XF x w z v) m) 0 a (.loc 0 1 0) = T.xi x w z v (ar a) := (nu_loc ..).trans (bit_at k Φ hh ha (by omega) (by omega) rfl)
    split_ifs at q with b d
    · have G : ∀ y < 64, bv (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 0) (lnB a (512 + y)) = inv8 (bv (T.nu x po (T.rowsOf (T.XF x w z v) m) 0 0) (lnB a y)) := fun y l => by
        have := V.G a b y l
        simp only [bv, lnB, ev, List.map_cons, List.map_nil, ← s1, ← nu_cell] at this ⊢
        exact this
      by_cases g : (t, p) ∈ [(0, 2), (0, 3)]
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at g
        rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [gate_back (p := 0) (by omega) ha hu ⟨q, r⟩ Φ.g.1 G, gate_back (p := 1) (by omega) ha hu ⟨q, r⟩ Φ.g.2 G]
      · exact go q Φ.l1 (boxes_back k Φ V R fit pid (by omega)) g
    · refine go q Φ.l3 (List.forall_mem_cons.2 ⟨and_back (vw 0 a) (fun y _ => congrFun s1 y) ?_, boxes_back k Φ V R fit pid d⟩) nofun
      rw [show a = 30 + (a - 30) by omega]; exact V.A _ (by omega)
    · exact go q Φ.l5 (wides_back k Φ V (by omega)) nofun
  | succ h =>
    have q := Φ.cR (64 * h + a) (by omega)
    have r := reads_back (m := m) k Φ V R fit pid hK (N := 64 * h + a) (by omega)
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
attribute [local irreducible] strips runS fsteps linB in
/-- **The fill meets the tables.** -/
theorem rowsFill : RowsBack := by
  intro T k c hm x po w s z m full fit pid hK R
  have Φ := Tables.full_of full
  have S := tri_ok (baseOf c x po w s z) Φ.tri
  have b : ∀ r, isCell r = false → rdv (baseOf c x po w s z) (runS (fsteps (linB ())) (baseOf c x po w s z)) r = baseOf c x po w s z r :=
    fun r e => funext fun n => if_neg (by rw [e]; decide)
  rw [show fill T.K c x po w s z = strips T.K x w z (rdv (baseOf c x po w s z) (runS (fsteps (linB ())) (baseOf c x po w s z))) by rw [fill, baseOf]]
  generalize rdv _ _ = v at S b
  have S := fun y l => (S y l).imp_right fun h => (h (T.xi x w z v) Tables.xi_g0).trans (evB_eq (ν := T.xi x w z v) _)
  refine Tables.wit_back k Φ (sol_of (fun r e => Eq.trans ?_ (b r e)) (fun h a i t => ?_) S) R fit pid hK (congrFun (b _ rfl)) (steps_ok S).1
  · cases r <;> first | rfl | exact nomatch e
  · split <;> exact funext fun n => by simp [Tables.xi, *]
end ByteValidator
#print axioms ByteValidator.rowsFill
