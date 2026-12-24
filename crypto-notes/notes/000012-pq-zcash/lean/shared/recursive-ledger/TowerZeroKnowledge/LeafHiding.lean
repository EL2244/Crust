import TowerZeroKnowledge.ViewUniformity
/-! THEOREM for the protocol of NL.sound: against every strategy the released view of the honest prover has the law of a witness-free simulator. -/
open Finset Classical Polynomial
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT
variable {F K Sd Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype K] [Fintype F] [CharP K 2] [Fintype Sd] [Fintype Q]
local notation "ι" => algebraMap F K
theorem fx_hist (cs) (p : PT K Cell α) : ∀ h h' x a, h'.length = h.length → play (fx cs) p h = some (h ++ x, a) → play (fx cs) p h' = some (h' ++ x, a) := by
  induction p with
  | ret b => intro h h' x a _ e; simp_all [play]
  | abort => intro _ _ _ _ _ e; cases e
  | send m k ih =>
    intro h h' x a l e
    obtain ⟨u, y⟩ := play_pre _ k _ _ e
    obtain rfl : x = m :: u := by simpa using y.symm
    simpa [play] using ih (h ++ [m]) (h' ++ [m]) u a (by simp [l]) (by simpa [play] using e)
  | coin k ih => intro h h' x a l e; simp only [play, fx, l] at e ⊢; exact ih _ _ _ _ _ l e
theorem play_chal {C} (S) (π : Cell → Option C) (k : C → PT K Cell α) (h) : play S (chal π k) h = (π (S (h ++ [[]]))).bind fun c => play S (k c) (h ++ [[]]) := by
  simp only [chal, play]; cases π (S (h ++ [[]])) <;> rfl
theorem vec_congr {n} {f g : ℕ → K} (e : ∀ i < n, f i = g i) : vec n f = vec n g := List.map_congr_left fun i m => e i (List.mem_range.mp m)
theorem cmb_congr {F : Type} [Field F] (B : ℕ → F[X]) {n} {f g : ℕ → F} (e : ∀ i < n, f i = g i) : cmb B n f = cmb B n g := sum_congr rfl fun i m => by rw [e i (mem_range.mp m)]
namespace SP
variable (P : SP F K Sd Q Msg Cell S) (N : NL F K Cell) (o : K) (px : ℕ → K) (J1 : Finset (ℕ × ℕ)) (J2 : Finset ℕ) (enc : List K → Msg) (dK : Msg → ℕ → K)
abbrev K1 := 16 * P.H + P.r
def Gz (s : Fin (P.r + 1) → Sd × Sd) (f : ℕ → ℕ → F) (g : ℕ → P.kk) : Prop := ∀ x : F, (cmb P.BK P.K1 (g ·)).eval (ι x) = ∑ i : Fin P.w, zv P.B P.e s i x * ι ((cmb P.B N.kd (f i)).eval x)
noncomputable def gF (s : Fin (P.r + 1) → Sd × Sd) (f : ℕ → ℕ → F) (u : ℕ → P.kk) (c : ℕ) : P.kk := u c + epsilon (P.Gz N s f) c
/-- the column at the point x: w symbols and the value of U0 -/
noncomputable def colF (f : ℕ → ℕ → F) (u : ℕ → P.kk) (x : F) : List K := vec P.w (fun i => ι ((cmb P.B N.kd (f i)).eval x)) ++ [(cmb P.BK P.K1 (u ·)).eval (ι x)]
/-- a tail: what follows the coin b, a function of seeds, g, the verifier's state, y and a map from points to columns -/
abbrev Tl := (Fin (P.r + 1) → Sd × Sd) → List K → (ℕ → K) × (ℕ → K) × K → List K → (Fin P.n → List K) → PT K Cell Unit
/-- the tail aborts on coins only and reads the columns at the positions of one coin -/
def TlOK (tl : P.Tl) : Prop := ∀ cs n s, (∀ h g a y c, List.length h = n → play (fx cs) (tl s g a y c) h = none) ∨ ∃ q, ∀ h g a y c, List.length h = n →
  play (fx cs) (tl s g a y c) h ≠ none ∧ ∀ c', (∀ j, c (P.ps q j) = c' (P.ps q j)) → play (fx cs) (tl s g a y c) h = play (fx cs) (tl s g a y c') h
variable (tl : P.Tl)
/-- The honest prover on rows f and U0 = u. -/
noncomputable def prover (f : ℕ → ℕ → F) (u : ℕ → P.kk) : PT K Cell Unit := chal P.seed fun s => .send (vec P.K1 (P.gF N s f u ·)) <| (N.frontP o px P.w (N.G1 J1) (N.G2 P.w J2) f).bind fun b =>
  tl s (vec P.K1 (P.gF N s f u ·)) (N.outF b) (vec N.kd (N.yF P.w b.1 b.2.1 f)) fun x => P.colF N f u (P.pt x)
def tape (τ : N.Th P.w P.t) : List K := (List.ofFn τ.1.1.1.1.1.2).take N.n1 ++ (List.ofFn τ.1.1.1.1.1.1.2 ++ (List.ofFn τ.1.1.1.1.1.2).drop N.n1) ++ [τ.1.1.1.1.2, τ.1.1.2, τ.1.1.1.2]
noncomputable def yE (d : N.Yt) (c : ℕ) : K := if y : c < N.kd ∧ c ≠ N.pc 0 then d ⟨⟨c, y.1⟩, y.2⟩ else 0
noncomputable def yS (A : ℕ → K) (v : K) (d : N.Yt) (c : ℕ) : K := yE N d c + pt1 (N.pc 0) ((v - dot N.kd A (yE N d)) / A (N.pc 0)) c
def Cs (co y : ℕ → K) (d : {i : Fin P.w // ∀ j < 8, N.rm j ≠ i.1} → F) (x : F) (e : ℕ → F) : Prop := (∀ i, e i.1 = d i) ∧ ∑ i : Fin P.w, co i * ι (e i) = (cmb P.BK N.kd y).eval (ι x)
noncomputable def colS (s : Fin (P.r + 1) → Sd × Sd) (g : ℕ → K) (e : ℕ → F) (x : F) : List K := vec P.w (fun i => ι (e i)) ++ [(cmb P.BK P.K1 g).eval (ι x) + ∑ i : Fin P.w, zv P.B P.e s i x * ι (e i)]
/-- The simulator: uniform g, the VERIFIER's front on uniform words, y uniform on its one equation, uniform symbols, cell m and U0 solved (st x = the stratum of x). No table, no witness. -/
noncomputable def simul (st : Fin P.n → Fin P.t) (τ : N.Th P.w P.t × (Fin P.K1 → P.kk)) : PT K Cell Unit := chal P.seed fun s => .send (vec P.K1 fun c => (ex0 τ.2 c : P.kk)) <| (sim enc (N.front dK px) (P.tape N τ.1)).bind fun a =>
  tl s (vec P.K1 fun c => (ex0 τ.2 c : P.kk)) a (vec N.kd (yS N a.2.1 a.2.2 τ.1.1.2)) fun x =>
    P.colS s (fun c => (ex0 τ.2 c : P.kk)) (epsilon (P.Cs N a.1 (yS N a.2.1 a.2.2 τ.1.1.2) (τ.1.2 (st x)) (P.pt x))) (P.pt x)
/-- the coins pass the prover's tests (read on the zero table) -/
def Good (cs : ℕ → Cell) : Prop := view (fx cs) (P.prover N o px J1 J2 tl 0 0) ≠ none
noncomputable def Mw (cs : ℕ → Cell) (Y : ℕ → ℕ → F) (p : ℕ → K) (i : Fin (N.n1 + N.n2)) : K :=
  let wd := ((play (fx cs) (N.midP o px (N.G1 J1) (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p .ret) [[], []]).elim [] (·.1.drop 2)).flatten
  (wd.take N.n1 ++ wd.drop (N.n1 + 16)).getD i 0
variable {P N o px J1 J2 enc dK tl}
theorem fsync (ni : N.NI ≤ N.nc * N.nt) (f f') : Sy (N.frontP o px P.w (N.G1 J1) (N.G2 P.w J2) f) (N.frontP o px P.w (N.G1 J1) (N.G2 P.w J2) f') fun _ _ _ _ => True := by
  rw [NL.frontP, NL.frontP, NL.mid, NL.mid, NL.mid_bind, NL.mid_bind (N.bits _ f')]
  refine (NL.mid_sy ni _ _ _ _ _ _).bind ?_
  rintro _ _ ⟨m, v⟩ ⟨_, v'⟩ _ ⟨rfl, -⟩
  exact .check fun _ => .send (by simp) (.chal fun _ => .check fun _ => .ret trivial)
theorem sync (ni : N.NI ≤ N.nc * N.nt) (ok : P.TlOK tl) (cs f u f' u') (e : view (fx cs) (P.prover N o px J1 J2 tl f u) = none) : view (fx cs) (P.prover N o px J1 J2 tl f' u') = none := by
  simp only [view, prover, play_chal, play, play_bind, Option.map_eq_none_iff] at e ⊢
  cases y : P.seed (fx cs ([] ++ [[]])) with | none => rfl | some s => ?_
  simp only [y, Option.bind_some] at e ⊢
  rcases fsync (P := P) (o := o) (px := px) (J1 := J1) (J2 := J2) ni f f' cs ([] ++ [[]] ++ [vec P.K1 fun c => (P.gF N s f u c : K)]) ([] ++ [[]] ++ [vec P.K1 fun c => (P.gF N s f' u' c : K)]) rfl with a | ⟨x, y, _, _, a, b, l, _⟩
  · rw [a.2]; rfl
  rw [a] at e; rw [b]
  rcases ok cs (x.length + 2) s with k | ⟨q, k⟩
  exacts [k _ _ _ _ _ (by simp [l]), ((k _ _ _ _ _ (by simp)).1 e).elim]
theorem ofFn_getD {n} {l : List K} (e : l.length = n) : (List.ofFn fun i : Fin n => l.getD i 0) = l := List.ext_getElem (by simp [e]) fun i a b => by simp [List.getD, b]
theorem runs (ni : N.NI ≤ N.nc * N.nt) {cs} (ok : P.TlOK tl) (g : P.Good N o px J1 J2 tl cs) : ∃ s m x q n, P.seed (cs 1) = some s ∧ (∀ h g a y c c', List.length h = n + 2 → (∀ j, c (P.ps q j) = c' (P.ps q j)) → play (fx cs) (tl s g a y c) h = play (fx cs) (tl s g a y c') h) ∧ m.r.length = N.NI ∧ N.G1 J1 m.r m.a ∧ N.G2 P.w J2 m ∧ x ≠ 0 ∧
    (∀ Y p p', Mw N o px J1 cs Y p = Mw N o px J1 cs Y p' → ∀ i < N.n1 + N.n2, p i = p' i) ∧ ∀ f pt, ∃ X v, X.length = n ∧ X.flatten = P.tape N (N.uF P.B m x pt (Mw N o px J1 cs) f) ∧
      play (fx cs) (N.frontP o px P.w (N.G1 J1) (N.G2 P.w J2) f) [[], []] = some ([[], []] ++ X, m, x, v) := by
  simp only [Good, view, prover, play_chal, play, play_bind, NL.frontP, NL.mid, NL.mid_bind _ _ _ (N.eP _ _ _), ne_eq, Option.map_eq_none_iff, ← Option.ne_none_iff_exists', Option.ne_none_iff_exists', Option.bind_eq_some_iff] at g
  obtain ⟨_, s, e1, ⟨h2, b⟩, ⟨⟨h1, m, v0⟩, e2, e3⟩, e4⟩ := g
  obtain ⟨X0, rfl⟩ := play_pre _ _ _ _ e2
  replace e2 := fx_hist _ _ _ [[], []] _ _ (by rfl) e2
  have g2 : N.G2 P.w J2 m := by by_contra n; simp [NL.eP, check, n, play] at e3
  simp only [NL.eP, check, if_pos g2, sendK, play, play_chal, Option.bind_eq_some_iff] at e3
  obtain ⟨x, e5, e3⟩ := e3
  replace e5 : N.ch 3 (cs (X0.length + 4)) = some x := by rw [← e5]; simp [fx]
  have x0 : x ≠ 0 := by rintro rfl; simp [play] at e3
  simp only [if_pos x0, play, Option.some.injEq, Prod.mk.injEq] at e3
  have k : ∀ W Y p, ∃ X v, play (fx cs) (N.midP o px (N.G1 J1) W Y p .ret) [[], []] = some ([[], []] ++ X, m, v) ∧ X.length = X0.length := fun W Y p => by
    rcases NL.mid_sy ni W _ Y _ p _ cs _ _ rfl with y | ⟨X, _, ⟨_, v⟩, _, y1, y2, l, _, y3, _⟩
    · cases e2.symm.trans y.2
    · cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (e2.symm.trans y2))); cases e2.symm.trans y2; cases y3; exact ⟨X, v, y1, l⟩
  have k2 : ∀ Y p p', ∃ X v x1 x2 y1 y2, play (fx cs) (N.midP o px (N.G1 J1) (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p .ret) [[], []] = some ([[], []] ++ X, m, v) ∧ X.length = X0.length ∧
      (N.G1 J1 m.r m.a ∧ m.r.length = N.NI) ∧ X.flatten = x1 ++ (vec 16 (N.sF (fun I y c => N.cd (Y I y) c) m.r m.a) ++ x2) ∧ x1.length = N.n1 ∧ y1.length = N.n1 ∧
      List.ofFn (Mw N o px J1 cs Y p) = x1 ++ x2 ∧ List.ofFn (Mw N o px J1 cs Y p') = y1 ++ y2 ∧ (x1 = y1 → x2 = y2 → ∀ i < N.n1 + N.n2, p i = p' i) := fun Y p p' => by
    obtain ⟨X, v, a, l⟩ := k (fun I y c => N.cd (Y I y) c) (fun I y => ι (Y I y)) p
    rcases NL.mid_sy ni _ (fun I y c => N.cd (Y I y) c) _ (fun I y => ι (Y I y)) p p' cs _ _ rfl with y | ⟨_, X', _, _, y1, y2, _, ⟨l', -⟩, _, t1, t2, _, x1, x2, z1, z2, w1, w2, w3, w4, w5, w6⟩
    · cases a.symm.trans y.1
    cases List.append_cancel_left (congrArg (·.1) (Option.some.inj (a.symm.trans y1))); cases a.symm.trans y1
    have w7 : z2.length = N.n2 := by rw [w1, w2] at l'; simp at l'; omega
    have c : ∀ a b s : List K, a.length = N.n1 → s.length = 16 → (a ++ (s ++ b)).take N.n1 ++ (a ++ (s ++ b)).drop (N.n1 + 16) = a ++ b := fun a b s u v => by
      rw [List.take_left' u, ← List.append_assoc a, List.drop_left' (by simp [u, v])]
    refine ⟨X, v, x1, x2, z1, z2, a, l, ⟨t1, t2⟩, w1, w3, w4, ?_, ?_, w6 rfl rfl⟩ <;> unfold Mw
    · simp only [a, Option.elim_some, show ([[], []] ++ X).drop 2 = X from rfl, w1, c _ _ _ w3 (vec_len _ _)]; exact ofFn_getD (by simp [w3, w5])
    · simp only [y2, Option.elim_some, show ([[], []] ++ X').drop 2 = X' from rfl, w2, c _ _ _ w4 (vec_len _ _)]; exact ofFn_getD (by simp [w4, w7])
  obtain ⟨_, _, _, _, _, _, _, _, t, _⟩ := k2 0 0 0
  obtain ⟨q, kq⟩ := (ok cs (X0.length + 2 + 2) s).resolve_left fun y => by rw [y _ _ _ _ _ (by simp [← e3.1])] at e4; cases e4
  refine ⟨s, m, x, q, X0.length + 2, e1, fun h g a y c c' l => (kq h g a y c l).2 c', t.2, t.1, g2, x0, fun Y p p' e => ?_, fun f pt => ?_⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, a, b, c, d, y⟩ := k2 Y p p'
    have := List.append_inj (c.symm.trans (e ▸ d)) (a.trans b.symm); exact y this.1 this.2
  obtain ⟨X, v, x1, x2, _, _, a, l, _, b, c, _, d, _⟩ := k2 (N.sym P.w f) (N.pdF P.w f) 0
  refine ⟨X ++ [vec 3 ([N.e2 P.w f m, N.e1 P.w f m, N.e3 P.w f m].getD · 0), []], N.e2 P.w f m + x * v + x ^ 2 * N.e1 P.w f m + x ^ 3 * N.e3 P.w f m, by simp [l], ?_, ?_⟩
  · simp only [tape, NL.uF, d, List.take_left' c, List.drop_left' c, List.flatten_append, b]; congr 2
  · rw [NL.frontP, NL.mid, NL.mid_bind, play_bind]; erw [a]
    simp only [Option.bind_some, NL.eP, check, if_pos g2, sendK, play, play_chal]
    rw [show fx cs _ = cs (X0.length + 4) from congrArg cs (by simp [l]), e5]; simp only [Option.bind_some, if_pos x0, play, List.append_assoc]; rfl
variable [Fintype Cell] {ε : ℝ} (hP : P.OK ε) (kd : N.kd = 16 * P.H)
include hP kd
theorem gz_ex (s f) : ∃ g, P.Gz N s f g := by
  let φ : F →+* P.kk := (ι).codRestrict P.kk hP.kk.2.1
  let e : Sd → P.kk := fun a => ⟨P.e a, hP.kk.2.2.1 a⟩
  obtain ⟨g, y⟩ := cmb_ex (hP.mon.map φ) P.K1 (∑ i : Fin P.w, (∑ j, C (e (s j).1 * e (s j).2 ^ i.1) * (P.B j).map φ) * (cmb P.B N.kd (f i)).map φ)
    ((degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i _ => SeededPinCounts.deg_mul_lt (d := P.r) (natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_le _ _).trans ((hP.mon.map φ j).2.le.trans (Nat.lt_succ_iff.mp j.2))) (by rw [degree_map]; exact cmb_deg hP.mon _ _) (by rw [kd])))
  refine ⟨g, fun x => ?_⟩
  have := congrArg (fun p : P.kk[X] => ((p.eval (φ x) : P.kk) : K)) y
  have c : ∀ a, ((φ a : P.kk) : K) = ι a := fun _ => rfl
  simp only [cmb.eq_1 _ P.K1, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom] at this
  push_cast at this
  simp only [cmb.eq_1 _ P.K1, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom, zv]
  exact this.symm
variable (h : N.OK ε) (ho : o ≠ 0 ∧ o ≠ 1) (hd : ∀ m, dK (enc m) = (m.getD · 0)) {mk} (z : N.HZ P.w P.t mk J1 J2)
include h ho hd z
theorem same {cs s m x q n M f X v st} (ps : ∀ j, st (P.ps q j) = j) (u) (e1 : P.seed (cs 1) = some s)
    (e2 : ∀ h g a y c c', List.length h = n + 2 → (∀ j, c (P.ps q j) = c' (P.ps q j)) → play (fx cs) (tl s g a y c) h = play (fx cs) (tl s g a y c') h) (g2 : N.G2 P.w J2 m) (x0 : x ≠ 0) (l : X.length = n)
    (t : X.flatten = P.tape N (N.uF P.B m x (fun j => P.pt (P.ps q j)) M f)) (p : play (fx cs) (N.frontP o px P.w (N.G1 J1) (N.G2 P.w J2) f) [[], []] = some ([[], []] ++ X, m, x, v))
    (R : N.Rel (N.bits P.w f) px) : view (fx cs) (P.prover N o px J1 J2 tl f u) = view (fx cs) (P.simul N px enc dK tl st (N.uF P.B m x (fun j => P.pt (P.ps q j)) M f, fun c => P.gF N s f u c)) := by
  have ev : v = dot N.kd (N.outF (m, x, v)).2.1 (N.yF P.w m x f) := (NL.front_post h ho R _ _ _ p).trans (by simp only [NL.outF, fun k => NL.co_sum N P.w m.b m.c x (f · k)]; rfl)
  have gg : ∀ c < P.K1, ((ex0 (fun c : Fin P.K1 => P.gF N s f u c) c : P.kk) : K) = P.gF N s f u c := fun c l => by rw [ex0, dif_pos l]
  replace p := fx_hist _ _ _ [[], vec P.K1 fun c => (P.gF N s f u c : K)] _ _ (by rfl) p
  obtain ⟨_, rfl, p'⟩ := (NL.front_fol hd).sim _ _ _ _ p
  have o1 := z.off.1.trans z.off.2
  have yy : ∀ c < N.kd, yS N (N.outF (m, x, v)).2.1 v (fun c => N.yF P.w m x f c.1) c = N.yF P.w m x f c := by
    have a0 : (N.outF (m, x, v)).2.1 (N.pc 0) ≠ 0 := by simpa only [NL.outF, NL.Aw_nil m z.off.1, mul_zero, add_zero] using g2.1
    generalize (N.outF (m, x, v)).2.1 = A, N.yF P.w m x f = y at *
    have k : ∀ c < N.kd, y c = yE N (fun c => y c.1) c + pt1 (N.pc 0) (y (N.pc 0)) c := fun c l => by by_cases e : c = N.pc 0 <;> simp [yE, pt1, e, l]
    intro c l
    rw [yS, ev, show dot N.kd A y = _ from sum_congr rfl fun c m => congrArg _ (k c (mem_range.mp m)), ← dot, dot_add, dot_one o1, add_sub_cancel_left, mul_div_cancel_left₀ _ a0, ← k c l]
  simp only [view, prover, simul, play_chal, play, play_bind, show fx cs ([] ++ [[]]) = cs 1 from rfl, e1, Option.bind_some, vec_congr gg, ← t]
  erw [p, p']
  simp only [Option.bind_some, NL.uF]
  rw [← vec_congr yy]
  refine congrArg _ (e2 _ _ _ _ _ _ (by simp [l]) fun j => ?_)
  rw [ps j]
  generalize P.pt (P.ps q j) = a
  have c0 : P.Cs N (N.co m.b m.c x) (yS N (N.outF (m, x, v)).2.1 v fun c => N.yF P.w m x f c.1) (fun i => (cmb P.B N.kd (f i.1)).eval a) a fun i => (cmb P.B N.kd (f i)).eval a := ⟨fun _ => rfl, by
    rw [cmb_congr _ yy]
    simp only [NL.yF, NL.g0, fun k => (NL.co_sum N P.w m.b m.c x (f · k)).symm, cmb, BK, eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_hom, map_sum, map_mul, mul_sum, sum_mul, mul_assoc]
    exact sum_comm⟩
  have c1 := epsilon_spec ⟨_, c0⟩
  change colF _ _ _ _ _ = P.colS s _ (epsilon (P.Cs N (N.co m.b m.c x) (yS N (N.outF (m, x, v)).2.1 v _) _ a)) a
  generalize epsilon (α := ℕ → F) _ = e at c1 ⊢
  have ee : ∀ i < P.w, e i = (cmb P.B N.kd (f i)).eval a := by
    generalize hb : (fun i => (cmb P.B N.kd (f i)).eval a) = b at c0
    have k : ∀ i, (∀ j < 8, N.rm j ≠ i) → trunc P.w (fun i => e i - b i) i = 0 := fun i n => by
      unfold trunc; split_ifs with l; exacts [sub_eq_zero.mpr ((c1.1 ⟨⟨i, l⟩, n⟩).trans (c0.1 ⟨⟨i, l⟩, n⟩).symm), rfl]
    have := NL.co_sum N P.w m.b m.c x (trunc P.w fun i => e i - b i)
    rw [← NL.g0, NL.g0_nil fun u q y i w => k i fun j l r => ((z.pm j l).2.2.2.2.1 u q y).2 (r ▸ w), NL.cell_nil fun j l => k _ fun i r => ((z.pm i r).2.2.2.2.2 j l).1.symm] at this
    simp only [trunc, Fin.is_lt, if_true, map_sub, mul_sub, sum_sub_distrib, c0.2, c1.2, sub_self, mul_zero, zero_add] at this
    have := h.xj _ ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 x0))
    intro i l
    rw [congrFun hb i, ← sub_eq_zero]
    by_cases n : ∀ j < 8, N.rm j ≠ i
    · simpa [trunc, l] using k i n
    · push Not at n; obtain ⟨j, r, rfl⟩ := n; simpa [trunc, l] using this j r
  rw [colF, colS, vec_congr fun i l => congrArg ι (ee i l), cmb_congr _ gg, sum_congr rfl fun i _ => by rw [ee i i.2], ← epsilon_spec (gz_ex hP kd s f) a]
  congr 2
  simp only [gF, Subfield.coe_add, cmb, map_add, add_mul, sum_add_distrib, eval_add, add_assoc, CharTwo.add_self_eq_zero, add_zero]
/-- THEOREM. W, U = the table before masking (anything on the mask places); S = any strategy (all hashes, nonce searches and caps). -/
theorem hide (ok : P.TlOK tl) {st} (ps : ∀ q j, st (P.ps q j) = j) (W U) (R : ∀ ω : N.Om P.w (Fin P.K1 → P.kk), N.Rel (N.bits P.w (N.tab mk W ω)) px) (S v) :
    (pr fun ω : N.Om P.w (Fin P.K1 → P.kk) => view S (P.prover N o px J1 J2 tl (N.tab mk W ω) (U + ex0 ω.2)) = some v) =
      pr fun τ => view S (P.simul N px enc dK tl st τ) = some v ∧ P.Good N o px J1 J2 tl fun n => S (v.take n) := by
  simp only [view_fx S]
  generalize (fun n => S (v.take n)) = cs
  by_cases g : P.Good N o px J1 J2 tl cs
  swap
  · refine (pr_false fun ω y => g fun e => ?_).trans (pr_false fun _ y => g y.2).symm
    cases y.symm.trans (sync h.ni.2.1 ok _ _ _ _ _ e)
  obtain ⟨s, m, x, q, n, e1, e2, lr, g1, g2, x0, hM, k⟩ := runs h.ni.2.1 ok g
  have u := (NL.uni (W := W) (Ω := Fin P.K1 → P.kk) z h hP.mon (hP.pt.comp (Function.LeftInverse.injective (ps q))) hM lr g1 g2 x0).add (fun ω (c : Fin P.K1) => P.gF N s (N.tab mk W ω) (U + ex0 ω.2) c) fun d => ⟨(0, d), fun ω => by
    rw [show N.tab mk W (ω + (0, d)) = N.tab mk W ω from funext₂ fun i c => by simp [NL.tab]]
    exact ⟨rfl, funext fun c => by simp [gF, ex0]; ring⟩⟩
  rw [← u.pr]
  refine congrArg pr (funext fun ω => ?_)
  obtain ⟨X, v', l, t, p⟩ := k (N.tab mk W ω) fun j => P.pt (P.ps q j)
  rw [same hP kd h ho hd z (ps q) _ e1 e2 g2 x0 l t p (R ω), and_iff_left g]; rfl
end SP
#print axioms SP.hide
end TowerProofs
