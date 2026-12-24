import TowerProofs.ReferenceSections
/-! The end batching, the PCS, the whole run. -/
open Finset
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IP Fmt
attribute [local irreducible] instFintypeQ
namespace Cx
variable {Msg Cell α β γ δ : Type} [Fintype Cell] {C : Cx Msg Cell} {f : Fmt} {R : α → β → Prop}
local notation "S0" => C.c.src f.X
theorem HLs.hd : ∀ {l g0 q r L s}, C.HLs f l g0 q r L s → C.HL f l g0 q L
  | _, _, _, [], _, [], h | _, _, _, _ :: _, _, _ :: _, h => h.1
theorem ee_zip (j) : ∀ a b : LV, ((a.zip b).map fun y => C.D y.1 ^ 2 ^ j + C.D y.2 + 1).prod = ee j (C.dl a) (C.dl b)
  | [], _ | _ :: _, [] => rfl
  | x :: a, y :: b => by
    rw [List.zip_cons_cons, List.map_cons, List.prod_cons, ee_zip j a b]
    refine congrArg (· * _) ?_
    simp only [add_pow_char_pow, one_pow]; linear_combination (-(C.D y * C.D x ^ 2 ^ j)) * tw
theorem D_m (j x) (a b : LV) : C.D (prod x ((a.reverse.zip b).map fun y => fr y.1 j + y.2 + 1)) = C.D x * C.E j a b := by
  rw [D_prod, E, show (C.dl a).reverse = C.dl a.reverse from List.map_reverse.symm, ← ee_zip, List.map_map]; simp [Function.comp_def]
theorem tenE_take (j) : ∀ (l : List (Q × Q)) p, tenE j l (p.take l.length) = tenE j l p
  | [], _ => by simp [tenE]
  | _ :: _, [] => rfl
  | _ :: l, _ :: p => by simp [tenE, tenE_take j l p]
theorem sum_idx (F : Tm → ℕ → Q) : ∀ (l : LV) k, ((l.zipIdx k).map fun x => F x.1 x.2).sum = ∑ i ∈ range l.length, F (g l i) (k + i)
  | [], _ => rfl
  | x :: l, k => by rw [List.zipIdx_cons, List.map_cons, List.sum_cons, sum_idx F l, List.length_cons, sum_range_succ', add_comm]; simp [g, add_assoc, add_comm 1]
theorem batch_tr {sb S a x L o} {TF : ℕ → Q} (t : ∀ i < 32, TF i = f.TF i) (h : C.RK f sb S a x) (k : C.RLs f 4 L o) :
    C.Tr γ (f.batch sb (f.pubs S a.rl) a L >>= fun b => f.coins 0 32 >>= fun sg => pure (b, sg))
      (batchX C.dK S0 f.X (IndexMaps.pick 0 · [7, 6, 5, 2, 1, 0]) (IndexMaps.pick 0 · [10, 9, 8, 4, 3]) TF (1 + (3 + 1)) fun k => if k < 1 then x else o (k - 1))
      fun b z => z.2 = C.D (f.v0 b.1.2.2 b.2) ∧ ∀ GV : LV, GV.length = f.LN + 16 → z.1 (C.dl GV) = C.D (f.conj a L b.1.1 b.1.2.1 b.2 GV) := by
  obtain ⟨n, k⟩ := k
  iterate 4 (obtain _ | ⟨_, L⟩ := L; · cases n)
  cases List.length_eq_zero_iff.mp (by simpa using n : L.length = 0)
  have k0 := k 0 _ rfl; have k1 := k 1 _ rfl; have k2 := k 2 _ rfl; have k3 := k 3 _ rfl
  have pw5 := fun y => pw_spec (C := C) y (show 0 < 5 by omega)
  simp only [Fmt.batch, G.assoc, G.pure_bind]
  refine tr_ch fun mu => (rounds_tr 11 _ ?_).bind ?_
  · rw [D_ip _ _ _ _ 5 (by simp)]; simp only [sum_range_succ, (pw5 mu).2, Nat.reduceLT]; simp [h.1, k0.1, k1.1, k2.1, k3.1, g]
  rintro r _ ⟨rfl, l⟩
  refine tr_snd (n := 5) fun y _ => tr_ck (fun z => c2 ?_) (tr_ch fun nu => tr_snd (n := 32) fun s ls => tr_ck (fun z => ?_)
    (tr_raw (b := 0 + f.X) (n := 32) (π := fun w (i : Fin 32) => w (if 0 = 1 then 32 - 1 - i else i)) fun sg l3 w hw => tr_ret ⟨?_, fun GV l4 => ?_⟩))
  · rw [← z]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.reduceLT, Nat.reduceSub, if_true, if_false, lt_irrefl, h.2.1 _ l, k0.2.1 _ l, k1.2.1 _ l, k2.2.1 _ l, k3.2.1 _ l, dK_enc, D_prs, List.zipIdx, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, D_mul, Nat.reduceAdd, (pw5 mu).2]
    rw [D_dot]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    show _ = _ * C.D (f.uK sb a r.1) * (_ * C.D (pK _ r.1) + 0 + _) + (_ * C.D (uL 0 _ r.1) * _ + (_ * C.D (uL 1 _ r.1) * _ + (_ * C.D (uL 2 _ r.1) * _ + (_ * C.D (uL 3 _ r.1) * _ + 0)))) + _
    ring
  · rw [D_prs, D_add, D_ip _ _ _ _ 32 (by omega), D_ip _ _ _ _ 5 (by omega)] at z
    simp only [List.map_nil, List.sum_nil, zero_add, D_0, add_zero, pow_zero, pow_one] at z
    refine (sum_congr rfl fun i t => by rw [dK_enc, (pw5 nu).2 i (mem_range.mp t)]).trans ((c2 z).trans (sum_congr rfl fun i t => ?_))
    rw [dK_enc, (eqt_full ([3, 4, 8, 9, 10].map (g r.1))).2 i (mem_range.mp t)]; simp [et, dl, IndexMaps.pick, D_g]
  · simp only [v0, D_dot, List.map_map, Function.comp_def, D_sum, D_sc, D_fr, D_0, add_zero, dK_enc, zero_ne_one, if_false]
    rw [sum_idx fun y j => C.D y * ((s.zipIdx).map fun x => f.TF x.2 * C.D x.1 ^ 2 ^ j).sum, l3, sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [hw _ j.2, sum_idx fun y i => f.TF i * C.D y ^ 2 ^ (0 + j.1), ls]
    exact congrArg _ (sum_congr rfl fun i u => by rw [t i (mem_range.mp u)]; simp)
  · have l5 : (GV.drop 6).length = f.LN + 10 := by simp [l4]
    simp only [conj, zero_ne_one, if_false]
    rw [D_dot, D_0, add_zero, List.map_map, sum_R, sum_range]
    refine sum_congr rfl fun j _ => ?_
    have e : tenE j (eqP (IndexMaps.pick 0 (C.dl r.1) [7, 6, 5, 2, 1, 0])) ((C.dl GV).take 6) = C.E j ([7, 6, 5, 2, 1, 0].map (g r.1)).reverse GV :=
      (tenE_take j _ _).trans (by simp [E, ee, dl, IndexMaps.pick, D_g])
    rw [e, show (C.dl GV).drop 6 = C.dl (GV.drop 6) from List.map_drop.symm]
    simp only [sum_range_succ, range_zero, sum_empty, Nat.reduceLT, Nat.reduceSub, if_true, if_false, lt_irrefl, h.2.2 _ j.2 _ l5, k0.2.2 _ j.2 _ l5, k1.2.2 _ j.2 _ l5, k2.2.2 _ j.2 _ l5, k3.2.2 _ j.2 _ l5,
      hw _ j.2, Function.comp_def, Nat.reduceAdd, wK, wL, icT, T0, ET]
    cases f.pl <;> simp only [D_m, D_dot, D_mul, D_fr, List.zipIdx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.reduceAdd, Nat.reduceLT, (pw5 nu).2, if_true, if_false, Bool.false_eq_true, D_0] <;> ring1
theorem andThen_bind (p : IP Msg Cell α) (q : α → IOP Msg Cell Msg β) (k : β → IOP Msg Cell Msg γ) : (p.andThen q).bind k = p.andThen fun a => (q a).bind k := by
  induction p <;> simp only [IOP.bind, IP.andThen, *]
theorem OracleSection.assoc (p : IOP Msg Cell Msg α) (q : α → IOP Msg Cell Msg β) (k : β → IOP Msg Cell Msg γ) : (p.bind q).bind k = p.bind fun a => (q a).bind k := by
  induction p <;> simp only [IOP.bind, *]
theorem reads_bind (L : TowerProofs.Lv Q Cell Msg) (t) (k : β → IOP Msg Cell Msg γ) : ∀ ys q, (L.reads t ys q).bind k = L.reads t ys fun c => (q c).bind k
  | [], _ => rfl
  | _ :: ys, _ => by simp only [TowerProofs.Lv.reads, IOP.bind, reads_bind L t k ys]
theorem com_bind (L : LvX Q Cell Msg) (q : _ → IOP Msg Cell Msg β) (k : β → IOP Msg Cell Msg γ) : (L.comX C.dK q).bind k = L.comX C.dK fun c => (q c).bind k := by
  simp only [LvX.comX, IOP.bind]; split <;> simp only [andThen_bind]
theorem g_app (a b : LV) (i) : g (a ++ b) (a.length + i) = g b i := by simp [g, List.getD, List.getElem?_append_right]
theorem g_left {a : LV} (b) {i} (h : i < a.length) : g (a ++ b) i = g a i := by simp [g, List.getD, List.getElem?_append_left h]
variable {l g0 q} {L : LvX Q Cell Msg} (h : C.HL f l g0 q L)
include h
theorem pins_tk : C.TK γ (f.pins l g0 q) (L.comX C.dK) (C.PR f g0 q.np) := fun n k is a x => .com (by
  obtain ⟨π, e, p⟩ := h.pin
  have n2 := h.num
  simp only [pins, n2.2.1, e] at x ⊢
  by_cases z : q.np = 0
  · simp only [if_pos z] at x ⊢; exact x _ ⟨z.symm, by omega⟩
  · simp only [if_neg z] at x ⊢
    rw [show 4 * q.np = 2 * (q.np + q.np) by omega]
    refine tr_raw (C := C) (γ := γ) (R := C.PR f g0 q.np) (π := π) (b := q.gf + f.X) (n := q.np * (f.LN + 16 - g0)) (fun o lo w hw => ?_) n k is a x
    refine tr_snd2 fun a d la _ => tr_ret ⟨by simp [ReferenceVerifier.R], fun j t => ?_⟩
    have : (((ReferenceVerifier.R q.np).map (f.ptT l g0 o)).getD j []) = f.ptT l g0 o j := by simp [ReferenceVerifier.R, List.getD, t]
    refine ⟨(p o w lo (lo ▸ hw) j t).trans (by rw [← this]; rfl), (congrArg _ this).trans ?_, (dK_enc _ _).trans (by rw [g_left _ (by omega)]), (dK_enc _ _).trans (by rw [← la, g_app])⟩
    have := Nat.mul_le_mul_right (f.LN + 16 - g0) (Nat.succ_le_of_lt t)
    rw [Nat.succ_mul] at this
    unfold ptT; split <;> simp [sl, lo] <;> omega)
theorem fold_tr {P d} {GV : LV} {v} (p : C.PR f g0 q.np P d) (z : GV.length = g0) : C.Tr γ (rep (fun i s => do
      let c ← rcv 2; let d ← (if i = 0 then pure P.2.2 else rcv q.np); let r ← f.ch q.gf
      pure (s.1 ++ [r], Fmt.quad s.2.1 c r, (ReferenceVerifier.R q.np).map fun j => dot [(r + g (P.1.getD j []) s.1.length, g d j)] (g s.2.2 j))) (fbO l q) 0 (GV, v, P.2.1)) (L.foldX C.dK d (C.D v))
    fun s b => ∃ zs : LV, s.1 = GV ++ zs ∧ zs.length = 0 + L.R ∧ b.1 = C.dl zs ∧ b.2.1 = C.D s.2.1 ∧ ∀ j < q.np, b.2.2 j = C.D (g s.2.2 j) := by
  rw [← h.num.1, LvX.foldX, h.fch, h.num.2.1]
  refine tr_rep (I := fun i (s : LV × Tm × LV) (b : List Q × Q × (ℕ → Q)) => ∃ zs : LV, s.1 = GV ++ zs ∧ zs.length = i ∧ b.1 = C.dl zs ∧ b.2.1 = C.D s.2.1 ∧ ∀ j < q.np, b.2.2 j = C.D (g s.2.2 j)) ?_ _ 0 _ _ _
    ⟨[], by simp, rfl, rfl, rfl, fun j t => (p.2 j t).2.2.1⟩
  rintro _ ⟨_, u, al⟩ ⟨_, _, bl⟩ ⟨zs, rfl, rfl, rfl, rfl, e⟩
  have fin : ∀ (c dd : LV) r (m : ℕ → Q), m 0 = C.D (g c 0) → m 1 = C.D (g c 1) → (∀ j < q.np, (if C.dl zs = [] then d.de j else m (2 + j)) = C.D (g dd j)) →
      ∃ ys : LV, GV ++ zs ++ [r] = GV ++ ys ∧ ys.length = zs.length + 1 ∧ C.dl zs ++ [C.D r] = C.dl ys ∧ quad (C.D u) (m 0) (m 1) (C.D r) = C.D (Fmt.quad u c r) ∧ ∀ j < q.np,
        bl j + (C.D r - (d.eta j).getD (C.dl zs).length 0) * (if C.dl zs = [] then d.de j else m (2 + j)) = C.D (g ((ReferenceVerifier.R q.np).map fun j => dot [(r + g (P.1.getD j []) (GV ++ zs).length, g dd j)] (g al j)) j) :=
    fun c dd r m a b k => ⟨zs ++ [r], by simp, by simp, by simp [dl], by rw [a, b, D_quad], fun j t => by
      rw [ReferenceVerifier.R, g_map _ t, k j t, (p.2 j t).1, ← D_g, dl_len, show bl j = _ from e j t, CharTwo.sub_eq_add, show g ((P.1.getD j []).drop g0) zs.length = g (P.1.getD j []) (GV ++ zs).length by simp [g, z]]
      simp; ring⟩
  cases zs with
  | nil =>
    refine tr_snd (n := 2) fun c _ => ?_
    rw [if_pos List.length_nil, G.pure_bind]
    exact tr_ch fun r => tr_ret (fin c _ r _ (dK_enc _ _) (dK_enc _ _) fun j t => (p.2 j t).2.2.2)
  | cons y zs =>
    show C.Tr γ _ (.send (4 + 2 * q.np) _) _
    rw [show 4 + 2 * q.np = 2 * (2 + q.np) by omega]
    exact tr_snd2 fun c dd lc _ => tr_ch fun r => tr_ret (fin c dd r _ ((dK_enc _ _).trans (by rw [g_left _ (by omega)])) ((dK_enc _ _).trans (by rw [g_left _ (by omega)]))
      fun j t => (dK_enc _ _).trans (by rw [← lc, g_app]))
omit h in
theorem reads_run {t nw is} {a : γ} {qs ys} (e : List.Forall₂ (fun x (y : Fin L.c.n) => C.pos x = y) qs ys) : ∀ v k,
    C.Run (k ((List.range qs.length).map fun i => L.dec (C.enc (C.vals (v + nw * i) nw)))) is a → C.Run (L.toLv.reads t ys k) (.opn t nw qs v :: is) a := by
  induction e with
  | nil => exact fun _ _ => .opn0
  | cons e _ ih => exact fun v k x => by rw [TowerProofs.Lv.reads, ← e]; exact .opn (ih _ _ (by simpa [List.range_succ_eq_map, Function.comp_def, mul_add, add_assoc, add_comm nw] using x))
omit h in
theorem sum_zq {τ} (F : τ → Q) : ∀ (a : List τ) (o : LV), ((a.zip o).map fun x => F x.1 * C.D x.2).sum = ∑ i ∈ range a.length, C.D (g o i) * (a[i]?.map F).getD 0
  | [], _ => rfl
  | _ :: _, [] => by simp [g]
  | x :: a, y :: o => by rw [List.zip_cons_cons, List.map_cons, List.sum_cons, sum_zq F a o, List.length_cons, sum_range_succ', add_comm, mul_comm]; rfl
theorem qry_tk {t P d A} {zs al : LV} {bl v} {F : LV → LV → G α} {K : Ev Q → Q → (β → _) → _} (p : C.PR f g0 q.np P d) (lz : zs.length = L.R) (b : ∀ j < q.np, bl j = C.D (g al j))
    (k : ∀ o w A', (∀ GV : LV, GV.length = f.LN + 16 → A' (C.dl (GV.drop (g0 + L.R))) = A (C.dl (zs ++ GV.drop (g0 + L.R))) + C.SS (f.wts q (g0 + L.R) P.1 o GV)) →
      C.TK γ (F o w) (K A' (C.D (ip ((ReferenceVerifier.R q.t).map fun i => ip (f.colT l q (sl w (nwO l q * i) (nwO l q))) (eql zs)) o (ip (o.drop (q.t + (q.t + 3) / 4)) al v)))) R) :
    C.TK γ (raw q.gq (q.t + (q.t + 3) / 4 + q.np) >>= fun o => new (nwO l q * q.t) (.opn t (nwO l q) ((qsT q o).map bitsT)) >>= F o) (fun k => L.qryX t d (C.dl zs) A (C.D v) bl fun A' u => K A' u k) R := by
  obtain ⟨π, e, s⟩ := h.qch
  obtain ⟨-, n2, n3, n4⟩ := h.num
  simp only [LvX.qryX, e]
  refine TK.bind (C := C) (γ := γ) (R' := R) (tr_raw (b := q.gq) (n := q.t + (q.t + 3) / 4 + q.np) (lab := L.lq) (f := pure) (k := .ret)
    (π := fun w => (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np)))
    (R := fun o z => ∃ w, o.length = q.t + (q.t + 3) / 4 + q.np ∧ (∀ i < o.length, w i = C.D (g o i)) ∧ z = (π w, fun j : Fin (L.np + L.t) => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np))) fun o lo w hw => tr_ret ⟨w, lo, lo ▸ hw, rfl⟩)
    (f := fun o => new (nwO l q * q.t) (.opn t (nwO l q) ((qsT q o).map bitsT)) >>= F o) ?_
  rintro o _ ⟨w, lo, hw, rfl⟩ n k' is a x
  obtain ⟨lq, s⟩ := s o w lo hw
  refine reads_run (List.forall₂_map_left_iff.mpr (s.imp fun _ _ y => y.1)) _ _ ?_
  have sp : ∀ F : ℕ → Q, ∑ j : Fin (L.np + L.t), w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np) * F j =
      ∑ j ∈ range q.np, C.D (g (o.drop (q.t + (q.t + 3) / 4)) j) * F j + ∑ i ∈ range q.t, C.D (g o i) * F (L.np + i) := fun F => by
    rw [Fin.sum_univ_eq_sum_range fun j => w (if j < L.np then L.t + (L.t + 3) / 4 + j else j - L.np) * F j, sum_range_add, n2, n3]
    exact congrArg₂ _ (sum_congr rfl fun j t => by have := mem_range.mp t; rw [if_pos this, hw _ (by omega)]; simp [g])
      (sum_congr rfl fun j t => by have := mem_range.mp t; rw [if_neg (by omega), Nat.add_sub_cancel_left, hw _ (by omega)])
  refine (congrArg (fun u => C.Run (K _ u k') _ a) ?_).mp (k o (vars n (nwO l q * q.t)) _ (fun GV lg => ?_) _ k' is a x)
  · rw [sp (L.vl _ _ _), D_ip _ _ _ _ q.t (by simp [ReferenceVerifier.R]), D_ip _ _ _ _ q.np (by simp; omega), add_comm, add_comm _ (C.D v), add_assoc]
    refine congrArg _ (congrArg₂ _ (sum_congr rfl fun j t => by rw [TowerProofs.Lv.vl, if_pos (n2 ▸ mem_range.mp t), b j (mem_range.mp t)]; simp) (sum_congr rfl fun i t => ?_))
    have t := mem_range.mp t
    have u := Nat.mul_le_mul_left (nwO l q) (Nat.succ_le_of_lt t)
    rw [Nat.mul_succ] at u
    have e : C.vals (n + nwO l q * i) (nwO l q) = C.dl (sl (vars n (nwO l q * q.t)) (nwO l q * i) (nwO l q)) := by
      rw [← dl_vars]; congr; exact List.ext_getElem (by simp [sl, vars]; omega) fun j _ _ => by simp [sl, vars, add_assoc]
    have y := eql_spec (C := C) zs (Nat.two_pow_pos zs.length)
    rw [min_self] at y
    rw [TowerProofs.Lv.vl, if_neg (by omega), Nat.add_sub_cancel_left, ReferenceVerifier.R, g_map _ t, D_ip _ _ _ _ (2 ^ zs.length) (by omega), mul_comm]
    simp only [List.length_map, lq, List.getElem?_map, List.getElem?_range t, Option.map_some, Option.getD_some, mle_eq, TowerProofs.ip, dl_len, e, pow_zero, pow_one, D_0, add_zero]
    exact congrArg _ (sum_congr rfl fun j t => by rw [y.2 j (mem_range.mp t), h.dec _ (by simp [sl, vars]; omega) j (lz ▸ mem_range.mp t), mul_comm])
  · simp only
    rw [sp fun j => if j < L.np then tenE 0 (eqP ((d.eta j).drop L.R)) _ else ((L.ps (π w))[j - L.np]?.map fun x : Fin L.c.n => L.ge x _).getD 0, SS, wts, List.map_append, List.sum_append, List.map_map, List.map_map,
      show C.dl (zs ++ _) = _ from List.map_append, add_comm (∑ j ∈ range q.np, _)]
    refine congrArg _ (congrArg₂ _ (Eq.trans ?_ (sum_zq (fun x => C.D (f.geT (g0 + L.R) GV x)) _ _).symm)
      (Eq.trans ?_ (sum_zq (fun x => C.D (prod 1 ((List.range' (g0 + L.R) (f.LN + 16 - (g0 + L.R))).map fun j => g GV j + g x j + 1))) _ _).symm))
    · rw [lq]; refine sum_congr rfl fun i t => ?_
      have t := mem_range.mp t
      have t1 : i < (qsT q o).length := by omega
      have t2 := s.length_eq ▸ t1
      rw [if_neg (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem t1, List.getElem?_eq_getElem t2]
      exact congrArg _ ((s.get t1 t2).2 GV lg)
    · rw [p.1]; refine sum_congr rfl fun j t => ?_
      have t := mem_range.mp t
      obtain ⟨p1, p2, -⟩ := p.2 j t
      have t1 : j < P.1.length := p.1 ▸ t
      rw [List.getD_eq_getElem _ _ t1] at p1 p2
      rw [if_pos (n2 ▸ t), List.getElem?_eq_getElem t1, p1, dl, ← List.map_drop, List.drop_drop]
      refine congrArg _ ((ee_zip 0 (P.1[j].drop (g0 + L.R)) (GV.drop (g0 + L.R))).symm.trans ?_)
      simp only [Option.map_some, Option.getD_some, D_prod, D_1, one_mul, List.map_map]
      refine congrArg List.prod (List.ext_getElem (by simp only [List.length_map, List.length_zip, List.length_drop, List.length_range']; omega) fun i _ u => ?_)
      have : g0 + L.R + i < f.LN + 16 := by simp only [List.length_map, List.length_range'] at u; omega
      simp only [List.getElem_map, List.getElem_zip, List.getElem_drop, List.getElem_range', Function.comp_def, D_add, D_1, one_mul, pow_zero, pow_one, g, List.getD_eq_getElem _ _ (lg ▸ this), List.getD_eq_getElem _ _ (p2 ▸ this)]
      ring
omit h
theorem tl_tr {a b : LV → List (Tm × Tm)} {GV D : LV} {v n} {A : Ev Q} (m : 0 < f.mf) (d : D.length = f.mf) (e : GV.length + n = f.LN + 16) (w : ∀ r : LV, r.length = n → A (C.dl r) = C.SS (a (GV ++ r) ++ b (GV ++ r))) :
    C.Tr γ (f.tl a b (GV, v, D, fun _ => [])) ((qr C.dK S0 f.X n (C.D v)).bind fun x => check (x.2 = A x.1 * mleX x.1 (trunc f.mf (C.dK (C.enc (C.dl D))))) (.ret ())) fun z _ => z = (GV, D) := by
  obtain rfl : n = f.LN + 16 - GV.length := by omega
  rw [tl]; dsimp only; generalize f.LN + 16 - GV.length = n at *
  refine (rounds_tr n v rfl).bind ?_
  rintro r _ ⟨rfl, l⟩
  refine tr_ck (fun z => c2 ?_) (tr_ret rfl)
  rw [← z, w _ l, D_prs, List.map_singleton, List.sum_singleton, D_dot, List.append_nil, D_0, add_zero]
  refine congrArg (_ * · + _) ?_
  generalize hk : min n 5 = lo
  have p := Nat.two_pow_pos lo
  have p5 : 2 ^ lo ≤ 2 ^ 5 := Nat.pow_le_pow_right two_pos (by omega)
  have c0 : 0 < (f.mf + 31) / 2 ^ lo := Nat.div_pos (by omega) p
  have l1 : (r.1.take lo).length = lo := by simp; omega
  have l2 : (r.1.drop lo).length = n - lo := by simp [l]
  have y := eql_spec (C := C) (r.1.drop lo) c0; have x := eql_spec (C := C) (r.1.take lo) (Nat.two_pow_pos (r.1.take lo).length)
  rw [min_self] at x; rw [l2] at y
  have := sum_app (C.dl (r.1.take lo)) (C.dl (r.1.drop lo)) (n := n - lo) ((dl_len _).trans l1) fun u i => u * C.D (g D i)
  rw [show C.dl (r.1.take lo) ++ C.dl (r.1.drop lo) = C.dl r.1 by simp [dl], show lo + (n - lo) = n by omega] at this
  have big : ∀ i, f.mf ≤ i → C.D (g D i) = 0 := fun i t => by simp [g, List.getD, List.getElem?_eq_none (d ▸ t)]
  rw [mleX, TowerProofs.ip, dl_len, l, sum_congr rfl fun i _ => show _ * trunc f.mf _ i = _ * C.D (g D i) by rw [trunc, dK_enc]; split; rfl; rw [big i (by omega)], this,
    D_ip _ _ _ _ _ (min_le_left _ _), D_0, add_zero]
  refine (sum_subset (range_mono (y.1.le.trans (min_le_right _ _))) fun i t u => sum_eq_zero fun j _ => ?_).symm.trans (sum_congr rfl fun i t => ?_)
  · have : (f.mf + 31) / 2 ^ lo ≤ i := by rw [y.1] at u; simp at t u; omega
    have := Nat.mul_le_mul_left (2 ^ lo) this; have := Nat.div_add_mod (f.mf + 31) (2 ^ lo); have := Nat.mod_lt (f.mf + 31) p
    rw [big _ (by omega), mul_zero]
  · rw [ReferenceVerifier.R, g_map _ (mem_range.mp t), y.2 i (y.1 ▸ mem_range.mp t), D_ip _ _ _ _ (2 ^ lo) (by simp [sl]), D_0, add_zero, mul_sum]
    refine sum_congr rfl fun j u => ?_
    have u := mem_range.mp u
    rw [x.2 j (by rwa [l1]), show g (sl D (i * 2 ^ lo) (2 ^ lo)) j = g D (j + 2 ^ lo * i) by simp [g, sl, List.getD, List.getElem?_take_of_lt u, add_comm, mul_comm]]; ring
theorem opn_nil {t n d A u} : (opnX C.dK S0 f.X [] L t n d A u).bind (β := γ) = fun k => (L.foldX C.dK d u).andThen fun a => .send (2 * L.c.k) fun m => L.qryX t d a.1 A a.2.1 a.2.2 fun A v =>
    ((qr C.dK S0 f.X L.nv v).bind fun b => check (b.2 = A b.1 * mleX b.1 (trunc L.c.k (C.dK m))) (.ret ())).andThen fun _ => k ([a.1], trunc L.c.k (C.dK m)) :=
  funext fun k => by simp only [opnX, andThen_bind, IOP.bind, LvX.qryX, reads_bind]
theorem opn_cons {U s t n d A u} : (opnX C.dK S0 f.X (U :: s) L t n d A u).bind (β := γ) = fun k => (L.foldX C.dK d u).andThen fun a => U.comX C.dK fun d' => L.qryX t d a.1 A a.2.1 a.2.2 fun A v =>
    (opnX C.dK S0 f.X s U n (n + 1) d' A v).bind fun o => k (a.1 :: o.1, o.2) :=
  funext fun k => by simp only [opnX, andThen_bind, IOP.bind, LvX.qryX, reads_bind, com_bind, OracleSection.assoc]
theorem WholeRun.map_bind (φ : α → β) (m : G α) (k : β → G δ) : (φ <$> m) >>= k = m >>= fun a => k (φ a) := G.assoc m _ k
theorem TK.out {m P} {R' : α → δ → Prop} {ψ : β → δ} (h : C.TK γ m P R) (i : ∀ a b, R a b → R' a (ψ b)) : C.TK γ m (fun k => P fun b => k (ψ b)) R' := fun n k l a x => h n _ l a fun b r => x _ (i _ _ r)
theorem SS_app (a b) : C.SS (a ++ b) = C.SS a + C.SS b := by simp [SS]
theorem w_step {GV zs : LV} {A A' : Ev Q} {a b x : LV → List (Tm × Tm)} (w : ∀ u : LV, u.length = f.LN + 16 → GV <+: u → A (C.dl (u.drop GV.length)) = C.SS (a u ++ b u))
    (y : ∀ u : LV, u.length = f.LN + 16 → A' (C.dl (u.drop (GV ++ zs).length)) = A (C.dl (zs ++ u.drop (GV ++ zs).length)) + C.SS (x u)) :
    ∀ u : LV, u.length = f.LN + 16 → GV ++ zs <+: u → A' (C.dl (u.drop (GV ++ zs).length)) = C.SS (a u ++ x u ++ b u) := by
  rintro _ t ⟨r, rfl⟩
  have := w _ t ⟨zs ++ r, (List.append_assoc ..).symm⟩
  rw [show (GV ++ zs ++ r).drop GV.length = zs ++ r by rw [List.append_assoc, List.drop_left]] at this
  rw [y _ t, List.drop_left, this, SS_app, SS_app, SS_app]; ring
theorem cut_step (GV zs t : LV) (l) : cutL (zs.length :: l) ((C.dl (GV ++ zs ++ t)).drop GV.length) = C.dl zs :: cutL l ((C.dl (GV ++ zs ++ t)).drop (GV ++ zs).length) := by
  rw [cutL, List.drop_drop, List.length_append]; simp [dl]
theorem levels_tk : ∀ r s l q L P d (GV : LV) v A (a b : LV → List (Tm × Tm)), C.HLs f l GV.length q r L s → C.PR f GV.length q.np P d →
    (∀ u : LV, u.length = f.LN + 16 → GV <+: u → A (C.dl (u.drop GV.length)) = C.SS (a u ++ b u)) →
    C.TK γ (f.levels (q :: r) l P GV v >>= f.tl a b) (opnX C.dK S0 f.X s L (if l = 0 then 0 else l + 1) (l + 2) d A (C.D v)).bind
      fun z o => GV <+: z.1 ∧ o = (cutL ((L :: s).map (·.R)) ((C.dl z.1).drop GV.length), trunc f.mf (C.dK (C.enc (C.dl z.2))))
  | [], [], l, q, L, P, d, GV, v, A, a, b, ⟨h, k, m⟩, p, w => by
    have n := h.num
    rw [opn_nil, k]
    simp only [levels, G.assoc, WholeRun.map_bind, G.pure_bind, List.append_nil]
    refine TK.bind (fold_tr h p rfl) ?_
    rintro ⟨_, u, al⟩ ⟨_, _, bl⟩ ⟨zs, rfl, lz, rfl, rfl, e⟩
    rw [zero_add] at lz
    have dr : (GV ++ zs).drop ((GV ++ zs).length - (q.fb + if l = 0 then 6 else 0)) = zs := by rw [show _ - _ = GV.length by have := n.1; unfold fbO at this; simp; omega, List.drop_left]
    dsimp only; rw [dr]
    refine tk_snd fun D ld => qry_tk h p lz e fun o c A' y => ?_
    rw [← lz, ← List.length_append] at y
    have := TK.out (tl_tr (γ := γ) (a := fun u => a u ++ f.wts q (GV ++ zs).length P.1 o u) (b := b) (GV := GV ++ zs) (n := L.nv) (A := A') (v := ip ((ReferenceVerifier.R q.t).map fun i => ip (f.colT l q (sl c (nwO l q * i) (nwO l q))) (eql zs)) o (ip (o.drop (q.t + (q.t + 3) / 4)) al u)) m ld (by simp; omega) fun r t => by
        have := w_step w y (GV ++ zs ++ r) (by simp; omega) (List.prefix_append _ _); rwa [List.drop_left] at this)
      (ψ := fun _ => ([C.dl zs], trunc f.mf (C.dK (C.enc (C.dl D))))) (R' := fun z o => GV <+: z.1 ∧ o = (cutL [L.R] ((C.dl z.1).drop GV.length), trunc f.mf (C.dK (C.enc (C.dl z.2)))))
      (by rintro _ _ rfl; exact ⟨List.prefix_append _ _, by simp [cutL, dl, ← lz]⟩)
    simp only [tl, List.append_nil] at this ⊢; exact this
  | u :: r, U :: s, l, q, L, P, d, GV, v, A, a, b, ⟨h, k⟩, p, w => by
    have n := h.num
    rw [opn_cons, levels]
    simp only [G.assoc, G.pure_bind]
    refine TK.bind (fold_tr h p rfl) ?_
    rintro ⟨_, u', al⟩ ⟨_, _, bl⟩ ⟨zs, rfl, lz, rfl, rfl, e⟩
    rw [zero_add] at lz
    have dr : (GV ++ zs).drop ((GV ++ zs).length - (q.fb + if l = 0 then 6 else 0)) = zs := by rw [show _ - _ = GV.length by have := n.1; unfold fbO at this; simp; omega, List.drop_left]
    dsimp only; rw [dr]
    rw [← lz, ← List.length_append] at k
    refine TK.bind (pins_tk k.hd) fun P' d' p' => qry_tk h p lz e fun o c A' y => ?_
    rw [← lz, ← List.length_append] at y
    have := TK.out (levels_tk r s (l + 1) u U P' d' (GV ++ zs) (ip ((ReferenceVerifier.R q.t).map fun i => ip (f.colT l q (sl c (nwO l q * i) (nwO l q))) (eql zs)) o (ip (o.drop (q.t + (q.t + 3) / 4)) al u')) A'
        (fun u => a u ++ f.wts q (GV ++ zs).length P.1 o u) b k p' (w_step w y))
      (ψ := fun o => (C.dl zs :: o.1, o.2)) (R' := fun z o => GV <+: z.1 ∧ o = (cutL ((L :: U :: s).map (·.R)) ((C.dl z.1).drop GV.length), trunc f.mf (C.dK (C.enc (C.dl z.2)))))
      (by rintro ⟨_, _⟩ _ ⟨⟨t, rfl⟩, rfl⟩; exact ⟨⟨zs ++ t, by simp⟩, by rw [List.map_cons (a := L), ← lz, cut_step]⟩)
    rw [if_neg l.succ_ne_zero] at this
    unfold tl at this ⊢; simp only [wts, List.append_assoc] at this ⊢; exact this
end Cx
end TowerProofs.ReferenceVerifier
