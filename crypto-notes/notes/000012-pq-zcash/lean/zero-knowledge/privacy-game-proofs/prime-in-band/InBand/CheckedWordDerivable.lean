import InBand.CheckedRealPayRedo
/-! # The word that an honest Pay or Redo hands out is derivable by the steps, without the call free -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option linter.unusedSectionVars false
variable [Dial] {P : Par} {H : Hash Nat} {L : Led} {U : Nat}
variable (P H L) in
inductive Der : Obj → Prop
  | step {B w D o} : (∀ x ∈ B, Der x) → step { P with loose := false } D (D.map (·.val H)) L B w = some o → Der o
theorem tbl_ok {D : List Call} {t a} (m : (t, a) ∈ D) : tbl D (D.map (·.val H)) t (a.map some) = some (H t a) := by
  have : (a.map some).mapM id = some a := mapM_f2 (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => rfl))
  rw [tbl, this, Option.bind_some, zip_map]
  obtain ⟨v, e⟩ := look_some (l := D.map fun c => (c, c.val H)) (x := (t, a)) (by simpa using m)
  obtain ⟨_, -, g⟩ := List.mem_map.1 (look_mem e); cases g; exact e
theorem cast_some (n : Nat) : ((n : Nat) : Option Nat) = some n := rfl
/-- au opens on a policy of avs -/
def Au (H : Hash Nat) (avs : List Nat) (au : Nat) : Prop := ∃ a ∈ avs, ∃ β, au = H .ak [a, β]
def Pol (P : Par) (H : Hash Nat) (a : Nat) : Prop :=
  ∃ p : Nat × Nat × Nat, ∃ hv, a = H .pol [p.1, p.2.1, p.2.2, hv] ∧ ∀ M, ∃ s, P.sigs p M s
/-- two policies of avs share their word o on m, or one has o = 0 -/
def Tie (H : Hash Nat) (avs : List Nat) (m : Sg) : Prop := ∃ a ∈ avs, once H a m = 0 ∨ ∃ b ∈ avs, a ≠ b ∧ once H a m = once H b m
def lk (H : Hash Nat) (a : Nat) (x : Bool × Nat × Nat) := (x.1, H (if x.1 then .fcw else .rk) [x.2.1, H .ak [a, x.2.2]])
theorem der_auth {a} (g : Pol P H a) (l : List (Bool × Nat × Nat)) (m) :
    Der P H L ⟨.auths (once H a m), 0, (l.map (lk H a)).map fun x => Rc.a x.1 x.2 m⟩ := by
  obtain ⟨p, hv, ha, sg⟩ := g
  obtain ⟨s, g⟩ := sg (m, l.map (lk H a), a)
  let D : List Call := (.pol, [p.1, p.2.1, p.2.2, hv]) :: (.tx, m.ser) :: (.on, [a, H .tx m.ser]) ::
    l.flatMap fun x => [(.ak, [a, x.2.2]), (if x.1 then .fcw else .rk, [x.2.1, H .ak [a, x.2.2]])]
  have t := fun t a (m : (t, a) ∈ D) => tbl_ok (H := H) m
  have t1 := t _ _ (.head _); have t2 := t _ _ (.tail _ (.head _)); have t3 := t _ _ (.tail _ (.tail _ (.head _)))
  have t4 := fun x (m : x ∈ l) (c : Call) (g : c ∈ _) => t _ _ (.tail _ (.tail _ (.tail _ (List.mem_flatMap.2 ⟨x, m, (g : (c.1, c.2) ∈ _)⟩))))
  refine .step (B := 0) (w := .auth p hv m l s) (D := D) nofun ?_
  generalize hT : tbl D _ = T at *
  simp only [List.map_cons, List.map_nil, ← ha] at t1 t3
  have t5 : l.mapM (fun x => (T (if x.1 then .fcw else .rk) [some x.2.1, T .ak [some a, some x.2.2]]).map (x.1, ·)) = some (l.map (lk H a)) :=
    mapM_f2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x m => by
      rw [show T .ak [_, _] = _ from t4 x m _ (.head _), show T _ [_, _] = _ from t4 x m _ (.tail _ (.head _))]; rfl))
  simp [step, hT, once, cast_some, t1, t2, t3, t5, g]
theorem tx_ok {D sg} (m : (.tx, Sg.ser sg) ∈ D) : txid (tbl D (D.map (·.val H))) sg = some (txid H sg) :=
  (tbl_ok (H := H) m).trans (by simp [txid])
theorem der_out {rcm pk v θ au r sg} (a : v ≤ P.M) : let k := rk H false θ [rcm, pk, v] au
    Der P H L ⟨.act (-v), r, {.d k (srt (hn H .cm ⟨pk, v, txid H sg, rcm⟩, hn H .pad ⟨pk, v, k, rcm⟩)) sg}⟩ := by
  intro k
  let D : List Call := [(.out, [θ, rcm, pk, v]), (.rk, [H .out [θ, rcm, pk, v], au]), (.cm, [rcm, pk, v, txid H sg]), (.pad, [rcm, pk, v, k]), (.tx, sg.ser)]
  have t := fun t a (m : (t, a) ∈ D) => tbl_ok (H := H) m
  have t1 := t _ _ (.head _); have t2 := (t _ _ (.tail _ (.head _))).trans (show _ = some k from rfl); have t3 := t _ _ (.tail _ (.tail _ (.head _)))
  have t4 := t _ _ (.tail _ (.tail _ (.tail _ (.head _))))
  have t5 := tx_ok (H := H) (D := D) (sg := sg) (by simp [D])
  refine .step (B := 0) (w := .out rcm pk v [rcm, pk, v, k] θ au r sg) (D := D) nofun ?_
  generalize hT : tbl D _ = T at *
  simp only [List.map_cons, List.map_nil] at t1 t2 t3 t4
  simp [step, hT, rk, hn, cast_some, t1, t2, t3, t4, t5, a]
theorem der_spend {v ψ rcm ak nk h r θ c m sg} (ec : c = hn H .cm ⟨H .pk [ak, nk], v, ψ, rcm⟩)
    (em : m = mk H rcm nk c) (a : v ≤ P.M ∧ 0 < h ∧ h ≤ r ∧ r ≤ L.length ∧ c ∈ vals (L.getD (h - 1) [])) (u : unspent P H L m) :
    Der P H L ⟨.act v, r, {.d (rk H true θ [c] ak) (srt (H .nf [m, P.ix r], H .nf [m, P.ix r + 1])) sg}⟩ := by
  let D : List Call := (.pk, [ak, nk]) :: (.cm, [rcm, H .pk [ak, nk], v, ψ]) :: (.mk, [rcm, nk, c]) ::
    (.sp, [θ, c]) :: (.rk, [H .sp [θ, c], ak]) :: (List.range (P.ix r + 2)).map fun e => (.nf, [m, e])
  have t := fun t a (m : (t, a) ∈ D) => tbl_ok (H := H) m
  have t1 := t _ _ (.head _); have t2 := (t _ _ (.tail _ (.head _))).trans (congrArg some ec.symm)
  have t3 := (t .mk [rcm, nk, c] (by simp [D])).trans (congrArg some em.symm)
  have t4 := t .sp [θ, c] (by simp [D]); have t5 := t .rk [H .sp [θ, c], ak] (by simp [D])
  have t6 := fun e (l : e < P.ix r + 2) => t .nf [m, e] (by simp [D, l])
  refine .step (B := 0) (w := .spend v ψ rcm ak nk h r θ sg) (D := D) nofun ?_
  generalize hT : tbl D _ = T at *
  simp only [List.map_cons, List.map_nil] at t1 t2 t3 t4 t5 t6
  have t3 : mk T (some rcm) (some nk) (some c) = some m := t3
  have g : ∀ e < P.ix r, P.be h ≤ e → (T .nf [some m, some e]).any
      (· ∉ vals ((L.take (e * P.E + P.E - P.off - 1)).drop (e * P.E - P.off - 1)).flatten) := fun e l _ => by
    rw [t6 e (by omega), Option.any_some]
    have : P.ix r ≤ P.be L.length := Nat.div_le_div_right (by omega)
    exact decide_eq_true fun c => of_decide_eq_true (List.all_eq_true.1 u e (List.mem_range.2 (by omega)))
      (vals_mono (List.Subset.trans (List.drop_subset ..) (List.take_subset ..)) c)
  simp only [Par.ix, Par.be] at t6 g ⊢
  simp only [step, Par.ix, Par.be, hT, rk, hn, cast_some, t1, t2, Option.bind_eq_bind, Option.bind_some, t3, if_true, t4, t5,
    t6 _ (Nat.lt_succ_self _), t6 _ (Nat.lt_add_of_pos_right Nat.two_pos), guard, if_pos (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2, g⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)]
  rfl
theorem der_acts {α} {v : α → Int} {d : α → Rc} {r} : ∀ l : List α, l ≠ [] → (∀ x ∈ l, Der P H L ⟨.act (v x), r, {d x}⟩) →
    Der P H L ⟨.act (l.map v).sum, r, l.map d⟩
  | [x], _, g => by simpa using g x (.head _)
  | x :: y :: l, _, g => .step (B := {_, _}) (w := .merge _ _) (D := []) (Multiset.forall_mem_cons.2 ⟨g x (.head _),
      fun _ m => Multiset.mem_singleton.1 m ▸ der_acts (y :: l) nofun fun z m => g z (.tail _ m)⟩)
      (by rw [step, if_pos ⟨Multiset.mem_cons_self .., by simp; exact .inr rfl⟩]; simp)
theorem der_join {r m} : ∀ (as : List Nat) (l : List (Nat × Bool × Nat × Nat)) {o A},
    (∀ a ∈ as, Pol P H a ∧ o < once H a m) → as.Pairwise (once H · m < once H · m) → (∀ x ∈ l, x.1 ∈ as) → Der P H L ⟨.bun o, r, A⟩ →
    ∃ o, Der P H L ⟨.bun o, r, A + l.map fun x => Rc.a (lk H x.1 x.2).1 (lk H x.1 x.2).2 m⟩
  | [], [], _, _, _, _, _, d => ⟨_, by simpa using d⟩
  | [], x :: _, _, _, _, _, g, _ => nomatch g x (.head _)
  | a :: as, l, o, A, c, p, g, d => by
    have p := List.pairwise_cons.1 p
    by_cases e : a ∈ l.map (·.1)
    swap; exact der_join as l (fun b m => c b (.tail _ m)) p.2
      (fun x m => (List.mem_cons.1 (g x m)).resolve_left fun f => e (f ▸ List.mem_map_of_mem m)) d
    have au := der_auth (L := L) (c a (.head _)).1 ((l.filter (·.1 = a)).map (·.2)) m
    obtain ⟨o', d⟩ := der_join (r := r) as (l.filter fun x => !decide (x.1 = a)) (fun b m => ⟨(c b (.tail _ m)).1, p.1 b m⟩) p.2
      (fun x m => (List.mem_cons.1 (g x (List.mem_filter.1 m).1)).resolve_left (by simpa using (List.mem_filter.1 m).2))
      (.step (B := {_, _}) (w := .merge ⟨.bun o, r, A⟩ ⟨.auths (once H a m), 0, _⟩) (D := []) (Multiset.forall_mem_cons.2 ⟨d, fun _ m => Multiset.mem_singleton.1 m ▸ au⟩)
        ((if_pos ⟨Multiset.mem_cons_self .., Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)⟩).trans (if_pos (c a (.head _)).2)))
    refine ⟨o', Eq.mp (congrArg (fun A => Der P H L ⟨_, _, A⟩) ?_) d⟩
    rw [add_assoc, Multiset.coe_add, ← Multiset.coe_eq_coe.2 ((List.filter_append_perm (·.1 = a) l).map _), List.map_append,
      List.map_map, List.map_map]
    congr 3; exact List.map_congr_left fun x m => by rw [of_decide_eq_true (List.mem_filter.1 m).2]; rfl
theorem lift_list {α β} {f : β → α} {p : β → Prop} : ∀ l : List α, (∀ x ∈ l, ∃ y, p y ∧ x = f y) →
    ∃ l' : List β, (∀ y ∈ l', p y) ∧ l = l'.map f
  | [], _ => ⟨[], nofun, rfl⟩
  | x :: l, g => let ⟨y, a, b⟩ := g x (.head _); let ⟨l', c, d⟩ := lift_list l fun z m => g z (.tail _ m)
    ⟨y :: l', List.forall_mem_cons.2 ⟨a, c⟩, by rw [b, d]; rfl⟩
theorem der_feeJoin {pk rcm w au f r e : Nat} {v : Int} {A em fm sg} (a : ((f ≤ fm ∧ fm ≤ w) ∧ ∀ m ∈ em, e ≤ m) ∧ w ≤ P.M ∧ v.natAbs ≤ P.M)
    (o : A = 0 ∧ w = 0 ∧ v = 0 ∨ Der P H L ⟨.act (v + w), r, A⟩) : let c := fcw H ⟨pk, w, code em, rcm⟩ fm au
    Der P H L ⟨.bun 0, r, .f c f (hn H .cm (change H rcm (txid H sg) e (pk, w - f))) v e sg ::ₘ A⟩ := by
  intro c
  let D : List Call := [(.fb, [pk, rcm]), (.fm, [w, H .fb [pk, rcm], code em, fm]), (.fcw, [H .fm [w, H .fb [pk, rcm], code em, fm], au]), (.cm, [H .cg [rcm, me e], pk, w - f, txid H sg]),
    (.cg, [rcm, me e]), (.tx, sg.ser)]
  have t := fun t a (m : (t, a) ∈ D) => tbl_ok (H := H) m
  have t1 := t _ _ (.head _); have t2 := t _ _ (.tail _ (.head _)); have t3 := (t _ _ (.tail _ (.tail _ (.head _)))).trans (show _ = some c from rfl)
  have t4 := t _ _ (.tail _ (.tail _ (.tail _ (.head _)))); have t5 := t _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have t6 := tx_ok (H := H) (D := D) (sg := sg) (by simp [D])
  have a' := eq_true a.1
  replace a := a.2
  rcases o with o | o
  · refine .step (B := 0) (w := .feeJoin none pk rcm w au f v r e em fm sg) (D := D) nofun ?_
    generalize hT : tbl D _ = T at *
    simp only [List.map_cons, List.map_nil] at t1 t2 t3 t4 t5
    simp only [step, hT, fcw, hn, cast_some, t1, t2, t3, t4, t5, t6, change, a, a', Option.bind_eq_bind, Option.bind_some]; simp [o]
  · refine .step (B := {_}) (w := .feeJoin (some ⟨.act (v + w), r, A⟩) pk rcm w au f v r e em fm sg) (D := D)
      (fun _ m => Multiset.mem_singleton.1 m ▸ o) ?_
    generalize hT : tbl D _ = T at *
    simp only [List.map_cons, List.map_nil] at t1 t2 t3 t4 t5
    simp only [step, hT, fcw, hn, show ∀ n : Nat, (n : Option Nat) = some n from fun _ => rfl, t1, t2, t3, t4, t5, t6, change, a, a',
      Option.bind_eq_bind, Option.bind_some]; simp
variable (P H L) in
/-- what a kept plan opens to; vi holds the values of its inputs -/
structure Opens (avs : List Nat) (e : Ent) (vi : List Nat) : Prop where
  len : e.c.length = e.n ∧ vi.length = e.ins.length
  tx : e.t = txid H ⟨(e.cx :: (perm e.c).map (e.c.getD · 0)).insertionSort (· ≤ ·), e.fw, e.v, e.info, e.cells H⟩
  sum : (vi.sum : Int) - ((e.outs.map (·.2)).sum : Nat) = e.v + e.w + e.x ∧ e.w ≤ P.M ∧ e.v.natAbs ≤ P.M ∧
    ∃ θ au, Au H avs au ∧ e.x ≤ P.M ∧ e.cx = rk H false θ [(e.xn H).rcm, e.a, e.x] au
  fw : ∃ au, Au H avs au ∧ e.fw = fcw H ⟨e.a, e.w, code e.em, H .fr [e.z]⟩ e.fm au
  sp : ∀ j x, e.ins[j]? = some x → ∃ ψ rcm ak nk θ c, Au H avs ak ∧ c = hn H .cm ⟨H .pk [ak, nk], vi.getD j 0, ψ, rcm⟩ ∧
    x.1 = mk H rcm nk c ∧ e.c.getD j 0 = rk H true θ [c] ak ∧
    vi.getD j 0 ≤ P.M ∧ 0 < x.2 ∧ c ∈ vals (L.getD (x.2 - 1) [])
  out : ∀ k o, e.outs[k]? = some o → ∃ θ au, Au H avs au ∧ o.2 ≤ P.M ∧
    e.c.getD (e.ins.length + k) 0 = rk H false θ [H .wf [coin H e.z 1 (k + 1), o.2, (e.eks.getD k (0, 0)).2], o.1, o.2] au
theorem Opens.der {avs e vi y x} (pl : ∀ a ∈ avs, Pol P H a) (o : Opens P H L avs e vi) (g : release (U := U) P H e y L = some x) :
    ∃ m, x.made = some m ∧ (Tie H avs m.up.1.sg ∨ Der P H L (wd P m.up.1)) := by
  obtain ⟨⟨g1, g2, -, g3⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
  refine ⟨_, rfl, or_iff_not_imp_left.2 fun tie => ?_⟩
  let wd := e.word H (P.ix y.r) y.f
  let m := (made (U := U) P H e y.r y.f).up.1.sg
  have tx : e.t = txid H m := by rw [o.tx, ← map_getD (perm _), perm_len, o.len.1, List.map_map]; exact congrArg (fun l => txid H ⟨l, _, _, _, _⟩) (ord_names e.n wd).symm
  let net := fun j => if j < e.ins.length then (vi.getD j 0 : Int) else -((e.outs.map (·.2)).getD (j - e.ins.length) 0 : Nat)
  have act : ∀ q ∈ List.range e.n, Der P H L ⟨.act (net (e.act q)), y.r, {.d (wd (.A q)) (srt (wd (.tg q false), wd (.tg q true))) m}⟩ ∧
      ∃ z : Nat × Bool × Nat × Nat, z.1 ∈ avs ∧ (false, wd (.A q)) = lk H z.1 z.2 := fun q m' => by
    have lt : e.act q < _ := act_lt (o.len.1 ▸ List.mem_range.1 m')
    simp only [wd, net, Ent.word, Ent.tg, if_true, Bool.false_eq_true, if_false]
    generalize e.act q = j at *
    cases c : e.ins[j]? with
    | some x =>
      obtain ⟨ψ, rcm, ak, nk, θ, cm, a1, a2, a3, a4, a5, a6, a7⟩ := o.sp j x c
      have := g3 x (List.mem_of_getElem? c)
      rw [if_pos (List.getElem?_eq_some_iff.1 c).1, a4]
      exact ⟨der_spend a2 a3 ⟨a5, a6, this.1, g1, a7⟩ this.2, let ⟨a, b, β, c⟩ := a1; ⟨(a, false, _, β), b, by rw [c]; rfl⟩⟩
    | none =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (List.getElem?_eq_none_iff.1 c)
      have lk : k < e.outs.length := by rw [o.len.1, Ent.n] at lt; omega
      obtain ⟨θ, au, a1, a2, a3⟩ := o.out k _ (List.getElem?_eq_getElem lk)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, Ent.note, Ent.out, tx, a3, getD_lt lk, getD_lt (by simpa using lk), List.getElem_map]
      exact ⟨der_out a2, let ⟨a, b, β, c⟩ := a1; ⟨(a, false, _, β), b, by rw [c]; rfl⟩⟩
  have sum : ((List.range e.n).map fun q => net (e.act q)).sum = e.v + e.w + e.x := by
    have p1 := (perm_perm e.c).map net
    rw [← map_getD (perm _), perm_len, o.len.1, List.map_map] at p1
    rw [← o.sum.1, ← map_getD vi, ← map_getD (e.outs.map _), List.length_map, o.len.2]
    refine p1.sum_eq.trans ?_
    rw [Ent.n, List.range_add, List.map_append, List.sum_append, List.map_map, Nat.cast_list_sum, Nat.cast_list_sum, sub_eq_add_neg,
      List.sum_neg, List.map_map, List.map_map, List.map_map]
    congr 2 <;> refine List.map_congr_left fun j m => ?_
    · simp only [net, List.mem_range.1 m, if_true, map_getD]; rfl
    · simp only [net, Function.comp, Nat.add_sub_cancel_left, if_neg (Nat.not_lt.2 (Nat.le_add_right ..))]
  let nt := fun q : Option Nat => q.elim (-(e.x : Int)) fun q => net (e.act q)
  replace act : ∀ q ∈ ord e.n wd, Der P H L ⟨.act (nt q), y.r, {.d (wd (kA q)) (srt (wd (kT q false), wd (kT q true))) m}⟩ ∧
      ∃ z : Nat × Bool × Nat × Nat, z.1 ∈ avs ∧ (false, wd (kA q)) = lk H z.1 z.2 := fun q c => by
    cases q; swap; exact act _ (List.mem_range.2 (mem_ord.1 c))
    obtain ⟨θ, au, a1, a2, a3⟩ := o.sum.2.2.2
    simp only [wd, nt, kA, kT, Option.elim, Ent.word, Ent.xn, tx, a3]
    exact ⟨der_out a2, let ⟨a, b, β, c⟩ := a1; ⟨(a, false, _, β), b, by rw [c]; rfl⟩⟩
  replace sum : ((ord e.n wd).map nt).sum = e.v + e.w := by
    rw [((ord_perm ..).map nt).sum_eq, List.map_cons, List.sum_cons, List.map_map]; erw [sum]; simp only [nt, Option.elim]; omega
  obtain ⟨au, a1, a2⟩ := o.fw
  have bun := der_feeJoin (P := P) (H := H) (L := L) (pk := e.a) (rcm := H .fr [e.z]) (e := P.ix y.r) (au := au) (r := y.r) (sg := m) ⟨g2, o.sum.2.1, o.sum.2.2.1⟩
    (A := (ord e.n wd).map fun q => Rc.d (wd (kA q)) (srt (wd (kT q false), wd (kT q true))) m)
    (.inr (sum ▸ der_acts _ (List.ne_nil_of_mem (mem_ord.2 (show (kA none).Ok _ from trivial))) fun q m => (act q m).1))
  obtain ⟨l, l1, l2⟩ := lift_list (Rc.a true e.fw m :: m.names.map (.a false · m)) (p := fun z : Nat × Bool × Nat × Nat => z.1 ∈ avs)
    (f := fun x => Rc.a (lk H x.1 x.2).1 (lk H x.1 x.2).2 m) (List.forall_mem_cons.2
    ⟨let ⟨a, b, β, c⟩ := a1; ⟨(a, true, _, β), b, by rw [a2, c]; rfl⟩, List.forall_mem_map.2 (List.forall_mem_map.2 fun q a =>
      (act q a).2.imp fun _ g => ⟨g.1, by rw [← g.2]⟩)⟩)
  let as := avs.dedup.mergeSort (once H · m ≤ once H · m)
  have pm : ∀ {a}, a ∈ as ↔ a ∈ avs := (List.mergeSort_perm ..).mem_iff.trans List.mem_dedup
  obtain ⟨_, this⟩ := der_join as l (fun a b => ⟨pl a (pm.1 b), Nat.pos_of_ne_zero fun c => tie ⟨a, pm.1 b, .inl c⟩⟩)
    (((List.pairwise_mergeSort (by simp only [decide_eq_true_eq]; omega) (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).and
      ((List.mergeSort_perm ..).nodup_iff.2 (List.nodup_dedup avs))).imp_of_mem fun a b c =>
      Nat.lt_of_le_of_ne (of_decide_eq_true c.1) fun d => tie ⟨_, pm.1 a, .inr ⟨_, pm.1 b, c.2, d⟩⟩) (fun x a => pm.2 (l1 x a)) bun
  rw [← l2, ← tx, ← a2] at this
  refine Eq.mp (congrArg _ ?_) (Der.step (B := {_}) (w := .close _) (D := []) (fun _ m => Multiset.mem_singleton.1 m ▸ this)
    (if_pos ⟨Multiset.mem_singleton_self _, rfl⟩))
  simp only [PrimeChecked.wd, recs, made, body, List.zip_map', List.map_map, m, Ent.word]; rfl
theorem Opens.mono {avs e vi L'} (o : Opens P H L avs e vi) (l : L <+: L') : Opens P H L' avs e vi := by
  refine ⟨o.len, o.tx, o.sum, o.fw, fun j x c => ?_, o.out⟩
  obtain ⟨ψ, rcm, ak, nk, θ, cm, a1, a2, a3, a4, a5, a6, a7⟩ := o.sp j x c
  refine ⟨ψ, rcm, ak, nk, θ, cm, a1, a2, a3, a4, a5, a6, ?_⟩
  obtain ⟨l, rfl⟩ := l
  rw [List.getD] at a7 ⊢
  cases c : L[x.2 - 1]? <;> rw [c] at a7; cases a7
  rwa [get_app c]
theorem born_at {c} (b : born L c ≤ L.length) : c ∈ vals (L.getD (born L c - 1) []) := by
  have l : L.findIdx (c ∈ vals ·) < L.length := b
  have := of_decide_eq_true (List.findIdx_getElem (w := l))
  rwa [← getD_lt (d := [])] at this
section
variable {z I outs a π o em fm tx R} (e : rows H z I outs a π o em fm tx = R)
include e
theorem row_in {j x} (c : I[j]? = some x) : row R j = x := by rw [row, ← e, rows, List.getD, get_app (get_app c)]; rfl
theorem row_out {k x} (c : outs[k]? = some x) : row R (I.length + k) = ⟨a, 1, π, 0, 0, fin H (tx k) (mint H z 0 (k + 1) x)⟩ := by
  rw [row, ← e, rows, List.getD, get_app (by rw [List.getElem?_append_right (Nat.le_add_right ..)]; simp [c]; rfl)]; rfl
theorem row_fee : row R (R.length - 1) = ⟨a, 2, π, 0, fm, o.1, o.2, code em, H .fr [z]⟩ := by simp [row, ← e, rows]
end
/-- Pay on taken strings keeps a plan e and releases it; every release of e, then or later (Redo), hands out a derivable word,
if the policies of the wallets held and the throw-away one can sign, unless these tie -/
theorem derivable {y p ω t ws B x ws' B'} (sg : ∀ w ∈ ws, ∀ M, ∃ s, P.sigs (Dial.pol (Wal.a (Prod.fst w))) M s)
    (sg' : ∀ M, ∃ s, P.sigs (0, 1, coin (Ho ω) (ω (.atom (2 * t + 1))) 0 0) M s)
    (g : (scheme (U := U) P).pay y p ω t L ws B = (some x, ws', B'))
    (tk : ∀ x ∈ p.ins.map fun x => (x.1, (note (Ho ω) B.2 x).getD .zero), x.2.pk = x.1.1 ∧ x.2.v ≤ P.M) :
    ∃ w e, ws.head? = some w ∧ ws' = [{ w.1 with plans := w.1.plans ++ [(y.u, e)] }] ∧ release P (Ho ω) e y L = some x ∧
      ∀ y' L' x', L <+: L' → release (U := U) P (Ho ω) e y' L' = some x' → ∃ m, x'.made = some m ∧
      (Tie (Ho ω) (Ho ω .pol [0, 1, coin (Ho ω) e.z0 0 0, coin (Ho ω) e.z0 0 1] :: ws.map fun w => avk (Ho ω) w.1.a (ω (.atom (2 * w.1.a))))
        m.up.1.sg ∨ Der P (Ho ω) L' (wd P m.up.1)) := by
  cases ws; cases g
  simp only [scheme, List.head?_cons, Option.elim, List.tail_cons] at g
  rename_i w ws
  replace g := ite_eq_iff.1 g
  obtain ⟨c, g⟩ | ⟨-, ⟨⟩⟩ := g
  simp only [Prod.mk.injEq] at g
  have il : (p.ins.map fun x => (x.1, (note (Ho ω) B.2 x).getD .zero)).length = p.ins.length := List.length_map _
  generalize p.ins.map (fun x => (x.1, (note (Ho ω) B.2 x).getD Note.zero)) = ins at *
  refine ⟨w, _, rfl, g.2.1.symm, g.1, fun y' L' x' l => (Opens.mono (vi := ins.map (·.2.v)) ?_ l).der
    (List.forall_mem_cons.2 ⟨⟨(0, 1, _), _, rfl, sg'⟩, List.forall_mem_map.2 fun w m => ⟨_, _, rfl, sg w m⟩⟩)⟩
  obtain ⟨⟨g1, -, -, g3⟩, -⟩ := Option.ite_none_right_eq_some.1 g.1
  obtain ⟨⟨-, -, c2, -⟩, c3, ⟨c4, c7, -⟩, -, ⟨c5, c6⟩, -⟩ := c
  clear g
  generalize hl : ins.zip ws = l at *
  generalize hI : l.map (fun x => Row.mk _ _ _ _ _ _) = I at *
  have li : I.length = l.length := by rw [← hI, List.length_map]
  generalize hp : payer (Ho ω) _ _ _ _ _ = π at *
  generalize ha : _ :: (w :: ws).map _ = avs
  have al : ∀ z ∈ l, avk (Ho ω) z.2.1.a (ω (.atom (2 * z.2.1.a))) ∈ avs := fun z m =>
    ha ▸ .tail _ (.tail _ (List.mem_map.2 ⟨z.2, (List.of_mem_zip (hl ▸ m : (z.1, z.2) ∈ _)).2, rfl⟩))
  have ap : ∀ β, Au (Ho ω) avs (Ho ω .ak [π, β]) := fun β => by
    refine ⟨_, ?_, _, rfl⟩
    rw [← hp, payer]
    cases c : Option.or _ _
    · simp only [Option.elim]; rw [← ha]; split; exacts [.head _, .tail _ (.head _)]
    · obtain ⟨z, m, rfl⟩ := List.mem_map.1 (hI ▸ (Option.or_eq_some_iff.1 c).elim List.mem_of_find?_eq_some
        fun c => List.mem_of_head? (Option.ite_none_right_eq_some.1 c.2).2); exact al z m
  generalize hR : rows (Ho ω) _ _ _ _ _ _ _ _ _ = R at *
  have lr : R.length - 1 = l.length + p.outs.length := by simp [← hR, rows, li]
  refine ⟨by simp [lr, Ent.n, c5, il], rfl, ⟨by simp only [List.map_map (l := p.outs), Function.comp_def]; omega, by simp only []; omega, c2, _, _, ap _, by simp only []; omega, by simp only [rkAt, au, row, List.getD, List.getElem?_concat_length]; rfl⟩, ?_, fun j x c => ?_, fun k o c => ?_⟩
  · have := row_fee hR
    exact ⟨_, ap _, by simp only [fwAt, au, this]; rfl⟩
  · simp only [List.getElem?_map, Option.map_eq_some_iff] at c
    obtain ⟨z, c, rfl⟩ := c
    have lt := (List.getElem?_eq_some_iff.1 c).1
    have z1 : ins[j]? = some z.1 := (List.getElem?_zip_eq_some.1 (hl ▸ c)).1
    have := row_in hR (hI ▸ List.getElem?_map.trans (congrArg _ c))
    have pk : z.1.2.pk = pk (Ho ω) z.2.1.a (ω (.atom (2 * z.2.1.a))) (z.2.1.idx ω z.1.1) := by
      have := List.getElem_idxOf (x := z.1.1) (xs := (List.range (z.2.1.n + 1)).map (adv ω z.2.1.a))
        (by simpa [Wal.idx] using Nat.lt_succ_of_le (c6 z (List.mem_of_getElem? c)))
      rw [(tk _ (List.mem_of_getElem? z1)).1]; rw [List.getElem_map, List.getElem_range] at this; exact congrArg Prod.fst this.symm
    have v : (ins.map (·.2.v)).getD j 0 = z.1.2.v := by simp [z1]
    rw [v]
    refine ⟨z.1.2.ψ, _, _, _, ?_, hn (Ho ω) .cm z.1.2, ⟨_, al z (List.mem_of_getElem? c), _, rfl⟩, by simp only [hn, pk]; rfl, rfl, ?_,
      (tk _ (List.mem_of_getElem? z1)).2, Nat.succ_pos _,
      born_at ((g3 _ (List.mem_map_of_mem (List.mem_of_getElem? c))).1.trans g1)⟩
    swap; rw [getD_lt (by simp [lr]; omega)]; simp only [List.getElem_map, List.getElem_range, rkAt, this]; rfl
  · have lt := (List.getElem?_eq_some_iff.1 c).1
    have := li ▸ row_out hR c
    refine ⟨?_, _, ap ?_, by obtain ⟨o', m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? c); exact c3 _ m, ?_⟩
    rotate_left 2; rw [getD_lt (by simpa [lr] using lt)]; simp only [List.getElem_map, List.getElem_range, List.length_map, rkAt, au, this]; rfl
/-- a released form lands in the next block if parse and node take it, its anchor is live, it has not expired,
the window of L has no repeat, and its words are distinct and its cm, pad and change new (its nullifiers are: release tests them) -/
theorem lands_if {ω e y m B} (g : release (U := U) P (Ho ω) e y L = some ⟨[], some m⟩) (a : P.parse m.up.1 ∧ P.node (L ++ [[m.up.1]]))
    (b : P.be (L.length + 1) ≤ P.ix y.r + 1 ∧ (P.exp e.info = 0 ∨ L.length + 1 ≤ P.exp e.info))
    (c : (vals (L.drop ((P.be (L.length + 1) - 1) * P.E - P.off - 1)).flatten).Nodup ∧ (vals [m.up.1]).Nodup)
    (d : ∀ v ∈ vals [m.up.1], v ∈ vals L.flatten → ∃ x ∈ e.ins, ∃ b : Bool, v = Ho ω .nf [x.1, P.ix y.r + b.toNat]) :
    let S := scheme (U := U) P; S.valid [m.up.1] ω L (S.hand m.up B).2 ∧ S.has [m.up.1] m.up ω L B := by
  obtain ⟨⟨g1, -, -, g3⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
  refine ⟨decide_eq_true ⟨List.forall_mem_singleton.2 ⟨by simp [made, body], g1, Multiset.mem_add.2 (.inl (.head _)), a.1⟩,
    List.nodup_singleton _, List.forall_mem_singleton.2 b, ?_, a.2⟩, decide_eq_true ⟨_, .head _, rfl, rfl, rfl, rfl, rfl⟩⟩
  rw [List.drop_append, List.flatten_append, vals, List.flatMap_append]
  have s : ∀ k, (([[(made (U := U) P (Ho ω) e y.r y.f).up.1]].drop k).flatten).Sublist [(made (U := U) P (Ho ω) e y.r y.f).up.1] :=
    fun k => by cases k <;> simp
  refine List.nodup_append.2 ⟨c.1, c.2.sublist ((s _).flatMap _), fun v m _ m' f => ?_⟩
  have m := vals_mono (List.drop_subset ..) m
  obtain ⟨x, k, b, rfl⟩ := d v (f ▸ ((s _).flatMap _).subset m') m
  have : P.ix y.r ≤ P.be L.length := Nat.div_le_div_right (by omega)
  exact of_decide_eq_true (List.all_eq_true.1 (g3 x k).2 _ (List.mem_range.2 (by have := b.toNat_le; omega))) m
#print axioms lands_if
#print axioms derivable
end PrivacyGame.PrimeChecked
