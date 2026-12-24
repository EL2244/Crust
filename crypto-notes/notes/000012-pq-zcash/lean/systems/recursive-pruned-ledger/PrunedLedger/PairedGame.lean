import PrunedLedger.ReleaseKnownNodes
/-! Queries, the box and the whole game -/
namespace PrunedLedger
open Hide Classical
variable {U : Nat} {P : Rows} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat} {R : Rec U}
  {sh o : Sh} {n : T → T} {B : Box} {pl} {σ : Hid (Hon U T) (Id U)} {N : Nat}
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
theorem Inv.hear (I : Inv P ET ω R B pl σ) (v) : Inv P ET ω R B pl (σ.hear v) :=
  ⟨I.link, I.wf, I.know, I.src, fun r a e m k ok => (I.rel r a e m k ok).imp_right (.imp_left (.tail _)),
    fun x m => (I.box x m).imp_right fun g w a =>
      (List.mem_cons.1 (g w a)).elim (fun e => by rw [e]; exact .head _) fun b => .tail _ (.tail _ b), I.plc⟩
/-- H answers alike on both sides -/
theorem ask_det (hP : P.Ok) (k : RecOk P R sh o) (t) (a : List Nat) : ∃ v, ∀ σ n,
    Inv P ET ω R B pl σ → σ.Fix ω tt n → n (.h t (a.map .w)) = .w v := by
  by_cases ht : t = .cm
  swap; exact ⟨_, fun σ n i F => (i.rd hP k F).C.pub ht ((i.rd hP k F).C.F.ws a)⟩
  subst ht
  by_cases c : ∃ op ∈ R.opened, ∃ r ∈ R.rels, r.1 = op.p ∧ ∃ x a0 u0, R.plans[op.p]? = some x ∧
      (∀ s, ∃ y, (x s).2.1.src (op.at s) = some (y, u0) ∧ R.pk s y = .w a0) ∧
      a = [ω (.call .own [op.rcm, a0]), op.ψ, if op.i.isSome then u0 else u0 - r.2.fee]
  · obtain ⟨op, ho, r, hr, e1, x, a0, u0, hx, g, rfl⟩ := c
    refine ⟨word r.2 (match op.i with | some i => .tg (pl op.p (i false)) false | none => .cms),
      fun σ n i F => ?_⟩
    have X := i.rd hP k F
    obtain ⟨e, m⟩ := X.l.ex hx
    obtain ⟨y, g1, g2⟩ := g σ.s
    obtain ⟨b1, b2⟩ := X.W.rcC op ho e m
    have sr := (X.l.made hP k (fee := r.2.fee) hx m g1).2.1
    rw [Option.isSome_map] at sr
    rw [X.C.F.congr (x := .h .cm _) (y := tt (.cm e (op.at σ.s) (y.get ET) _)) ⟨rfl, (X.C.F.ws _).trans
      (X.C.cm_args (tm_rc P _ e _ ▸ X.C.hit b1) (X.C.kn (X.W.pk_w g2)) (tm_ps P _ e _ ▸ X.C.hit b2)).symm⟩]
    cases hi : op.i with
    | none =>
      simp only [Opd.at, hi] at sr g1 ⊢; cases g1
      rw [← i.relw X (k := .cms) hr (e1 ▸ m) trivial, rid, ← show _ = _ from sr, (X.l.ent _ x e hx m).2.1]; rfl
    | some j =>
      simp only [Opd.at, hi] at sr ⊢
      obtain ⟨q, g⟩ := ord_out (E := ET) sr
      rw [← i.plc op ho j hi e m, ord_idx g, ← i.relw X (k := .tg q false) hr (e1 ▸ m) (ord_lt g), rid_out g]; rfl
  refine ⟨ω (.call .cm a), fun σ n i F => ?_⟩
  have X := i.rd hP k F
  refine X.C.F.opn _ _ a (X.C.miss fun z mz t s => c ?_) (X.C.F.ws a)
  have op : Opened n (tt z.1) := s.opened (by
    rw [opened_map, X.C.F.ws]; intro y m; obtain ⟨v, _, rfl⟩ := List.mem_map.1 m; trivial)
  rcases i.src z mz with g | ⟨l, -, g⟩ | ⟨r, hr, e, m, κ, ok, g⟩ | ⟨o', -, e, -, g⟩
  · simp [t] at g
  · rw [g] at t; cases t
  swap; · rw [g] at t; cases h : o'.at σ.s <;> rw [h] at t <;> cases t
  obtain ⟨z, v⟩ := z
  cases z <;> try cases t
  rename_i e' j y u
  obtain ⟨rfl, -, f2, -⟩ := (X.l.makes hP k m r.2.e r.2.fee).2 κ ok _ _ _ _ g.symm
  have w := rc_wf (G := (· ∈ σ.h.plans)) (i := j) (List.mem_of_getElem? m)
  obtain ⟨c', hc⟩ := isW_iff.1 (not_not.1 fun s => X.C.cm_closed s op)
  obtain ⟨z, mz, q⟩ := X.C.entry w.1 (X.C.closed (by simp [w.2])) hc
  obtain rfl := q.eq (.inl (by simp [w.2]))
  obtain ⟨o', ho, p1, rfl⟩ := X.W.rcS _ _ _ _ m mz
  obtain ⟨x, hx, a0, u0, g⟩ := k.opd o' ho
  refine ⟨o', ho, r, hr, p1.symm, x, a0, u0, hx, g, ?_⟩
  obtain ⟨y0, g1, g2⟩ := g σ.s
  rw [← p1] at m f2
  obtain ⟨b1, b2⟩ := X.W.rcC o' ho e' m
  have f4 := f2.symm.trans (X.l.made hP k (fee := r.2.fee) hx m g1).2.2
  simp only [Note.mk.injEq, Option.isSome_map, and_true] at f4
  obtain ⟨rfl, rfl⟩ := f4
  exact List.map_injective_iff.2 (fun _ _ => Tm.w.inj) (((X.C.F.ws _).symm.trans s.2).trans
    (X.C.cm_args (tm_rc P _ e' _ ▸ X.C.hit b1) (X.C.kn (X.W.pk_w g2)) (tm_ps P _ e' _ ▸ X.C.hit b2)))
theorem asks (hP : P.Ok) (k : RecOk P R sh o) : ∀ (D : List Call) (l : List Nat)
    {K : Bool → Hon U T → List Nat → Play Tag},
    (∀ vs, Sim N ω tt sh o (fun s h => K s h vs) fun σ => Inv P ET ω R B pl σ ∧ vs ++ l ⊆ σ.ans) →
    Sim N ω tt sh o (fun s h => each (fun c : Call => (Play.ask c.1 c.2 : M Nat)) D (K s h))
      fun σ => Inv P ET ω R B pl σ ∧ l ⊆ σ.ans
  | [], _, _, h => h []
  | c :: D, l, K, h => by
    obtain ⟨v, g⟩ := ask_det (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) hP k c.1 c.2
    exact Sim.ask (fun σ n i F => ⟨g σ n i.1 F, i.1.hear v, List.cons_subset_cons v i.2⟩)
      (asks hP k D (v :: l) (K := fun s h vs => K s h (v :: vs)) fun vs => (h (v :: vs)).weak
        fun σ n i _ => ⟨i.1, fun _ m => i.2 (List.perm_middle.symm.subset m)⟩)
theorem outs_val {H : Hash Nat} {x w} (v : V P H x w) : ∀ y ∈ x.outs, ∃ t a, y = H t a := by
  obtain ⟨-, v2, v3, -, v5, v6, -⟩ := v
  simp only [Inst.outs, List.cons_append, List.forall_mem_cons, List.forall_mem_append]
  refine ⟨⟨_, _, v2.2.2.symm⟩, ⟨_, _, v3.2.symm⟩, fun y m => ?_, fun y m => ?_⟩
  · rw [v6] at m; simp only [List.mem_flatMap, List.mem_map] at m
    obtain ⟨_, ⟨a, -, rfl⟩, m⟩ := m
    cases a <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at m <;> rcases m with rfl | rfl <;>
      exact ⟨_, _, rfl⟩
  · simp only [Option.mem_toList, Option.mem_def, Option.map_eq_some_iff] at m
    obtain ⟨l, a, rfl⟩ := m; exact ⟨_, _, (v5.2.2 l a).2.2.2⟩
theorem look_mem : ∀ (D : List Call) (vs : List Nat) (c), ((D.zip vs).lookup c).getD 0 ∈ 0 :: vs
  | [], _, _ => .head _
  | _ :: _, [], _ => .head _
  | d :: D, v :: vs, c => by
    have := look_mem D vs c
    rw [List.zip_cons_cons, List.lookup_cons]; split <;> simp at this ⊢; tauto
theorem cms (hP : P.Ok) (k : RecOk P R sh o) : ∀ (l : List (Note Nat)) (ps : List (Note Nat × Nat))
    {K : Bool → (Note Nat → Nat) → Adv U},
    let J := fun (ps : List (Note Nat × Nat)) (σ : Hid (Hon U T) (Id U)) =>
      Inv P ET ω R B pl σ ∧ ∀ y ∈ ps, y.2 ∈ σ.ans ∧ ∀ σ n, Inv P ET ω R B pl σ → σ.Fix ω tt n → n (cmW y.1) = .w y.2
    (∀ cm, Sim N ω tt sh o (fun s h => gameT P S rs (K s cm) h B) (J (l.map (fun x => (x, cm x)) ++ ps))) →
    Sim N ω tt sh o (fun s h => gameT P S rs (askCm l (K s)) h B) (J ps)
  | [], _, _ => fun h => h _
  | x :: l, ps, K => by
    intro J h
    obtain ⟨κ, g⟩ := ask_det (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) hP k .own [x.rcm, x.pk]
    obtain ⟨v, g'⟩ := ask_det (S := S) (rs := rs) (ω := ω) (B := B) (pl := pl) hP k .cm [κ, x.ψ, x.v]
    refine Sim.ask (I' := J ps) (fun σ n i F => ⟨g σ n i.1 F, i.1.hear κ, fun y m => (i.2 y m).imp_left (.tail _)⟩)
      (Sim.ask (I' := J ((x, v) :: ps)) (fun σ n i F => ⟨g' σ n i.1 F, i.1.hear v, List.forall_mem_cons.2
        ⟨⟨.head _, fun σ n i F => ?_⟩, fun y m => (i.2 y m).imp_left (.tail _)⟩⟩)
      (cms hP k l _ (K := fun s cm => K s fun y => if y = x then v else cm y) fun cm => (h _).weak
        fun σ n i _ => ⟨i.1, fun y m => i.2 y ?_⟩))
    · rw [← g' σ n i F]
      exact (i.rd hP k F).C.F.congr ⟨rfl, List.cons_eq_cons.2 ⟨(g σ n i F).trans ((i.rd hP k F).C.w _).symm, rfl⟩⟩
    · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, if_true] at m ⊢
      rcases m with rfl | ⟨z, m, rfl⟩ | m
      · simp
      · by_cases e : z = x <;> simp [e, m]
      · simp [m]
theorem game (hP : P.Ok) (st : ∀ m : Pair U, Step P S rs ω N m) : ∀ (A : Adv2 U) {R B pl sh o}, RecOk P R sh o →
    Sim N ω tt sh o (fun s h => gameT P S rs (side2 P s A R) h B) (Inv P ET ω R B pl)
  | .out b, _, _, _, _, _, _ => .ret b
  | .ask c A, _, _, _, _, _, k =>
    let ⟨v, g⟩ := ask_det hP k c.1 c.2
    .ask (fun σ n i F => ⟨g σ n i F, i.hear v⟩) (game hP st (A v) k)
  | .look A, _, B, _, _, _, k => game hP st (A B) k
  | .boxS x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (game hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addS; split
    · exact ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, i.1.6, i.1.7⟩
    · exact i.1
  | .boxV x w D A, R, B, pl, _, _, k => by
    refine (asks (B := B) (pl := pl) hP k D [] fun vs => (game hP st A (pl := pl) k).weak fun σ n i _ => ?_).weak
      fun σ n i _ => ⟨i, List.nil_subset _⟩
    unfold Box.addV; split
    swap; exact i.1
    refine ⟨i.1.1, i.1.2, i.1.3, i.1.4, i.1.5, List.forall_mem_cons.2 ⟨.inr fun y m => ?_, i.1.6⟩, i.1.7⟩
    rcases List.mem_cons.1 (‹∀ y ∈ x.outs, _› y m) with rfl | q
    · exact .head _
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 q
    exact List.cons_subset_cons 0 (by simpa using i.2) (look_mem D vs _)
  | .move m A, R, B, pl, _, _, k => by
    refine (cms (B := B) (pl := pl) hP k _ [] fun cm => ?_).weak fun σ n i _ => ⟨i, by simp⟩
    split
    swap; exact .ret false
    rename_i c
    refine (st m R B pl cm _ _ (fun s r h B => gameT P S rs (side2 P s (A r) (R.after m r)) h B) k c.1 c.2.1 c.2.2
      fun r B' _ _ _ k' => game hP st (A r) k').weak fun σ n i _ => ⟨i.1, fun t a ha x e => ?_⟩
    have := i.2 (x, cm x) (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.2
      ⟨t, by cases t <;> simp, List.mem_filterMap.2 ⟨a, ha, e⟩⟩)))
    exact ⟨this.1, fun n => this.2 σ n i.1⟩
theorem start : ∀ (l : List Nat) {K : Bool → List Nat → Play Tag}, l.Nodup →
    let I := fun (l : List Nat) (σ : Hid (Hon U T) (Id U)) =>
      σ.π = [] ∧ σ.h = ⟨[], [], []⟩ ∧ ∀ y ∈ σ.D, ∃ a ∉ l, y.1 = .r a
    (∀ vs, Sim N ω tt [] [] (fun s _ => K s vs) (I [])) →
    Sim N ω tt [] [] (fun s _ => each (fun a => dec (sigKey .h (S.sk .h .atom a))) l (K s)) (I l)
  | [], _, _ => fun h => h _
  | a :: l, K, nd => by
    intro I h
    refine Sim.dec (Sim.new (x := fun _ _ => Id.r a) (I := I (a :: l)) (J := fun _ => I l) (fun σ n i F => ⟨?_, fun v => ⟨i.1, i.2.1,
      List.forall_mem_cons.2 ⟨⟨a, (List.nodup_cons.1 nd).1, rfl⟩, fun y m => ?_⟩⟩⟩)
      fun v => start l (K := fun s vs => K s (v :: vs)) (List.nodup_cons.1 nd).2 fun vs => h _)
    · have C : Ctx P S rs ω (fun _ => False) σ.D σ.ans n :=
        ⟨F, fun y m => by obtain ⟨b, -, e⟩ := i.2.2 y m; rw [e]; trivial, nofun⟩
      refine C.fresh trivial (C.closed Tag.noConfusion) fun y m q => ?_
      obtain ⟨b, nb, e⟩ := i.2.2 y m
      cases (q.eq (.inl Tag.noConfusion)).trans e; exact nb (.head _)
    · obtain ⟨b, nb, e⟩ := i.2.2 y m; exact ⟨b, fun c => nb (.tail _ c), e⟩
/-- for each ω with Step, one tree bounds both sides -/
theorem one_tree (hP : P.Ok) (st : ∀ rs (m : Pair U), Step P S rs ω N m) (A : Adv2 U) : ∃ t : Tr, t.WF [] [] ∧
    ∀ s b n, Fix ω [] [] n → UB N ω b (play P S (A.side P s)) [] [] n (t.ev N s b []) := by
  obtain ⟨t, w, h⟩ := start (U := U) (P := P) (S := S) (rs := []) (ω := ω) (N := N) (List.range S.nk)
    (K := fun s rs => gameT P S rs (A.side P s) ⟨[], [], []⟩ ⟨[], [], []⟩) List.nodup_range fun rs => by
      obtain ⟨t, w, h⟩ := game hP (st rs) A (R := ⟨[], [], [], [], [], []⟩) (B := ⟨[], [], []⟩) (pl := fun _ _ => 0)
        (sh := []) (o := []) ⟨nofun, nofun, nofun, nofun, nofun, rfl, nofun⟩
      refine ⟨t, w, fun b σ n i F => ?_⟩
      have e : σ.L (tm P (envT S [])) = σ.L (tm P (envT S rs)) := List.map_congr_left fun y m => by
        obtain ⟨a, -, e⟩ := i.2.2 y m; rw [e]; rfl
      rw [Hid.Fix, e] at F; rw [e, ← i.2.1]
      have r := fun y m => (i.2.2 y m).choose_spec.2
      refine h b σ n ⟨⟨by rw [i.2.1]; rfl, by rw [i.1]; rfl, by rw [i.2.1], nofun, by rw [i.2.1]; exact .nil⟩, fun y m => r y m ▸ trivial,
        ⟨fun _ _ _ m => (nomatch r _ m), nofun, fun _ _ _ _ m => by simp [i.2.1] at m, nofun, by rw [i.2.1]; nofun, nofun⟩,
        fun y m => .inl (r y m ▸ .head _), nofun, nofun, nofun⟩ F
  exact ⟨t, w, fun s b n F => h b ⟨s, [], ⟨[], [], []⟩, [], []⟩ n ⟨rfl, rfl, nofun⟩ F⟩
end PrunedLedger
