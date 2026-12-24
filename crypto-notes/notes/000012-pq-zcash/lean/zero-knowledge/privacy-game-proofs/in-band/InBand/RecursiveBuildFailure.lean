import InBand.RecursiveStepOpenings
/-! Whether Build fails follows from the books and from public words -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool} {J' : Bool → List (List Nat) → Hon U → Prop} {H : Hist (sig U)} {vs : List Frm} {zs : List Form}
theorem Inv.same (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {l l' v v'} (m : (l, v) ∈ W) (m' : (l', v') ∈ W)
    (e : l.sym σ.s σ.π = l'.sym σ.s σ.π) : v = v' := by
  obtain ⟨x, i, d⟩ := I.val _ m; obtain ⟨x', i', d'⟩ := I.val _ m'
  cases i.fn (e ▸ i'); exact (I.ctx F).val d d'
/-- a drawn word in a block with records sits in an upload that the block holds -/
theorem Inv.held (hP : P.Ok) (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {b Y an v} (hY : Y ∈ b)
    (n1 : N1 P Y) (hv : ∀ j < Y.eff.c, Y.inst P an j ∈ A.B.v) (hs : sgn Y ∈ A.B.s) (m : v ∈ Y.shows ++ [Y.cms]) (o : v ∉ 0 :: σ.ans) :
    ∃ r ∈ A.ups, (holds b r.2 ∧ v ∈ r.2.shows ++ [r.2.cms]) ∧ ∃ i p κ, C.pays.lookup r.1.u = some p ∧ (loc i p r.1 κ, v) ∈ W := by
  have X := I.ctx F
  let rs' := A.ups.flatMap fun r => A.B.v.map fun x => (r.1.u, r.2, x.an)
  have mem : ∀ r ∈ rs', ∃ y i p, ∃ ℓ : Nat × List Nat, ∃ wd, (y, r.2.1) ∈ A.ups ∧ r.1 = y.u ∧ C.toHist.At i y.u p ∧
      r.2.1 = formOf P { p false with memo := srt ℓ.2 } y ℓ.1 wd ∧
      N1 P r.2.1 ∧ ((∀ κ : Key, κ.Ok P p.n → (loc i p y κ, wd κ) ∈ W) ∧ Cells W i p y.u ℓ.2) ∧ ∀ j < r.2.1.eff.c, (.A r.1 j, r.2.1.eff.a j) ∈ W := by
    intro r m; simp only [rs', List.mem_flatMap, List.mem_map] at m
    obtain ⟨z, m, _, _, rfl⟩ := m
    obtain ⟨i, p, ℓ, wd, a, b, c⟩ := k.ups z m
    have := (k.pays _ p a.1).1
    refine ⟨z.1, i, p, ℓ, wd, m, rfl, a, b, by simpa [b, formOf, N1, Eff.c] using this, c, fun j hj => ?_⟩
    have o : (Key.A j).Ok P p.n := by simpa [b, formOf, Eff.c, Key.Ok] using hj
    have := c.1 _ o; rwa [← word_form (p := { p false with memo := srt ℓ.2 }) (y := z.1) (wd := wd) (ℓ := ℓ.1) o, ← b] at this
  have Rl : Rels P rs' (· ∉ 0 :: σ.ans) A.B.v := by
    refine ⟨fun r m => ?_, fun r m r' m' j hj j' hj' e => ?_, fun r m r' m' e => ?_, fun r m j hj => ?_, fun x m => ?_⟩
    · obtain ⟨_, _, _, _, _, -, -, -, -, a, -⟩ := mem r m; exact a
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, a⟩ := mem r m; obtain ⟨_, _, _, _, _, -, -, -, -, -, -, a'⟩ := mem r' m'
      obtain ⟨x, i, d⟩ := I.val _ (a j hj); obtain ⟨x', i', d'⟩ := I.val _ (a' j' hj')
      exact Sym.A.inj (I.inj k F i i' (.inl (X.uniq d (e ▸ d'))))
    · obtain ⟨y, i, p, ℓ, wd, -, u, a, b, -, ⟨c, d⟩, -⟩ := mem r m; obtain ⟨y', i', p', ℓ', wd', -, u', a', b', -, ⟨c', d'⟩, -⟩ := mem r' m'
      have e : y.u = y'.u := u ▸ u' ▸ e
      cases a.1.symm.trans (e ▸ a'.1); cases a.2.trans (e ▸ a'.2).symm
      have : ℓ.2 = ℓ'.2 := List.right_unique_forall₂' («R» := fun j v => (Loc.cell i p y.u j, v) ∈ W)
        (fun _ _ _ m m' => I.same F m m' rfl) d (e ▸ d' : Cells W i p y.u _)
      simp only [b, b', this, formOf, Eff.mk.injEq, true_and, List.map_inj_left, List.mem_range, Prod.mk.injEq]
      exact ⟨fun j o => I.same F (c (.A j) o) (c' (.A j) o) (by simp only [loc, e]), fun g q o =>
        ⟨I.same F (c (.tg q _) o) (c' (.tg q _) o) (by simp only [loc, Loc.sym, Pos.label, e, g]),
         I.same F (c (.tg q _) o) (c' (.tg q _) o) (by simp only [loc, Loc.sym, Pos.label, e, g])⟩⟩
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, a⟩ := mem r m
      obtain ⟨x, i, d⟩ := I.val _ (a j hj); cases i; exact X.not_ans d (X.closed Tag.noConfusion)
    · exact (I.box x m).imp (fun ⟨r, hr, j, hj, e⟩ => ⟨(r.1.u, r.2, x.an),
        List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨x, m, rfl⟩⟩, j, hj, e⟩) fun g w hw c => c (g w hw)
  obtain ⟨r, hr, H⟩ := ring_step hP Rl n1 hv ⟨v, by rw [List.append_assoc]; exact List.mem_append_right _ m, o⟩
  have mm : Y.eff.memo = r.2.1.eff.memo := by
    have c0 := fun r m => (Rl.1 r m).c_pos hP
    have a0 : Y.eff.a 0 = r.2.1.eff.a 0 := by simp only [Eff.a, H.1]
    obtain ⟨z, mz, tx, g⟩ := (I.x.sb _ hs).resolve_right fun c => Rl.hd r hr 0 (c0 r hr) (a0 ▸ c)
    have hz : (z.1.u, z.2, an) ∈ rs' := List.mem_flatMap.2 ⟨z, mz, List.mem_map.2 ⟨_, hv 0 (n1.c_pos hP), rfl⟩⟩
    rcases List.mem_cons.1 g with g | g
    · simp only [sgn, Prod.mk.injEq, Encodable.encode_inj] at g
      rw [g.2.2, (Rl.same r hr _ hz (Rl.2 r hr _ hz 0 (c0 r hr) 0 (c0 _ hz) (a0.symm.trans g.1)).1).1]
    · obtain ⟨j, l, g⟩ := List.mem_map.1 g
      simp only [sgn, Prod.mk.injEq] at g
      have := (Rl.2 r hr _ hz 0 (c0 r hr) j (List.mem_range.1 l) (a0.symm.trans g.1.symm)).2; have := n1.c_pos hP; omega
  obtain ⟨y, i, p, _, wd, mu, -, a, e, n1, ⟨c, -⟩, -⟩ := mem r hr
  have m' : v ∈ r.2.1.shows ++ [r.2.1.cms] := by simpa only [Form.shows, ← H.2.1, ← H.2.2.2.2.1] using m
  obtain ⟨κ, ok, rfl⟩ := word_mem n1 m'
  rw [e] at ok
  exact ⟨_, mu, ⟨decide_eq_true ⟨Y, hY, H.2.1, H.2.2.2.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.2.2.2.2, mm⟩, m'⟩, i, p, κ, a.1,
    by rw [e, word_form ok]; exact c κ ok⟩
theorem Inv.setBox (I : Inv P R ET C A W σ) {B : Box} (h : ∀ x ∈ B.v, x ∈ A.B.v ∨ (∃ y ∈ A.B.v, x = { y with an := x.an }) ∨
    ∀ w ∈ x.outs, w ∈ 0 :: σ.ans) (hs : ∀ x ∈ B.s, x ∈ A.B.s ∨ x.1 ∈ 0 :: σ.ans := by exact fun _ => .inl) :
    Inv P R ET C { A with B := B } W σ := by
  refine ⟨I.1, I.2, I.3, I.4, I.5, I.6, I.7, fun x m => ?_, I.9, fun x m => (hs x m).elim (I.x.sb x) .inr, I.x.en, I.x.pk, I.x.lnd⟩
  rcases h x m with m | ⟨y, m, e⟩ | g
  · exact I.box x m
  · exact (I.box y m).imp (fun ⟨r, a, j, b, c⟩ => ⟨r, a, j, b, e.trans (by rw [c]; rfl)⟩) fun g => by rw [e]; exact g
  · exact .inr g
theorem DetOf.heldT {D ans Q B} (X : Ctx P S rs ω Q D ans n (U := U)) (ch Y) : Det n (heldT P B ch Y)
    (decide (HeldProofs P (Hω ω) (· ∈ B.v) (· ∈ B.s) (anchor P (Hω ω) (ch.take Y.ℓ)) Y), Y.eff.tx (Hω ω)) :=
  (DetOf.shw (X.anchor _)).bind (Det.bind (m := shw (txT Y)) (DetOf.shw (X.pub (t := .tx) (by simp) (X.F.ws _))) (.pure rfl))
def locs (H : Hist G) (vs : List Frm) : List (Loc U) := vs.flatMap fun y => (H.pays.lookup y.u).toList.flatMap fun p =>
  ((List.range (Pay.n p)).flatMap fun q => [false, true].map fun b =>
    .pos (.ver ((H.pays.map (·.1)).idxOf y.u) p y q b)) ++ [.chg y.u y.f]
theorem lab_perm {s π} (h : ∀ u p, H.pays.lookup u = some p → (π.getD ((H.pays.map (·.1)).idxOf u) []).length = Pay.n p) :
    ((locs H vs).map (·.sym s π)).Perm (labels s H vs) := by
  simp only [locs, labels, List.map_flatMap, List.map_append]
  refine .flatMap_left _ fun y _ => .flatMap_left _ fun p m => .append_right _ ?_
  have := (perm_perm (π.getD ((H.pays.map (·.1)).idxOf y.u) [])).flatMap_right fun j =>
    [Sym.lab (lab ((p s).name y.u j) y.e 0), .lab (lab ((p s).name y.u j) y.e 1)]
  rwa [← map_getD (perm _), perm_len, h _ p (Option.mem_toList.1 m), List.flatMap_map] at this
theorem locs_ok (h : vs ⊆ H.forms) : ∀ l ∈ locs H vs, l.Ok H := by
  simp only [locs, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton, Option.mem_toList, List.mem_range]
  rintro _ ⟨y, m, p, a, ⟨q, lt, b, -, rfl⟩ | rfl⟩
  exacts [⟨h m, ⟨a, rfl⟩, lt⟩, trivial]
theorem locs_two {l l'} (m : l ∈ locs H vs) : Two l l' := by
  simp only [locs, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at m
  obtain ⟨_, -, _, -, ⟨_, -, _, -, rfl⟩ | rfl⟩ := m <;> trivial
theorem clear_iff {β} (j : J H β) (h : vs ⊆ H.forms) (h' : ∀ r ∈ A.ups, r.1 ∈ H.forms) (s) :
    Clear s H A vs zs ↔ Clear false H A vs zs := by
  cases s; rfl
  obtain ⟨τ, a⟩ := adm_ex j
  have f : Fits (H.sh.map (·.1)).sum H.sh (H.sh.map fun x => List.range x.1) :=
    ⟨by simp, List.forall_mem_map.2 fun x m => ⟨List.nodup_range, fun y l =>
      (List.mem_range.1 l).trans_le (List.le_sum_of_mem (List.mem_map_of_mem m))⟩⟩
  have len : ∀ {π}, Fits (H.sh.map (·.1)).sum H.sh π → ∀ u p, H.pays.lookup u = some p →
      (π.getD ((H.pays.map (·.1)).idxOf u) []).length = Pay.n p := fun f u p e => by
    obtain ⟨c, g, l⟩ := f.get (p := (H.pays.map (·.1)).idxOf u) (x := (Pay.n p, fun _ => 0))
      (by simp only [Hist.sh, List.getElem?_map, look_idx e]; rfl)
    simpa [List.getD, g] using l
  have p0 := fun vs => lab_perm (vs := vs) (s := false) (len f)
  have p1 := fun vs => lab_perm (vs := vs) (s := true) (len (f.act a.keeps).1)
  simp only [Clear, ← (p0 _).nodup_iff, ← (p1 _).nodup_iff, ← (p0 _).mem_iff, ← (p1 _).mem_iff, List.forall_mem_map]
  simp only [List.Nodup, List.pairwise_map]
  refine and_congr (List.Pairwise.iff_of_mem fun m m' => not_congr (Matched.sym a f (locs_ok h _ m) (locs_ok h _ m') (locs_two m)).symm)
    (forall₃_congr fun r m _ => forall₂_congr fun l ml => not_congr ?_)
  simp only [List.mem_map]
  exact exists_congr fun l' => and_congr_right fun m' =>
    (Matched.sym a f (locs_ok h _ m') (locs_ok (by simpa using h' r m) _ ml) (locs_two m')).symm
theorem shown_words {ys} (g : List.Forall₂ (Shown P H W) vs ys) :
    List.Forall₂ (fun l v => (l, v) ∈ W) (locs H vs) (words ys) := by
  induction g with
  | nil => exact .nil
  | cons a _ ih =>
    obtain ⟨i, p, ℓ, wd, ⟨a, rfl⟩, rfl, c, -⟩ := a
    refine List.rel_append ?_ ih
    simp only [a, Option.toList_some, List.flatMap_singleton, Form.shows, formOf, List.flatMap_map]
    refine List.rel_append ?_ (.cons (c .cms trivial) .nil)
    have := fun q m b => c (.tg q b) (List.mem_range.1 m)
    generalize List.range _ = l at this
    induction l with
    | nil => exact .nil
    | cons q l ih => exact .cons (this q (.head _) _) (.cons (this q (.head _) _) (ih fun q m => this q (.tail _ m)))
theorem f2_mem {α β} {R : α → β → Prop} {l l' y} (g : List.Forall₂ R l l') (m : y ∈ l') : ∃ x ∈ l, R x y := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨x, a, b⟩ := (f2_get g).2 m; exact ⟨x, List.mem_of_getElem? a, b⟩
theorem f2_nodup {α β γ} {R : α → β → Prop} {f : α → γ} {l l'} (g : List.Forall₂ R l l')
    (h : ∀ a b v, R a v → R b v → f a = f b) (d : (l.map f).Nodup) : l'.Nodup := by
  induction g with
  | nil => exact .nil
  | cons a g ih =>
    refine List.nodup_cons.2 ⟨fun m => ?_, ih (List.nodup_cons.1 d).2⟩
    obtain ⟨x, b, c⟩ := f2_mem g m
    exact (List.nodup_cons.1 d).1 (List.mem_map.2 ⟨x, b, h _ _ _ c a⟩)
theorem Inv.apart (hP : P.Ok) (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {ys}
    (g : List.Forall₂ (Shown P C.toHist W) vs ys) (c : Clear σ.s C.toHist A vs zs)
    (z : ∀ Z ∈ zs, N1 P Z ∧ ∃ an, (∀ j < Z.eff.c, Z.inst P an j ∈ A.B.v) ∧ sgn Z ∈ A.B.s)
    (op : ∀ i p u q a v c, (.rcm i p u q a v, c) ∈ W → u ∈ vs.map (·.u) →
      ∃ m ∉ words zs, (.pos (.opn i p u q false), m) ∈ W) : Apart ys zs := by
  have X := I.ctx F
  have pm := fun vs => lab_perm (vs := vs) (s := σ.s) (π := σ.π) (H := C.toHist) fun u p a => by
    obtain ⟨e, b⟩ := I.link.ex a
    obtain ⟨en, o⟩ := I.link.ent u p e a b
    rw [← perm_len, ← o, List.length_map, ord_len, en.len, ((k.pays u p a).2 _).1]
  have one : ∀ l l' v, (l, v) ∈ W → (l', v) ∈ W → l.sym σ.s σ.π = l'.sym σ.s σ.π := fun l l' v m m' => by
    obtain ⟨x, i, d⟩ := I.val _ m; obtain ⟨x', i', d'⟩ := I.val _ m'
    exact I.inj k F i i' (.inl (X.uniq d d'))
  refine ⟨f2_nodup (shown_words g) one ((pm _).nodup_iff.2 c.1), fun v m mz => ?_⟩
  obtain ⟨l, ml, w⟩ := f2_mem (shown_words g) m
  obtain ⟨x, i, d⟩ := I.val _ w
  by_cases o : Opened n (tt x)
  · obtain ⟨j, p, u, q, b, _, _, -, -, r, e, -⟩ := I.opened F i o
    obtain ⟨m', a, w'⟩ := op _ _ _ _ _ _ _ r (by
      simp only [locs, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at ml
      obtain ⟨y, m, p, -, ⟨q, -, b, -, rfl⟩ | rfl⟩ := ml
      swap; cases e
      have e := congrArg Prod.fst (Sym.lab.inj e)
      exact List.mem_map.2 ⟨y, m, (Thing.out.inj ((name_out.1 (congrArg Thing.isOut e)).symm.trans e)).1⟩)
    exact a (I.same F w w' e ▸ mz)
  · obtain ⟨Z, a, mz⟩ := List.mem_flatMap.1 mz
    obtain ⟨n1, an, b⟩ := z Z a
    obtain ⟨r, mr, ⟨h1, h2⟩, -⟩ := I.held hP k F a n1 b.1 b.2 mz (X.not_ans d o)
    obtain ⟨l', ml', w'⟩ := f2_mem (shown_words (.cons (k.ups r mr) .nil)) (y := v) (by simpa [words] using h2)
    exact c.2 r mr h1 _ ((pm _).subset (List.mem_map_of_mem ml')) ((pm _).subset (List.mem_map.2 ⟨l, ml, one _ _ _ w w'⟩))
theorem PubOk.form (k : PubOk P C A W) {r} (m : r ∈ A.ups) : r.1 ∈ C.forms :=
  let ⟨_, p, _, _, a, _, c⟩ := k.ups r m; (k.ok _ (c.1 (.tg 0 false) (k.pays _ p a.1).1.1)).1
def Cms (W : List (Loc U × Nat)) (u : Nat) (ms : List Nat) : Prop :=
  ∀ i p q a v c, (.rcm i p u q a v, c) ∈ W → ∃ m ∈ ms, (.pos (.opn i p u q false), m) ∈ W
theorem sim_cms (k : PubOk P C A W) {i p u} {K : Bool → Hon U → List Nat → Play Tag}
    (a : C.toHist.At i u p) (ih : ∀ b W', Ext W W' → Cms W' u b → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J')) :
    SimAt N ω P S rs C (fun s h => cmsT P s (t s) ET C.toHist h u (K s h)) (InvJ P S R rs C A W J') := by
  have len := fun d => ((k.pays _ p a.1).2 d).1
  unfold cmsT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p u h.plans)
    (fun σ i => i.1.link.of a.1) ?_)
  refine Sim.obs (fun s π => (List.range p.n).filterMap fun q => ((p s).opn (slotAt π i q)).map (q, ·))
    (fun τ b π f => List.filterMap_congr fun q m => by rw [b.opn f a (List.mem_range.1 m)]) fun ol => ?_
  refine Sim.assume (c := (∀ o ∈ ol, o.1 < p.n) ∧ ∀ q b v c, (.rcm i p u q b v, c) ∈ W → ∃ o, (q, o) ∈ ol)
    (fun σ n g _ => ⟨fun o m => ?_, fun q b v c m => ?_⟩) fun ⟨lt, all⟩ => ?_
  · simp only [← g.2, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨q, b, _, -, rfl⟩ := m; exact b
  · obtain ⟨x, e, -⟩ := g.1.1.val _ m
    simp only [Loc.sym, Pos.label] at e
    cases ho : (p σ.s).opn (slotAt σ.π i q) <;> rw [ho] at e; cases e
    exact ⟨_, g.2 ▸ List.mem_filterMap.2 ⟨q, List.mem_range.2 (k.ok _ m).2, by rw [ho]; rfl⟩⟩
  refine Sim.mono (showAll (J := fun s π h => J' s π h ∧ ∀ o ∈ ol, (p s).opn (slotAt π i o.1) = some o.2) (R := R)
    (l := fun o : Nat × Nat × Nat => .pos (.opn i p u o.1 false)) ol k
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (l.opn a (l.of a.1) (len s ▸ lt o m) (j.2 o m)).1 _⟩)
    fun v1 W1 e1 s1 z1 k1 => (ih v1 W1 ⟨s1.1, fun _ _ _ _ _ _ _ m => (s1.2 _ m).resolve_right nofun⟩
      (fun i' p' q b v c m => ?_) k1).weak fun σ n i _ => ⟨i.1, i.2.1⟩)
    fun σ n ⟨⟨I, j⟩, e⟩ F => ⟨⟨I, j, fun o m => ?_⟩, fun b u' g => ?_⟩
  · have a' := (k1.ok _ m).1
    cases a.1.symm.trans a'.1; cases a.2.trans a'.2.symm
    obtain ⟨o, g⟩ := all _ _ _ _ ((s1.2 _ m).resolve_right nofun)
    obtain ⟨v, g⟩ := zip_ex e1 g
    exact ⟨v, (List.of_mem_zip g).2, z1 _ g⟩
  · simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨q, -, _, b, rfl⟩ := m; exact b
  · have : opens ET (p σ.s) (planOf p u σ.h.plans) = ol := by
      rw [← e, opens, len]
      exact List.filterMap_congr fun q m => by
        rw [(I.link.place a (I.link.of a.1) (len _ ▸ List.mem_range.1 m)).1]
    simp only [this]
    exact g
theorem sim_eff (k : PubOk P C A W) {p y} {K : Bool → Hon U → Form × Nat → Play Tag} (a : C.pays.lookup y.u = some p)
    (ih : ∀ b W', True → True → PubOk P C A W' → SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J')) :
    SimAt N ω P S rs C (fun s h => effT P s (t s) ET C.toHist h y (K s h)) (InvJ P S R rs C A W J') := by
  unfold effT
  exact SimOf.got (a := fun _ _ => p) (fun _ _ => a) (SimOf.got (a := fun _ h => planOf p y.u h.plans)
    (fun σ i => i.1.link.of a) (Sim.bind (showAll (l := .A y.u) _ k (fun j _ => ⟨trivial, trivial, fun s π h l _ => .A (l.of a)⟩)
      fun vs _ _ _ _ k0 => Sim.bind <| sim_cells k0 ⟨a, rfl⟩ fun cs W1 _ _ k1 => Sim.detB (fun σ n i F => DetOf.shw ((i.1.ctx F).pub (t := .tx) (by simp) ((i.1.ctx F).F.ws _)))
        (ih _ W1 trivial trivial k1))))
end PrivacyGame.Recursive
