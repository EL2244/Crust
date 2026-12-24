import InBand.RecursiveInvariantUse
/-! The tests pass off Bad; showing a form and the openings -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U N : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {rs : List Nat} {ω : K Tag Nat → Nat} {n : T → T}
  {C : Pub (sig U)} {A : Aux} {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)}
local notation "G" => sig U
local notation "ET" => envT S rs
local notation "tt" => tm P (envT S rs)
variable {t : Bool → Bool}
theorem Inv.onchain (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {x v} (w : x.Wf σ.h.Has)
    (o : ¬ Opened n (tt x)) (e : n (tt x) = .w v) (m : v = 0 ∨ ∃ Y ∈ C.L.flatten, v ∈ Y.shows ++ [Y.cms]) :
    ∃ i p y κ z, y.u ∈ C.landed ∧ (loc i p y κ, v) ∈ W ∧ Int C.pays σ.s σ.h ((loc i p y κ).sym σ.s σ.π) z ∧ Eqv n x z := by
  have X := I.ctx F
  obtain ⟨z, d, q⟩ := X.entry w o e
  have na := X.not_ans d fun c => o ((X.of_eqv q).symm'.opened c)
  obtain ⟨Y, a, b⟩ := m.resolve_left fun c => na (c ▸ .head _)
  obtain ⟨j, p, y, κ, l, m⟩ := (I.chain Y a v b).resolve_left na
  obtain ⟨z', i, d'⟩ := I.val _ m
  exact ⟨j, p, y, κ, z, l, m, X.uniq d' d ▸ i, q⟩
theorem Int.nf_inv {ps s} {h : Hon U} {a z} (i : Int ps s h a z) (g : z.tag = .nf) :
    ∃ x y f, a = .lab (x, f) ∧ h.key x = some y ∧ z = y.nf f := by
  cases i <;> try cases g
  exact ⟨_, _, _, rfl, ‹_›, rfl⟩
theorem Inv.unspent (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {x} (m : x ∈ σ.h.notes)
    (u : ∀ u ∈ C.landed, ∀ p, C.pays.lookup u = some p → x.1 ∉ (p σ.s).ins) : Det n (unspentT P ET (fullChain P C.L) x.2) true := by
  have X := I.ctx F
  refine (Det.each _ _ fun _ _ => .memW X _ _).bind (.pure ?_)
  simp only [Bool.not_eq_true', List.any_eq_false, List.forall_mem_map, id, decide_eq_true_eq, fullChain_flat]
  intro f _ c
  obtain ⟨v, a, e⟩ := List.mem_map.1 c
  obtain ⟨j, p, y, κ, z, l, w, i, q⟩ := I.onchain F (x := x.2.nf f) trivial (X.closed Tag.noConfusion) e.symm (by
    simp only [List.mem_cons, List.mem_flatMap] at a
    exact a.imp_right fun ⟨Y, a, b⟩ => ⟨Y, a, List.mem_append_left _ b⟩)
  obtain ⟨x', y', f', g, ky, rfl⟩ := i.nf_inv q.tag.symm
  obtain ⟨q1, q2, q3, q4, -⟩ := eqv_nf q
  cases κ <;> simp only [loc, Loc.sym, reduceCtorEq, Pos.label, lab, Sym.lab.injEq, Prod.mk.injEq] at g
  obtain ⟨rfl, -⟩ := g
  unfold Side.name at ky; split at ky
  swap; cases ky
  refine u _ l p (k.ok _ w).2.1.1 ?_
  rw [I.key_inj k F m (look_mem ky) q1 q2 q3 q4]
  exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? ‹_›, rfl⟩
theorem DetOf.needAll {α} {f : α → M Bool} {l b} (h : ∀ a ∈ l, Det n (f a) true) : Det n (needAll b f l) () :=
  (Det.each (fun _ => true) l h).bind (by
    simp only [need, List.all_map, Function.comp_def, id, List.all_eq_true, implies_true, if_true]; exact .pure rfl)
theorem Inv.enter (k : PubOk P C A W) {new h b} (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n)
    (e : σ.h = { h with notes := h.notes ++ new }) (u : ∀ x ∈ new, ∀ u p, C.pays.lookup u = some p → x.1 ∉ (p σ.s).ins) :
    Det n (enter P b ET (fullChain P C.L) h new) σ.h := by
  have m : ∀ x ∈ new, x ∈ σ.h.notes := fun x a => e ▸ List.mem_append_right _ a
  refine (DetOf.needAll fun x a => I.unspent k F (m x a) fun _ _ p c => u x a _ p c).bind ?_
  refine Det.bind (DetOf.needAll fun x a => ?_) (.pure e.symm)
  refine (Det.eqT _ _).bind ((Det.eqT _ _).bind (.pure ?_))
  have a := List.mem_product.1 (show (x.1, x.2) ∈ _ from a)
  have := I.key_inj k F (m _ a.1) (y' := x.2) (e ▸ a.2)
  simp; tauto
theorem Inv.free (I : Inv P R ET C A W σ) (k : PubOk P C A W) (F : σ.Fix ω tt n) {p e b} (en : Ent σ.h (C.K σ.s) p e)
    (w1 : ∀ x ∈ p.ins, x ∉ (C.K σ.s).spent) : Det n (freeT P b ET C.L e) () := DetOf.needAll fun x m => by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨z, b, c⟩ := (f2_get en.ins).2 m
  have := I.unspent k F (look_mem c) fun u l p' d g => by
    obtain ⟨_, e, f⟩ := k.spent u l; cases d.symm.trans e
    exact w1 z (List.mem_of_getElem? b) (f _ g)
  exact this
theorem Inv.apartT (I : Inv P R ET C A W σ) (F : σ.Fix ω tt n) {en l b} (e : ∀ z ∈ en, z.c ∈ σ.ans) : Det n (apartT (U := U) P b ET en l) () := by
  have X := I.ctx F
  unfold Recursive.apartT
  refine Det.bind (DetOf.needAll fun x _ => ?_) (DetOf.needAll fun x _ => ?_)
  · refine (Det.eqT _ _).bind (.pure ?_)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    refine or_iff_not_imp_right.2 fun g => ?_
    have := seed_inj (Id.r.inj ((X.eqv0 (x := .r _) (y := .r _) trivial trivial Tag.noConfusion Tag.noConfusion
      (not_not.1 g)).eq (.inl Tag.noConfusion)))
    exact Prod.ext this.2.1 this.2.2
  · refine (Det.memW X _ _).bind (.pure ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_map]
    rintro ⟨v, m, g⟩
    obtain ⟨z, d, q⟩ := X.entry (x := .r _) trivial (X.closed Tag.noConfusion) g.symm
    cases q.eq (.inl Tag.noConfusion)
    exact X.not_ans d (X.closed Tag.noConfusion) (List.cons_subset_cons 0 (List.forall_mem_map.2 e) m)
theorem SimOf.got {α β} {sh 𝓑 I} {x : Bool → Hon U → Option α} {a : Bool → Hon U → α} {f : Bool → Hon U → α → M β}
    {k : Bool → Hon U → β → Play Tag}
    (g : ∀ σ, I σ → x σ.s σ.h = some (a σ.s σ.h)) (h : Sim N ω tt sh 𝓑 (fun s h => f s h (a s h) (k s h)) I) :
    Sim (ι := Id U) N ω tt sh 𝓑 (fun s h => (Recursive.got (t s) (x s h) >>= f s h) (k s h)) I :=
  h.mono fun σ _ i _ => ⟨i, fun _ _ c => by rw [g σ i]; exact c⟩
def planOf (p : Pay G) (u : Nat) (l : List (Nat × Entry U T)) : Entry U T :=
  (l.lookup u).getD ⟨(p false).w, ⟨[], [], .w 0, 0, 0, 0, 0, [], 0, []⟩, .w 0, fun _ => 0⟩
theorem Link.of {E ps s} {h : Hon U} {K t π u p} (l : Link P R E ps s h K t π) (a : ps.lookup u = some p) :
    h.plans.lookup u = some (planOf p u h.plans) := by obtain ⟨e, g⟩ := l.ex a; simp [planOf, g]
variable {J : Bool → List (List Nat) → Hon U → Prop}
theorem sim_cells (k : PubOk P C A W) {i p u} {K : Bool → Hon U → List Nat → Play Tag} (a : C.toHist.At i u p)
    (ih : ∀ vs W', Ext W W' → Cells W' i p u vs → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h vs) (InvJ P S R rs C A W' J)) :
    SimAt N ω P S rs C (fun s h => cellsT P s ET u p (planOf p u h.plans) (K s h)) (InvJ P S R rs C A W J) :=
  showAll (l := .cell i p u) _ k (fun j m => ⟨⟨a, List.mem_range.1 m⟩, trivial, fun s π h l _ => by
    rw [(l.ent _ _ _ a.1 (l.of a.1)).2, ← a.2]; exact .nm⟩) fun vs W1 e s z k1 => ih vs W1
    ⟨s.1, fun _ _ _ _ _ _ _ m => (s.2 _ m).resolve_right nofun⟩ (List.forall₂_iff_zip.2 ⟨e.symm, fun m => z _ m⟩) k1
theorem sim_show (k : PubOk P C A W) {i p y ℓ} {K : Bool → Hon U → Form × Box → Play Tag} (a : C.toHist.At i y.u p)
    (hy : y ∈ C.forms) (w2 : ∀ d, 0 ≤ (p d).rest (C.K d) y.f)
    (ih : ∀ b W', Ext W W' → (Shown P C.toHist W' y b.1 ∧ ∃ an tx, b.2 = boxOf P b.1 an tx) → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J)) :
    SimAt N ω P S rs C (fun s h => showT P s (t s) ET C.toHist C.L h ℓ y (K s h)) (InvJ P S R rs C A W J) := by
  unfold showT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p y.u h.plans)
    (fun σ i => i.1.link.of a.1) (Sim.bind ?_))
  refine showAll (l := loc i p y) _ k (fun κ m => ⟨?_, by cases κ <;> trivial, fun s π h l _ =>
    l.rid a (l.of a.1) (w2 s) (((k.pays _ p a.1).2 s).1 ▸ mem_keys.1 m)⟩) fun vs W1 e1 s1 z1 k1 => ?_
  · cases κ <;> first | trivial | exact ⟨hy, a, mem_keys.1 m⟩
  refine Sim.bind (sim_cells k1 a fun cs W2 s2 z2 k2 => ?_)
  exact Sim.detB (fun σ n i F => DetOf.shw ((i.1.ctx F).anchor _)) (Sim.detB (fun σ n i F =>
    DetOf.shw ((i.1.ctx F).pub (t := .tx) (by simp) ((i.1.ctx F).F.ws _))) (ih _ W2 (Ext.trans' _ _ _
      ⟨s1.1, fun _ _ _ _ _ _ _ m => (s1.2 _ m).resolve_right fun ⟨κ, e⟩ => by cases κ <;> cases e⟩ s2)
      ⟨⟨i, p, (ℓ, cs), _, a, rfl, fun κ o => s2.1 (z1 _ (zip_look e1 (mem_keys.2 o))), z2⟩, _, _, rfl⟩ k2))
theorem zip_ex {α β} {l : List α} {vs : List β} {a} (e : vs.length = l.length) (m : a ∈ l) : ∃ v, (a, v) ∈ l.zip vs := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 m
  exact ⟨vs[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩
def mo (p : Pay G) : Nat := ((List.range p.n).filter (full (p false))).length
theorem Inv.mo (I : Inv P R ET C A W σ) (k : PubOk P C A W) {i u p} (a : C.toHist.At i u p) :
    (σ.π.getD i []).length = p.n ∧ ((perm (σ.π.getD i [])).filter (full (p σ.s))).length = mo p := by
  obtain ⟨en, o⟩ := I.link.ent u p _ a.1 (I.link.of a.1)
  have l : (σ.π.getD i []).length = p.n := by rw [a.2, ← perm_len, ← o, List.length_map, ord_len, en.len, ((k.pays u p a.1).2 _).1]
  refine ⟨l, ((perm_perm _).filter _).length_eq.trans ?_⟩
  rw [l]; cases σ.s; rfl
  obtain ⟨_, β, j, -⟩ := k.adm
  rw [← ((k.pays u p a.1).2 true).1, ← ((j.1 _ (look_mem a.1)).filter _).length_eq, List.filter_map, List.length_map]
  exact congrArg _ (List.filter_congr fun q m => by
    simp only [Function.comp, full, (j.2.1 _ (look_mem a.1) q (List.mem_range.1 m)).1])
/-- the cells drawn first are those of the openings b -/
def Opd (H : Hist G) (W : List (Loc U × Nat)) (u : Nat) (b : List (Nat × (Nat × Nat) × Opn)) : Prop := ∀ i p, H.At i u p →
  ∀ j < mo p, j < (p false).memo.length → ∃ o ∈ b, pkOf o.2.1.1 ≠ 0 ∧ o.2.2.1.isSome ∧ (.cell i p u j, o.2.2.2) ∈ W
theorem sim_open (k : PubOk P C A W) {i p u} {K : Bool → Hon U → List (Nat × (Nat × Nat) × Opn) → Play Tag}
    (a : C.toHist.At i u p) (ih : ∀ b W', W ⊆ W' → Opd C.toHist W' u b → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J)) :
    SimAt N ω P S rs C (fun s h => openT P s (t s) ET C.toHist h u (K s h)) (InvJ P S R rs C A W J) := by
  have len := fun d => ((k.pays _ p a.1).2 d).1
  unfold openT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p u h.plans)
    (fun σ i => i.1.link.of a.1) ?_)
  refine Sim.obs (fun s π => (List.range p.n).filterMap fun q => ((p s).opn (slotAt π i q)).map (q, ·))
    (fun τ b π f => List.filterMap_congr fun q m => by rw [b.opn f a (List.mem_range.1 m)]) fun ol => ?_
  refine Sim.obs (fun s π => (List.range p.n).map fun q => if ((p s).opn (slotAt π i q)).isSome then (p s).txt (slotAt π i q) else 0)
    (fun τ b π f => List.map_congr_left fun q m => by
      rw [← b.opn f a (List.mem_range.1 m)]; exact ite_congr rfl (b.txt f a (List.mem_range.1 m)) fun _ => rfl) fun tl => ?_
  refine Sim.assume (c := (∀ o ∈ ol, o.1 < p.n) ∧ ol.Nodup ∧ (ol.filter (pkOf ·.2.1 ≠ 0)).length = mo p)
    (fun σ n ⟨g, _⟩ _ => ⟨fun o m => ?_, g.2 ▸ List.nodup_range.filterMap fun q q' o m m' => ?_, ?_⟩) fun ⟨lt, nd, cn⟩ => ?_
  · simp only [← g.2, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨q, b, _, -, rfl⟩ := m; exact b
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 m'
    exact (Prod.mk.inj e).1.symm
  · obtain ⟨l, e⟩ := g.1.1.mo k a
    rw [← g.2, ← e, ← map_getD (perm _), perm_len, l, List.filter_map, List.length_map, ← List.countP_eq_length_filter,
      ← List.countP_eq_length_filter, List.countP_filterMap]
    exact List.countP_congr fun q _ => by
      simp only [Function.comp, full, slotAt]; cases (p σ.s).opn _ <;> simp
  let J' := fun s π h => J s π h ∧ ∀ o ∈ ol, (p s).opn (slotAt π i o.1) = some o.2
  have op := fun o m s π h (l : Link P R ET C.pays s h (C.K s) C.t π) (j : J' s π h) =>
    l.opn a (l.of a.1) (len s ▸ lt o m) (j.2 o m)
  refine Sim.mono (showAll (J := J') (R := R) (l := fun o : Nat × Nat × Nat => .pos (.opn i p u o.1 false)) ol k
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 _⟩) fun v1 W1 e1 s1 z1 k1 =>
    showAll (l := fun o : Nat × Nat × Nat => .pos (.opn i p u o.1 true)) ol k1
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 _⟩) fun v2 W2 e2 s2 z2 k2 =>
    showAll (l := fun o : Nat × Nat × Nat => .rcm i p u o.1 o.2.1 o.2.2)
      (K := fun s h rc => cellsT P s ET u p (planOf p u h.plans) fun cs => K s h ((ol.zip (v2.zip rc)).map fun o =>
        (u, o.1.2, some (⟨pkOf o.1.2.1, o.1.2.2, o.2.1, o.2.2⟩, if pkOf o.1.2.1 = 0 then 0 else tl.getD o.1.1 0),
          if pkOf o.1.2.1 = 0 then 0 else cs.getD ((ol.filter (pkOf ·.2.1 ≠ 0)).idxOf o.1) 0))) ol k2
    (fun o m => ⟨⟨a, lt o m⟩, fun b => ?_, fun s π h l j => (op o m s π h l j).2⟩) fun rc W3 e3 s3 _ k3 =>
      sim_cells k3 a fun cs W4 s4 z4 k4 => (ih _ W4 (fun _ m => s4.1 (s3.1 (s2.1 (s1.1 m)))) (fun i' p' a' j l l' => ?_) k4).weak
        fun σ n i _ => ⟨i.1, i.2.1⟩)
    fun σ n ⟨⟨⟨I, j⟩, e⟩, e'⟩ F => ⟨⟨I, j, fun o m => ?_⟩, fun b u' g => ?_⟩
  · cases b
    exacts [(zip_ex e1 m).imp fun _ g => s2.1 (z1 _ g), (zip_ex e2 m).imp fun _ g => z2 _ g]
  · cases a.1.symm.trans a'.1; cases a.2.trans a'.2.symm
    have m := List.mem_filter.1 (List.getElem_mem (cn ▸ l : j < _))
    obtain ⟨v, g⟩ := zip_ex (vs := v2.zip rc) (by simp [e2, e3]) m.1
    obtain ⟨c, g1, g2⟩ := (f2_get z4).1 (List.getElem?_range l')
    exact ⟨_, List.mem_map_of_mem g, of_decide_eq_true m.2, rfl, by
      simp only [if_neg (of_decide_eq_true m.2), (nd.filter _).idxOf_getElem, List.getD, g1]; exact g2⟩
  · simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨q, -, _, b, rfl⟩ := m; exact b
  · have : opens ET (p σ.s) (planOf p u σ.h.plans) = ol := by
      rw [← e, opens, len]
      exact List.filterMap_congr fun q m => by
        rw [(I.link.place a (I.link.of a.1) (len _ ▸ List.mem_range.1 m)).1]
    have tx : ∀ o ∈ ol, (p σ.s).txt ((sl (p σ.s)).getD (actAt ET (planOf p u σ.h.plans) o.1) 0) = tl.getD o.1 0 := fun o m => by
      have l := lt o m
      simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
      obtain ⟨q, -, _, b, rfl⟩ := m
      rw [← (I.link.place a (I.link.of a.1) (len _ ▸ l)).1, ← e']; simp [List.getD, show q < p.n from l, b]
    simp only [this, fun (l : List (Nat × Nat)) (cs : List Nat) => List.map_congr_left (l := ol.zip l) fun o m => congrArg
      (fun x => ((u, o.1.2, some (⟨pkOf o.1.2.1, o.1.2.2, o.2.1, o.2.2⟩, if pkOf o.1.2.1 = 0 then 0 else x), if pkOf o.1.2.1 = 0 then 0
        else cs.getD ((ol.filter (pkOf ·.2.1 ≠ 0)).idxOf o.1) 0) : Nat × (Nat × Nat) × Opn)) (tx o.1 (List.of_mem_zip m).1)]
    exact g
end PrivacyGame.Recursive
