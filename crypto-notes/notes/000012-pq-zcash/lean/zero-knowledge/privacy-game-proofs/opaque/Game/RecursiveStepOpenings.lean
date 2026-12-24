import Game.RecursiveInvariantUse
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
theorem sim_show (k : PubOk P C A W) {i p y ℓ} {K : Bool → Hon U → Form × Box → Play Tag} (a : C.toHist.At i y.u p)
    (hy : y ∈ C.forms) (w2 : ∀ d, 0 ≤ (p d).rest (C.K d) y.f)
    (ih : ∀ b W', Ext W W' → (Shown P C.toHist W' y b.1 ∧ ∃ an tx, b.2 = boxOf P b.1 an tx) → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J)) :
    SimAt N ω P S rs C (fun s h => showT P (t s) ET C.toHist C.L h ℓ y (K s h)) (InvJ P S R rs C A W J) := by
  unfold showT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p y.u h.plans)
    (fun σ i => i.1.link.of a.1) (Sim.bind ?_))
  refine showAll (l := loc i p y) _ k (fun κ m => ⟨?_, by cases κ <;> trivial, fun s π h l _ =>
    l.rid a (l.of a.1) (w2 s) (((k.pays _ p a.1).2 s).1 ▸ mem_keys.1 m)⟩) fun vs W1 e1 s1 z1 k1 => ?_
  · cases κ <;> first | trivial | exact ⟨hy, a, mem_keys.1 m⟩
  exact Sim.detB (fun σ n i F => DetOf.shw ((i.1.ctx F).anchor _)) (Sim.detB (fun σ n i F =>
    DetOf.shw ((i.1.ctx F).pub (t := .tx) (by simp) ((i.1.ctx F).F.ws _))) (ih _ W1
      ⟨s1.1, fun _ _ _ _ _ _ _ m => (s1.2 _ m).resolve_right fun ⟨κ, e⟩ => by cases κ <;> cases e⟩
      ⟨⟨i, p, ℓ, _, a, rfl, fun κ o => z1 _ (zip_look e1 (mem_keys.2 o))⟩, _, _, rfl⟩ k1))
theorem zip_ex {α β} {l : List α} {vs : List β} {a} (e : vs.length = l.length) (m : a ∈ l) : ∃ v, (a, v) ∈ l.zip vs := by
  obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.1 m
  exact ⟨vs[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩
theorem sim_open (k : PubOk P C A W) {i p u} {K : Bool → Hon U → List (Nat × (Nat × Nat) × Note Nat) → Play Tag}
    (a : C.toHist.At i u p) (ih : ∀ b W', W ⊆ W' → True → PubOk P C A W' →
      SimAt N ω P S rs C (fun s h => K s h b) (InvJ P S R rs C A W' J)) :
    SimAt N ω P S rs C (fun s h => openT P s (t s) ET C.toHist h u (K s h)) (InvJ P S R rs C A W J) := by
  have len := fun d => ((k.pays _ p a.1).2 d).1
  unfold openT
  refine SimOf.got (a := fun _ _ => p) (fun _ _ => a.1) (SimOf.got (a := fun _ h => planOf p u h.plans)
    (fun σ i => i.1.link.of a.1) ?_)
  refine Sim.obs (fun s π => (List.range p.n).filterMap fun q => ((p s).opn (slotAt π i q)).map (q, ·))
    (fun τ b π f => List.filterMap_congr fun q m => by rw [b.opn f a (List.mem_range.1 m)]) fun ol => ?_
  refine Sim.assume (c := ∀ o ∈ ol, o.1 < p.n) (fun σ n i _ o m => ?_) fun lt => ?_
  · simp only [← i.2, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨q, b, _, -, rfl⟩ := m; exact b
  let J' := fun s π h => J s π h ∧ ∀ o ∈ ol, (p s).opn (slotAt π i o.1) = some o.2
  have op := fun o m s π h (l : Link P R ET C.pays s h (C.K s) C.t π) (j : J' s π h) =>
    l.opn a (l.of a.1) (len s ▸ lt o m) (j.2 o m)
  refine Sim.mono (showAll (J := J') (R := R) (l := fun o : Nat × Nat × Nat => .pos (.opn i p u o.1 false)) ol k
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 _⟩) fun v1 W1 e1 s1 z1 k1 =>
    showAll (l := fun o : Nat × Nat × Nat => .pos (.opn i p u o.1 true)) ol k1
    (fun o m => ⟨⟨a, lt o m⟩, trivial, fun s π h l j => (op o m s π h l j).1 _⟩) fun v2 W2 e2 s2 z2 k2 =>
    showAll (l := fun o : Nat × Nat × Nat => .rcm i p u o.1 o.2.1 o.2.2)
      (K := fun s h rc => K s h ((ol.zip (v2.zip rc)).map fun o => (u, o.1.2, ⟨o.1.2.1, o.1.2.2, o.2.1, o.2.2⟩))) ol k2
    (fun o m => ⟨⟨a, lt o m⟩, fun b => ?_, fun s π h l j => (op o m s π h l j).2⟩) fun rc W3 _ s3 _ k3 =>
      (ih _ W3 (fun _ m => s3.1 (s2.1 (s1.1 m))) trivial k3).weak fun σ n i _ => ⟨i.1, i.2.1⟩)
    fun σ n ⟨⟨I, j⟩, e⟩ F => ⟨⟨I, j, fun o m => ?_⟩, fun b u' g => ?_⟩
  · cases b
    exacts [(zip_ex e1 m).imp fun _ g => s2.1 (z1 _ g), (zip_ex e2 m).imp fun _ g => z2 _ g]
  · simp only [← e, List.mem_filterMap, Option.map_eq_some_iff] at m
    obtain ⟨q, -, _, b, rfl⟩ := m; exact b
  · have : opens ET (p σ.s) (planOf p u σ.h.plans) = ol := by
      rw [← e, opens, len]
      exact List.filterMap_congr fun q m => by
        rw [(I.link.place a (I.link.of a.1) (len _ ▸ List.mem_range.1 m)).1]
    simp only [this]
    exact g
end PrivacyGame.Recursive
