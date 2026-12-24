import InBandCounted.PlayCosts
/-! # The logged design in the counted game: Q and Z from the size of A -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Par} {s t : Bool} {E w ε n x Pm Z : Nat} {D D' : List T} {e : Pl U} {h : Hon U} {C : Pub (sig U)} {a : Aux}
  {q : Query (sig U)} {ad ad' : Fin U → Nat} {L : Led} {pt : List (Nat × Option (List Nat))}
local notation "G" => sig U
local notation "TW" => Tw Pm Z
local notation "ID" => PrivacyGame.In
def SO (P : Par) (w : Nat) (p : Side G) : Prop := sizeOf P p ≤ w ∧ p.slots.length ≤ w
def Wi (P : Par) (w : Nat) : Ins G → Prop | .pay _ p .. => SO P w p | _ => True
def wds (b : List Bun) : List Nat := b.flatMap fun Y => Y.chg :: Y.cms ++ Y.nfs.flatten
/-- size N, slots, members of a Build and words of a place at most w; words of a block at most w² -/
def Wq (P : Par) (w : Nat) : Query G → Prop
  | .seen i _ => ∀ d, Wi P w (i d) | .unseen _ i => Wi P w i | .build _ x _ => (x false).length ≤ w
  | .block b => (wds b).length ≤ w * w | .give _ x => x.id.length ≤ w | _ => True
def Wc (w : Nat) : Own → Prop | .ask c => c.2.length ≤ w | .free _ _ D => D.length ≤ w ∧ ∀ c ∈ D, c.2.length ≤ w | _ => True
macro "hsz" : tactic => `(tactic| (simp [tm, coin, pk, nk, ek, sel, Pl.ent, Tm.parts, Tm.partss, NatCast.natCast, Nat.cast] <;> omega))
def EI (w ε : Nat) (D : List T) (e : Pl U) : Prop := e.e.N ≤ w ∧ (∀ y ∈ e.e.ins, ID D y.c ∧ ∀ f < ε, ID D (tm (.nf e.a y f))) ∧
  ∀ o ∈ e.e.outs, o.pk.parts.length ≤ 14 ∧ o.ek.parts.length ≤ 5
def pre (w ε : Nat) (e : Pl U) : List (Id U) := rid e 0 0 .chg :: .pt e.t 0 [] :: (List.range (w + 1)).flatMap fun k =>
  rid e 0 0 (.B k) :: rid e 0 0 (.out k) :: rid e 0 0 (.pt k) :: rid e 0 0 (.rk k) :: (List.range ε).map (.dm e.t k)
def PI (w ε : Nat) (D : List T) (e : Pl U) : Prop := EI w ε D e ∧ e.e.co.length ≤ w ∧ ∀ y ∈ pre w ε e, ID D (tm y)
abbrev NI (D : List T) (y : Hd × NT U) : Prop := ID D y.2.x.c ∧ ID D y.2.x.rcm ∧ ID D y.2.N.pk
structure HD (w ε : Nat) (D : List T) (ad : Fin U → Nat) (L : Led) (h : Hon U) (pt : List (Nat × Option (List Nat))) : Prop where
  a : ∀ y ∈ h.pend, EI w ε D y.2
  b : ∀ y ∈ h.plans, PI w ε D y.2
  x : ∀ y ∈ h.notes, NI D y
  k : ∀ v, ∀ k ≤ ad v, ID D (tm (.pk v k)) ∧ ∀ i < 8, ID D (tm (.ek v i))
  c : ∀ v ∈ wds L.flatten, ID D (.w v)
  p : ∀ v ∈ (pt.filter (·.2.isSome)).map (·.1), ID D (.w v)
theorem EI.mono (o : EI w ε D e) (g : D ⊆ D') : EI w ε D' e :=
  ⟨o.1, fun y m => ⟨(o.2.1 y m).1.mono g, fun f l => ((o.2.1 y m).2 f l).mono g⟩, o.2.2⟩
theorem HD.mono (o : HD w ε D ad L h pt) (g : D ⊆ D') (l : ∀ v, ad' v ≤ ad v := by exact fun _ => le_rfl) : HD w ε D' ad' L h pt :=
  ⟨fun y m => (o.a y m).mono g, fun y m => ⟨(o.b y m).1.mono g, (o.b y m).2.1, fun z c => ((o.b y m).2.2 z c).mono g⟩,
    fun y m => ⟨(o.x y m).1.mono g, (o.x y m).2.1.mono g, (o.x y m).2.2.mono g⟩,
    fun v k c => (o.k v k (c.trans (l v))).imp (·.mono g) fun e i l => (e i l).mono g, fun v m => (o.c v m).mono g, fun v m => (o.p v m).mono g⟩
def cplan (w ε : Nat) := (w + 1) * 34 + (28 + (w + 1) * (53 + ε * 6))
theorem EI.pre (o : EI w ε D e) : Rq D ((pre w ε e).map tm) (cplan w ε) := by
  have i : ∀ k, Rq D [((e.ent.inAt k).map (·.c)).getD (.w 0)] 1 := fun k => by
    cases g : e.ent.inAt k; exacts [.w, (o.2.1 _ (List.mem_of_getElem? g)).1.rq.le (by omega)]
  have sz : ∀ k, (e.e.outAt k).pk.parts.length ≤ 14 ∧ (e.e.outAt k).ek.parts.length ≤ 5 := fun k => by
    unfold Ent.outAt; cases g : e.e.outs[(perm e.e.co).getD k 0]?; exacts [by hsz, o.2.2 _ (List.mem_of_getElem? g)]
  refine .next (a := (List.range (w + 1)).map (e.ent.B .h)) (.map _ (by simp) fun g _ => ((Rq.sz (c := 4) _ (by hsz)).cons
    ((Rq.sz (c := 3) _ (by hsz)).cons ((Rq.sz (c := 19) _ (by hsz)).cons (Rq.w.cons (Rq.w.cons (Rq.w.cons (Rq.w.cons (Rq.w.cons
    ((i _).cons (i _)))))))))).h) fun D1 _ b => ?_
  have ψ : ∀ k, Rq D1 [e.ent.ψ .h k] 2 := fun k => (Rq.w.cons (.of fun y m => b y
    (List.map_subset _ (List.range_subset.2 (show (e.e.N + 1) / 2 ≤ _ by have := o.1; omega)) m))).h
  simp only [Logged.pre, List.map_cons, List.map_flatMap]
  exact (((Rq.sz (c := 19) _ (by hsz)).cons ((ψ 0).cons .w)).h.cons ((Rq.sz (c := 5) _ (by hsz)).cons
    (Rq.flat (n := w + 1) (c := 53 + ε * 6) _ (by simp) fun k m => ((b _ (List.mem_map_of_mem m)).rq.cons
    (((Rq.sz (c := 19) _ (by have := sz k; hsz)).cons ((ψ _).cons .w)).h.cons ((Rq.sz (c := 26) _ (by have := sz k; unfold rid; hsz)).cons
    ((Rq.sz (c := 4) _ (by unfold rid; hsz)).cons (Rq.map (n := ε) (c := 6) _ (by simp) (List.forall_mem_map.2 fun _ _ =>
      .sz _ (by hsz))))))).le (by omega)))).le (by omega)
theorem PI.k (o : PI w ε D e) {k} (l : k ≤ w) : ID D (tm (rid e 0 0 (.B k))) ∧ ID D (tm (rid e 0 0 (.out k))) ∧
    ID D (tm (rid e 0 0 (.pt k))) ∧ ID D (tm (rid e 0 0 (.rk k))) ∧ ∀ f < ε, ID D (tm (rid e 0 0 (.nf k f))) := by
  have := fun y m => o.2.2 y (.tail _ (.tail _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), m⟩)))
  refine ⟨this _ (by simp), this _ (by simp), this _ (by simp), this _ (by simp), fun f l => ?_⟩
  simp only [rid]; cases g : e.e.inAt k; exacts [this _ (by simp [l]), (o.1.2.1 _ (List.mem_of_getElem? g)).2 f l]
theorem PI.chg (o : PI w ε D e) (f) : Rq D [tm (rid e 0 f .chg)] 2 :=
  have c := in_h (o.2.2 _ (.head _)); ((c _ (.head _)).rq.cons ((c _ (.tail _ (.head _))).rq.cons .w)).h
theorem t_free (o : EI w ε D e) (c : ∀ v ∈ wds L.flatten, ID D (.w v)) (l : (L.length + P.g) / P.E < ε) : TW D (freeT P t L e) 0 0 Tt :=
  Tw.all _ fun y m => by
    have g := List.mem_product.1 (show (y.1, y.2) ∈ _ from m)
    obtain ⟨b, mb, g'⟩ := List.mem_flatMap.1 g.2
    obtain ⟨g1, g2⟩ := List.mem_filter.1 g'
    simp only [dated, List.mem_flatMap] at g1
    obtain ⟨Y, mY, z, mz, g1⟩ := g1
    have := Nat.div_le_div_right (c := P.E) (Nat.add_le_add_right (List.snd_lt_of_mem_zipIdx mb).le P.g)
    exact (Tw.eqT (c _ (List.mem_flatMap.2 ⟨Y, List.mem_flatten.2 ⟨_, List.fst_mem_of_mem_zipIdx mb, mY⟩, List.mem_append_right _
      (List.mem_flatten.2 ⟨z, mz, (List.of_mem_zip g1).2⟩)⟩)) ((o.2.1 _ g.1).2 _ (of_decide_eq_true g2 ▸ this.trans_lt l))).ret
theorem t_enter (o : HD w ε D ad L h pt) {new} (g : ∀ y ∈ new, NI D y) : TW D (enter t h new) 0 0 fun h D => HD w ε D ad L h pt :=
  have o' : HD w ε D ad L { h with notes := h.notes ++ new } pt := ⟨o.a, o.b, List.forall_mem_append.2 ⟨o.x, g⟩, o.k, o.c, o.p⟩
  (Tw.all _ fun y m => let c := List.mem_product.1 (show (y.1, y.2) ∈ _ from m)
    (Tw.eqT (g _ c.1).1 (o'.x _ c.2).1).ret).seq fun _ _ s _ => .pure fun _ s' => o'.mono (tr s s')
def adn (K : Book G) (v : Fin U) : Nat := (adrs K v).length
def zx (w ε : Nat) := w * (5 + ε * 2) + 14
theorem adn_add (K : Book G) (i t a t' a' v) : adn (K.add t a i) v = adn (K.add t' a' i) v ∧ adn K v ≤ adn (K.add t a i) v := by
  cases i <;> simp [adn, adrs, Book.add, List.filter_cons]; split <;> rfl
theorem t_exec (o : HD w ε D (adn (C.K s)) C.L h pt) (l : (C.L.length + P.g) / P.E < ε) {i} (g : Wi P w i) :
    TW D (execT P s t C h i) 0 (zx w ε) fun h D => HD w ε D (adn ((C.K s).add 0 (.inr 0) i)) C.L h pt := by
  have same : ∀ {h D}, (∀ v, i ≠ .addr v) → HD w ε D (adn (C.K s)) C.L h pt → ∀ D', D ⊆ D' →
      HD w ε D' (adn ((C.K s).add 0 (.inr 0) i)) C.L h pt := fun c o _ s => o.mono s fun v => by
    cases i <;> first | exact absurd rfl (c _) | simp [adn, adrs, Book.add]
  cases i <;> simp only [execT] <;> try exact .pure (same nofun o)
  · rename_i v
    refine (Tw.pay (Rq.sz (c := 14) (tm (.pk v (adn (C.K s) v + 1))) (by hsz)) fun D1 s1 g => (Tw.all _ fun k m =>
      (Tw.eqT ((o.k v k (Nat.le_of_lt_succ (List.mem_range.1 m))).1.mono s1) (g _ (.head _))).ret).seq fun _ _ s2 _ =>
      .pure (z := 0) fun D3 s3 => let o' := o.mono (tr s1 (tr s2 s3)); ⟨o'.a, o'.b, o'.x, fun v' k c => ?_, o'.c, o'.p⟩).le
      le_rfl (by unfold zx; omega)
    rw [adn, adrs_add] at c; split at c
    · subst v'; rcases Nat.le_succ_iff.1 (by simpa using c) with c | rfl
      exacts [o'.k _ _ c, ⟨(g _ (.head _)).mono (tr s2 s3), (o'.k _ 0 (Nat.zero_le _)).2⟩]
    · exact o'.k _ _ (by simpa [adn] using c)
  · rename_i u p r f
    split; swap; exact .pure (same nofun o)
    have ni : ∀ y ∈ (entry P s C h p r).e.ins, ID D y.c ∧ ID D y.rcm := fun y m => by
      obtain ⟨_, -, e0⟩ := List.mem_filterMap.1 m
      obtain ⟨z, e, rfl⟩ := Option.map_eq_some_iff.1 e0; exact ⟨(o.x _ (look_mem e)).1, (o.x _ (look_mem e)).2.1⟩
    refine Tw.pay (l := (entry P s C h p r).e.ins.flatMap fun y => (List.range ε).map fun f => tm (.nf p.w y f))
      (Rq.flat _ ((List.length_filterMap_le ..).trans ((List.length_filterMap_le ..).trans g.2)) fun y m =>
        .next (a := [.h .mk [nk Tm.h (sT p.w) y.k, y.rcm, y.c]]) ((Rq.sz (c := 4) _ (by hsz)).cons ((ni y m).2.rq.cons (ni y m).1.rq)).h
          fun _ _ g => .map _ (by simp) fun _ _ => ((g _ (.head _)).rq.cons .w).h) fun D1 s1 c =>
      have e : EI w ε D1 (entry P s C h p r) := ⟨g.1, fun y m => ⟨(ni y m).1.mono s1, fun f l => c _ (List.mem_flatMap.2
        ⟨y, m, List.mem_map_of_mem (List.mem_range.2 l)⟩)⟩, List.forall_mem_map.2 fun z _ => ?_⟩
      (t_free e (o.mono s1).c l).seq fun _ _ s2 _ => .pure fun D3 s3 => same (h := { h with pend := h.pend ++ [(u, entry P s C h p r)] }) nofun
        (let o := o.mono s1; ⟨List.forall_mem_append.2 ⟨o.a, List.forall_mem_singleton.2 e⟩, o.b, o.x, o.k, o.c, o.p⟩) _ (tr s2 s3)
    simp only [adrT]; cases z.2.2.1; simp [Tm.parts]
    simp only [Sum.elim_inr]; cases List.lookup _ (C.K s).adr <;> hsz
  · cases c : h.pend.lookup _; exact .pure (same nofun o)
    exact (t_free (o.a _ (look_mem c)) o.c l).seq fun _ _ s _ => .pure fun _ s' => same nofun o _ (tr s s')
theorem t_name : ∀ (l : List (Nat × (Bool → Side G))) {h : Hon U} {D m}, HD w ε D ad L h pt → l.length ≤ m → (∀ y ∈ l, SO P w (y.2 false)) →
    TW D (nameT P t l h) 0 (m * (8 * w + cplan w ε)) fun h D => HD w ε D ad L h pt
  | [], _, _, _, o, _, _ => .pure fun _ s => o.mono s
  | y :: l, h, D, m + 1, o, ln, g => by
    have := (g y (.head _)).1
    simp only [nameT]
    refine Tw.le (p := w * 0 + (w * 0 + 0)) (z := w * 4 + (w * 4 + (cplan w ε + m * (8 * w + cplan w ε)))) ?_ (by omega) (by rw [Nat.succ_mul m]; omega)
    refine (Tw.got _).seq fun (e : Pl U) _ s1 c => Tw.bind (Tw.each (n := w) _ (by simpa) fun j _ => Tw.shwz (Rq.sz (c := 4) _ (by hsz)))
      fun ci _ s2 _ => Tw.bind (Tw.each (n := w) _ (by simp; omega) fun j _ => Tw.shwz (Rq.sz (c := 4) _ (by hsz))) fun co D3 s3 lc => ?_
    have o := o.mono (tr s1 (tr s2 s3)); have z0 := o.a _ (look_mem c); have z : EI w ε D3 (e.ord ci co) := ⟨z0.1, z0.2.1, z0.2.2⟩
    exact Tw.pay z.pre fun _ s4 k => let o := o.mono s4; t_name l (m := m) (h := { h with plans := h.plans ++ [(y.1, e.ord ci co)] })
        ⟨o.a, List.forall_mem_append.2 ⟨o.b, List.forall_mem_singleton.2 ⟨z.mono s4, lc, List.forall_mem_map.1 k⟩⟩, o.x, o.k, o.c, o.p⟩
        (by simpa using ln) fun y m => g y (.tail _ m)
theorem t_open {H : Hist G} {u} (o : HD w ε D ad L h pt) (p : ∀ y ∈ H.pays, ∀ d, SO P w (y.2 d)) : TW D (openT P s t H h u) 0 0 Tt := by
  refine (Tw.got _).seq fun x _ s3 b => (Tw.got _).seq fun e _ s4 c => ?_
  have g := (o.mono (tr s3 s4)).b _ (look_mem c); have so : sizeOf P (x false) ≤ w := (p _ (look_mem b) false).1
  have le : ∀ y ∈ opens (sizeOf P (x false)) (x s) e.e.co, y.1 ≤ w := fun y m => by
    simp only [opens, List.mem_filterMap, Option.map_eq_some_iff, List.mem_range] at m
    obtain ⟨_, l, _, -, rfl⟩ := m; simp only; omega
  exact (Tw.each0 _ fun _ m => .shw (g.k (by simp at m; omega)).1).seq fun _ _ a1 _ => Tw.mono ((Tw.each0 _ fun _ m =>
    .shw (g.k (le _ m)).2.1).seq fun _ _ a1 _ => Tw.mono ((Tw.each0 _ fun _ m => .shw (g.k (le _ m)).2.2.1).seq fun _ _ a1 _ =>
    Tw.mono ((Tw.each0 _ fun _ m => .shw (in_h (g.k (le _ m)).2.1 _ (.tail _ (.head _)))).seq fun _ _ a1 _ =>
    Tw.mono (Tw.each0 _ fun _ m => .shw (in_h (g.k (le _ m)).2.2.1 _ (.head _))).ret a1) a1) a1) a1
def zr (w ε : Nat) := (w + 1) * (8 * w + cplan w ε) + (w + 1) * (10 * w + 12)
theorem t_reveal {vs out ok} (o : HD w ε D ad L h a.tab) (v : vs.length ≤ w + 1) (nw : (C.vers false q).length ≤ w + 1)
    (y : ∀ y ∈ vs, (y.r + P.g + P.A) / P.E < ε) (p : ∀ y ∈ (C.add E q).pays, ∀ d, SO P w (y.2 d)) :
    TW D (revealT P E s t C q vs out ok h a) 0 (zr w ε) fun r D => HD w ε D ad L r.2.1 r.2.2.tab ∧ ∀ l, r.1 ≠ .joined l := by
  refine Tw.le (p := 0 + ((w + 1) * 0 + 0)) (z := (w + 1) * (8 * w + cplan w ε) + ((w + 1) * (10 * w + 12) + 0)) ?_ (by omega) (by unfold zr; omega)
  refine (t_name _ o ((List.length_filterMap_le ..).trans ((List.length_filter_le ..).trans
    ((List.dedup_sublist _).length_le.trans (by simpa using nw)))) fun y m => p y (List.mem_append_right _ m) _).bind fun h D _ o =>
    (Tw.each (p := 0) (z := 10 * w + 12) (Θ := Tt) _ v fun z m =>
    (Tw.got _).seq fun x _ s1 b => (Tw.got _).seq fun e _ s2 c => ?_).bind (p' := 0) (z' := 0) fun _ _ s1 _ => (Tw.need _).seq
    fun _ _ s2 _ => (Tw.each0 _ fun u _ => t_open (o.mono (tr s1 s2)) p).seq
    fun os _ s3 _ => .pure fun _ s4 => ⟨let o := o.mono (tr s1 (tr s2 (tr s3 s4))); ⟨o.a, o.b, o.x, o.k, o.c, ?_⟩, nofun⟩
  · have g := (o.mono (tr s1 s2)).b _ (look_mem c); have so : sizeOf P (x false) ≤ w := (p _ (look_mem b) false).1
    refine (Tw.pay (z := 0) ((g.chg z.f).cons (Rq.map (n := 2 * w + 2) (c := 5) (f := fun i => tm (U := U) (.fr e.t z.r z.f i))
      (List.range (2 * w + 2)) (by simp) fun _ _ => .sz _ (by hsz))) fun _ s3 k => (Tw.each0 _ fun κ mκ => .shw ?_).ret).le le_rfl (by omega)
    simp only [keysOf, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, span, List.mem_range'_1] at mκ
    have := Nat.div_le_div_right (c := P.E) (Nat.sub_le (z.r + P.g + P.A) 1); have := y z m
    rcases mκ with (((((rfl | rfl | ⟨_, l, rfl⟩) | ⟨_, l, rfl⟩) | ⟨_, l, rfl⟩) | ⟨_, l, rfl⟩) | ⟨_, l, rfl⟩) | ⟨_, l, _, l', rfl⟩
    exacts [k _ (.head _), (g.k so).2.2.2.1.mono s3, (g.k (by omega)).1.mono s3, (g.k (by omega)).2.1.mono s3,
      (g.k (by omega)).2.2.1.mono s3, (g.k (by omega)).2.2.2.1.mono s3,
      k _ (.tail _ (List.mem_map.2 ⟨_, List.mem_range.2 (l.trans_le (by omega)), rfl⟩)), ((g.k (by omega)).2.2.2.2 _ (by omega)).mono s3]
  · simpa [List.filter_map, Function.comp_def] using o.p
theorem t_dec (o : HD w ε D ad L h pt) (p : ∀ y ∈ C.pays, ∀ d, SO P w (y.2 d)) (d c) : TW D (decT P s t C h a d c) 3 0 Tt := by
  unfold decT
  cases (a.tab.lookup c).join; swap; exact (Tw.ask (n := 2) (a := [d]) (by simp)).ret
  cases a.ups.find? _; exact .pure fun _ _ => trivial
  refine (Tw.need _).seq fun _ _ s1 _ => (t_open (o.mono s1) p).seq fun os _ s2 _ => (Tw.ask (n := 1) (a := [d]) le_rfl).bind (p' := 1) (z' := 0)
    fun v _ s3 _ => Tw.pub (p := 0) (l := [.w v]) (List.forall_mem_singleton.2 rfl) .w fun _ s4 k => ?_
  cases os.find? _; swap; exact .pure fun _ _ => trivial
  refine Tw.ret (Φ := Tt) ((Tw.got _).seq fun e _ s5 _ => (Tw.got _).seq fun x _ s6 _ => Tw.mono ?_ (tr s5 s6))
  cases (x s).outs[(perm e.e.co).getD _ 0]?; exact .pure fun _ _ => trivial
  exact (Tw.got _).seq fun v _ s5 _ => Tw.mono (Tw.all _ fun i m => (Tw.eqT (((o.k v 0 (Nat.zero_le _)).2 i
    (List.mem_range.1 m)).mono (tr s1 (tr s2 (tr s3 s4)))) (k _ (.head _))).ret) s5
def zq (w ε n : Nat) := zx w ε + zr w ε + 22 + 4 * n
theorem t_step (o : HD w ε D (adn (C.K s)) C.L h a.tab) (b : PB (SO P w) (fun _ => True) x C) (g : Wq P w q) (vl : (C.K s).vers.length ≤ x)
    (c : QO (SO P w) (fun _ => True) C.L.length q) (l : x + 1 ≤ n) (he : ε = (n + P.g + P.A) / P.E + 1) :
    TW D (stepT P E s t C h a q) (w * w + w + 12) (zq w ε n)
      fun r D => HD w ε D (adn ((C.after E q r.1).K s)) (C.after E q r.1).L r.2.1 r.2.2.tab ∧ ∀ l, r.1 = .joined l → l = lands C a
        (match q with | .block b => b | _ => []) := by
  have lL : (C.L.length + P.g) / P.E < ε := he ▸ Nat.lt_succ_of_le (Nat.div_le_div_right (by have := b.l; omega))
  obtain ⟨v1, v2, -⟩ := b.vers (E := E) c
  replace v1 : ∀ y ∈ C.vers false q, (y.r + P.g + P.A) / P.E < ε := fun y m =>
    he ▸ Nat.lt_succ_of_le (Nat.div_le_div_right (by have := v1 y m; omega))
  have so : ∀ y ∈ C.pays, ∀ d, SO P w (y.2 d) := fun y m d => (b.k d).2.1 _ (b.bk y m d)
  rcases q with ⟨i, β⟩ | ⟨d, i⟩ | _ | ⟨k, xs, β⟩ | ⟨v, y⟩ | B
  · have fin : ∀ {r h D pt}, HD w ε D (adn ((C.K s).add 0 (.inr 0) (i s))) C.L h pt →
        HD w ε D (adn ((C.after E (.seen i β) r).K s)) (C.after E (.seen i β) r).L h pt := fun {r _ _ _} o => by
      cases r <;> first | exact o.mono (fun _ => id) fun v => (adn_add _ _ _ _ 0 (.inr 0) v).2 | exact o.mono (fun _ => id) fun v => (adn_add _ _ C.t _ _ _ v).1.le
    simp only [stepT]; split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    refine ((t_exec o lL (g s)).bind (p' := 0) (z' := zr w ε + 22) fun h D _ o => ?_).le (by omega) (by unfold zq; omega)
    have vn : (C.vers false (.seen i β)).length ≤ w + 1 := Option.length_toList_le.trans (by omega)
    have rv := fun out ok => (t_reveal (Pm := Pm) (Z := Z) (s := s) (t := t) (out := out) (ok := ok) o vn vn v1 v2).le le_rfl
      (Nat.le_add_right _ 22)
    generalize hi : i s = j
    cases j <;> simp only [seenT] <;> first
      | exact .pure fun _ s => ⟨fin (o.mono s), nofun⟩
      | exact fun _ a _ _ b c => (rv _ _ _ a _ _ b c).imp fun _ _ e => ⟨e.1, e.2.1, fin e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
      | exact ((Tw.shwz (Rq.sz (c := 3) _ (by hsz))).bind fun _ _ s0 _ => (Tw.shwz (Rq.sz (c := 14) _ (by hsz))).bind fun _ _ s1 _ =>
        (Tw.shwz (Rq.sz (c := 5) _ (by hsz))).bind (p' := 0) (z' := 0)
        fun _ _ s2 _ => .pure fun _ s3 => ⟨fin (o.mono (tr s0 (tr s1 (tr s2 s3)))), nofun⟩).le le_rfl (by omega)
  · simp only [stepT]; split
    · subst s
      refine (((t_exec o lL g).bind (p' := 0) (z' := 3) (Ψ := fun h D => HD w ε D (adn ((C.K d).add 0 (.inr 0) i)) C.L h a.tab)
        fun h D _ o => ?_).bind (p' := 0) (z' := 0) fun h D _ o => .pure fun _ s => ⟨o.mono s fun v => by
        simp only [Pub.after, Pub.book, Function.update_self]; exact (adn_add ..).1.le, nofun⟩).le (by omega) (by unfold zq; omega)
      cases i <;> simp only [keyT] <;> try exact .pure fun _ s => o.mono s
      exact (Tw.shwz (Rq.sz (c := 3) _ (by hsz))).bind (p' := 0) (z' := 0) fun _ _ s1 _ => .pure fun _ s2 =>
        let o := o.mono (tr s1 s2); ⟨o.a, o.b, o.x, o.k, o.c, o.p⟩
    · exact .pure fun _ s' => ⟨o.mono s' fun v => by simp only [Pub.after, Pub.book, Function.update_of_ne (Ne.symm ‹_›)]; rfl, nofun⟩
  · exact .pure fun _ s => ⟨o.mono s, nofun⟩
  · have vn : (C.vers false (.build k xs β)).length ≤ w + 1 := (List.length_filterMap_le ..).trans (Nat.le_succ_of_le g)
    have rv := fun vs out ok v y => (t_reveal (Pm := Pm) (Z := Z) (s := s) (t := t) (vs := vs) (out := out)
      (ok := ok) o v vn y v2).le (Nat.zero_le (w * w + w + 12)) (show _ ≤ zq w ε n by unfold zq; omega)
    cases k <;> simp only [stepT] <;> (try split) <;> first
      | exact .pure fun _ s => ⟨o.mono s, nofun⟩
      | exact fun _ a _ _ b c => (rv _ _ _ vn v1 _ a _ _ b c).imp fun r _ e =>
        ⟨e.1, e.2.1, by cases r.1 <;> exact e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
      | exact fun _ a _ _ b c => (rv [] _ _ (by simp) nofun _ a _ _ b c).imp fun r _ e =>
        ⟨e.1, e.2.1, by cases r.1 <;> exact e.2.2.1, fun l => (absurd · (e.2.2.2 l))⟩
  · have ty : ∀ Y l D', D ⊆ D' → TW D' (tryT P s t C h a v y Y l) (w * w + w + 12) (zq w ε n) fun r D => HD w ε D
        (adn ((C.after E (.give v y) r.1).K s)) (C.after E (.give v y) r.1).L r.2.1 r.2.2.tab ∧ ∀ l, r.1 = .joined l → l = lands C a [] :=
      fun Y l _ s0 => ((Tw.ask (n := w + 1) (a := _ :: _) (Nat.succ_le_succ g)).bind fun _ _ s1 _ => (Tw.ask (n := 2) le_rfl).bind fun _ _ s2 _ =>
        (Tw.ask (n := 3) le_rfl).bind (p' := 3) (z' := 0) fun c _ s3 _ => by
          split; swap; exact .pure fun _ s => ⟨o.mono (tr s0 (tr s1 (tr s2 (tr s3 s)))), nofun⟩
          exact Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws [c, l.getD 0 0, v.1] le_rfl) fun _ s4 k =>
            (t_enter (o.mono (tr s0 (tr s1 (tr s2 (tr s3 s4))))) (List.forall_mem_map.2 fun _ m =>
              ⟨k _ (.head _), k _ (.tail _ (.head _)), k _ (.tail _ (.tail _ (.head _)))⟩)).seq
            fun _ _ _ o => .pure fun _ s => ⟨o.mono s, nofun⟩).le (by omega) (by omega)
    simp only [stepT]
    cases cellAt C.L y; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    simp only [Option.elim_some]
    cases (a.tab.lookup _).join; swap; exact ty _ _ _ fun _ => id
    cases a.ups.find? _; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    refine (Tw.need _).seq fun _ _ s1 _ => (t_open (o.mono s1) so).seq fun os _ s2 _ => ?_
    cases os.find? _; swap; exact ty _ _ _ (tr s1 s2)
    rename_i Y r _ _ _ _ _
    refine (Tw.bind (p := w + 2) (z := 11) (Φ := Tt) (p' := 0) (z' := 0) ((Tw.got _).seq fun e _ s3 _ => (Tw.got _).seq fun _ _ s4 _ =>
      (Tw.ask (n := w + 1) (a := _ :: _) (Nat.succ_le_succ g)).bind (p' := 0) (z' := 11) fun ψ _ s5 _ => Tw.pay (z := 0)
      ((Rq.sz (c := 9) (tm (U := U) (.cm e.t (r.2.pts.idxOf Y.2 + 1) (.w v.1) (.w ψ) (e.e.outAt (r.2.pts.idxOf Y.2)).v)) (by hsz)).cons
        (Rq.ws (n := 2) (v.1 :: Y.1.cms[y.q]?.toList) (Nat.succ_le_succ Option.length_toList_le))) fun _ s6 k => Tw.all _ fun m c => ?_)
      fun _ _ s3 _ => .pure fun _ s => ⟨o.mono (tr s1 (tr s2 (tr s3 s))), nofun⟩).le (by omega) (by unfold zq; omega)
    have o := o.mono (tr s1 (tr s2 (tr s3 (tr s4 (tr s5 s6))))); have km := k _ (.tail _ (.tail _ (List.mem_map_of_mem c)))
    exact (Tw.eqT (k _ (.head _)) km).seq fun _ _ a1 _ => Tw.mono (Tw.each0 _ fun z m => (Tw.eqT (o.x z m).2.2
      (k _ (.tail _ (.head _)))).seq fun _ _ a1 _ => Tw.mono (Tw.eqT (o.x z m).1 km).ret a1).ret a1
  · simp only [stepT]; split; swap; exact .pure fun _ s => ⟨o.mono s, nofun⟩
    have ll : (lands C a B).length ≤ n := (List.length_filterMap_le ..).trans (by
      rw [List.length_insertionSort]; exact (List.length_filter_le ..).trans (by have := b.len.1; simp; omega))
    refine (Tw.pub (p := 0) (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws (wds B) g) fun D s0 k => Tw.pay (z := 0)
      ((Rq.map (n := n) (c := 2) (f := fun y => tm y.1) (hidden s C h a) ((List.length_filterMap_le ..).trans
        ((List.length_filter_le ..).trans (by omega))) fun y m => ?_).app (Rq.flat (c := 2) (f := fun y => (h.plans.lookup y.1).toList.map
        fun e => tm (rid e 0 y.2 .chg)) _ ll fun y _ => ?_)) fun D s1 k' => ?_).le (by omega) (by unfold zq; omega)
    · obtain ⟨z, -, c0⟩ := List.mem_filterMap.1 m
      obtain ⟨e, c, rfl⟩ := Option.map_eq_some_iff.1 c0; exact ((o.mono s0).b _ (look_mem c)).chg _
    · cases c : h.plans.lookup y.1; exacts [Rq.nil.le (by omega), ((o.mono s0).b _ (look_mem c)).chg _]
    replace o := o.mono (tr s0 s1)
    have nw : ∀ y ∈ newT s C h (lands C a B), NI D y ∧ ID D y.2.cell := fun y m => by
      simp only [newT, madeT, List.mem_flatMap, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff, Option.mem_toList] at m
      obtain ⟨z, mz, p, c, e, c', rfl | ⟨z', -, v, d, rfl⟩⟩ := m <;> have g := o.b _ (look_mem c')
      · have := k' _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, mz, List.mem_map_of_mem (Option.mem_toList.2 c')⟩))
        exact ⟨⟨this, in_h (in_h this _ (.head _)) _ (.head _), in_h (in_h this _ (.head _)) _ (.tail _ (.head _))⟩, g.2.2 _ (.tail _ (.head _))⟩
      · have := g.k (k := (perm e.e.co).idxOf z'.2) (List.idxOf_le_length.trans ((perm_len _).le.trans g.2.1))
        exact ⟨⟨this.2.1, in_h (in_h this.2.1 _ (.head _)) _ (.head _), in_h (in_h this.2.1 _ (.head _)) _ (.tail _ (.head _))⟩, this.2.2.1⟩
    refine (Tw.all _ fun y m => (Tw.mem (k' _ (List.mem_append_left _ (List.mem_map_of_mem m))) (List.forall_mem_map.2 fun Y m =>
      (k _ (List.mem_map_of_mem (List.mem_flatMap.2 ⟨Y, (List.mem_filter.1 m).1, .head _⟩))).mono s1)).ret).seq fun _ _ a1 _ => Tw.mono
      ((Tw.all _ fun y m => (Tw.mem (nw y m).1.1 fun v m => o.c v ?_).ret).seq fun _ _ a1 _ => Tw.mono ((Tw.need _).seq fun _ _ a1 _ =>
      Tw.mono ((Tw.all _ fun y m => (Tw.mem (nw y m).2 o.p).ret).seq fun _ _ a1 _ => Tw.mono ((t_enter o fun y m => (nw y m).1).seq
      fun _ _ s3 o => .pure fun _ s4 => ⟨let o := o.mono s4; ⟨o.a, o.b, o.x, o.k, fun v m => ?_, o.p⟩,
        fun _ e => (Ans.joined.inj e).symm⟩) a1) a1) a1) a1
    · simp only [leaves, List.mem_flatMap] at m
      obtain ⟨b, m1, Y, m2, m3⟩ := m
      exact List.mem_flatMap.2 ⟨Y, List.mem_flatten.2 ⟨b, m1, m2⟩, List.mem_append_left _ m3⟩
    · simp only [Pub.after, Pub.book, wds, List.flatten_append, List.flatMap_append, List.flatten_singleton] at m
      exact (List.mem_append.1 m).elim (o.c v) fun m => (k _ (List.mem_map_of_mem m)).mono (tr s1 (tr s3 s4))
theorem t_game {X} (he : ε = (n + P.g + P.A) / P.E + 1) (A : Adv G) : ∀ {c j C h a D x p z}, Within (Wc w) (Wq P w) A c j →
    PB (SO P w) (fun _ => True) x C → (C.K s).vers.length ≤ x →
    HD w ε D (adn (C.K s)) C.L h a.tab → x + j ≤ n → Sz D p z → p + c * ((w + 1) * (w + 2) + 9) + j * (w * w + w + 12) ≤ Pm →
    z + j * zq w ε n ≤ Z → Met (Pm + Z + 1) Z (gameT P E s t X A C h a) D := by
  induction A with
  | out => intros; trivial
  | call c k ih =>
    rintro (_ | m) j C h a D x p z ⟨l0, g, f⟩ b vl o l u lp lz; cases l0
    rw [Nat.succ_mul] at lp
    have fin : ∀ (l : List Call) (m : M (List Nat)), (TW D m (w * (w + 1) + 1) 0 fun r _ => r.length ≤ w + 1) → ∀ (r : List Nat → _) (B : List Nat → _),
        Met (Pm + Z + 1) Z (m fun vs => gameT P E s t X (k (r vs)) C h { a with B := B vs, tab := a.tab ++ tabT l vs }) D := fun l' m' tw r B =>
      ((tw.bind fun vs _ _ ln => Tw.pub (p := 0) (z := 0) (m := pure vs) (Φ := fun vs D => ∀ v ∈ vs, ID D (.w v))
        (List.forall_mem_map.2 fun _ _ => rfl) (Rq.ws _ ln) fun _ _ k => .pure fun _ s v m => (k _ (List.mem_map_of_mem m)).mono s).le
        (p' := (w + 1) * (w + 2)) (by nlinarith) le_rfl) D (fun _ => id) p z (by omega) (by omega) u _ fun vs D' e =>
        ih _ (f _) b vl (let o := o.mono e.1; ⟨o.a, o.b, o.x, o.k, o.c, by
          simp only [List.filter_append, List.map_append, List.forall_mem_append]
          exact ⟨o.p, List.forall_mem_map.2 fun y m => let ⟨z, m, c⟩ := List.mem_map.1 (List.mem_filter.1 m).1
            c ▸ e.2.2 _ (List.of_mem_zip (List.mem_filter.1 m).1).2⟩⟩) l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
    cases c <;> simp only [gameT]
    · rename_i c
      exact fin [c] ((Play.ask c.1 c.2 : M Nat) >>= fun v => pure [v]) (((Tw.ask g).bind (p' := 0) (z' := 0) fun _ _ _ _ =>
        .pure fun _ _ => by simp).le (by nlinarith) le_rfl) (fun vs => (vs.headD 0, a.B)) fun _ => a.B
    · exact fin _ _ (fun _ a _ _ b c => ((Tw.asks g).le (Nat.le_succ _) le_rfl _ a _ _ b c).imp fun _ _ e =>
        ⟨e.1, e.2.1, Nat.le_succ_of_le e.2.2⟩) _ _
    · exact t_dec o (fun y m d => (b.k d).2.1 _ (b.bk y m d)) _ _ D (fun _ => id) p z (by omega) (by omega) u _ fun _ _ e =>
        ih _ (f _) b vl (o.mono e.1) l e.2.1 (by simp only [Nat.add_sub_cancel]; omega) lz
  | query q k ih =>
    rintro m (_ | j) C h a D x p z ⟨l0, g, f⟩ b vl o l u lp lz; cases l0
    rw [Nat.succ_mul j] at lp lz
    simp only [gameT]; split
    swap; exact ih _ (f _) (x := x) (by cases q <;> exact ⟨b.1, b.2, b.3, b.4, b.5, b.6⟩) (by cases q <;> exact vl) (by cases q <;> exact o)
      (by simp; omega) u (by simp; omega) (by simp; omega)
    have c : QO (SO P w) (fun _ => True) C.L.length q := qo_of ‹_› (by
      cases q <;> first | trivial | exact fun d _ _ _ _ e => (e ▸ g d :) | exact fun _ _ _ _ e => (e ▸ g :))
    exact t_step o b g vl c (by omega) he D (fun _ => id) p z (by omega) (by omega) u _ fun r D' e => ih _ (f _)
      (b.after c fun l e' => e.2.2.2 l e' ▸ keys_sub _) ((vers_after ..).trans (Nat.succ_le_succ vl)) e.2.2.1 (by simp; omega) e.2.1
      (by simp; omega) (by simp; omega)
/-- the counters of the play on terms, for A within c calls and n queries of width w -/
theorem met {N c} (hP : P.Plain) (A : Adv G) (f : Within (Wc w) (Wq P w) A c n) (s t : Bool) :
    let Z := 54 * U + n * ((w + 1) ^ 2 * (170 + 8 * ((n + P.g + P.A) / P.E + 1)) + 4 * n)
    let Q := c * ((w + 1) * (w + 2) + 9) + n * (w * w + w + 12) + Z + 1
    Upto N Q Z (ideal (playT P E s t (Xs P [0, 1, 4, 5, 6, 7, 8, 9] E) A) .init) fun _ => none := by
  intro Z Q
  refine met_upto _ (Nat.succ_pos _) ?_
  obtain ⟨X, k, l⟩ := Rq.flat (D := []) (n := U) (c := 54) (f := fun v => tm (.pk v 0) :: (List.range 8).map fun i => tm (.ek v i))
    (List.finRange U) (by simp) fun _ _ => (Rq.sz (c := 14) _ (by hsz)).cons (.map (n := 8) (c := 5) _ le_rfl fun _ _ => .sz _ (by hsz))
  exact met_grow (t_game (n := n) (x := 0) (p := 0) (z := U * 54) rfl _ f ⟨le_rfl, nofun, .nil, nofun, fun _ => ⟨le_rfl, nofun, nofun⟩,
    .nil, nofun⟩ le_rfl ⟨nofun, nofun, nofun, fun v j c => ⟨Nat.le_zero.1 c ▸ k _ (List.mem_flatMap.2 ⟨v, List.mem_finRange v, .head _⟩), fun i l =>
      k _ (List.mem_flatMap.2 ⟨v, List.mem_finRange v, .tail _ (List.mem_map.2 ⟨i, List.mem_range.2 l, rfl⟩)⟩)⟩, nofun, nofun⟩
    (by omega) ⟨by simpa using l, List.countP_le_length.trans (by simpa using l)⟩ (by omega)
    (add_le_add (by omega) (Nat.mul_le_mul_left _ (by
      simp only [zq, zx, zr, cplan]; generalize _ / _ + 1 = ε; ring_nf; omega))))
open Classical in
/-- **Advantage at most 4QZ/N, for at most c calls and n queries of width w in every real run.** -/
theorem counted {N c} (hP : P.Plain) (hN : 0 < N) (A : Adv G)
    (g : Makes E P.M (scheme P) (Xs P [0, 1, 4, 5, 6, 7, 8, 9] E) (Wc w) (Wq P w) A c n) :
    let Z := 54 * U + n * ((w + 1) ^ 2 * (170 + 8 * ((n + P.g + P.A) / P.E + 1)) + 4 * n)
    let Q := c * ((w + 1) * (w + 2) + 9) + n * (w * w + w + 12) + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage E P.M (scheme P) (Xs P [0, 1, 4, 5, 6, 7, 8, 9] E) N l A ≤ 4 * Q * Z / N := by
  intro Z Q
  simp only [cut_adv g, show (4 * Q * Z / N : ℚ) = 2 * Q * (Z + Z) / N by ring]
  exact passes_upto (Z := fun _ => Z) hP.ok hN (plain_covers hP (by simp) (by simp)) _ (met hP _ (cut_fit A c n))
#print axioms counted
end PrivacyGame.Logged
