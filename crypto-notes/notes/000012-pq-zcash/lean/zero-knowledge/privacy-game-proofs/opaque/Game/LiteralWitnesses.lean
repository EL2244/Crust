import Game.LiteralTakeTests
/-! Every record has a witness that the finder holds; the two games run alike on clean calls -/
namespace PrivacyGame.Recursive
open PrunedLedger Hide
set_option synthInstance.maxSize 4000
variable {U : Nat} {P : Params} {S : PrunedLedger.Scheme Nat} {R : Pubr} {H : Hash Nat} {ws ws' : List Wit} {ch : Chain}
  {ω : K Tag Nat → Nat} {b held : Bool} {C : Pub (sig U)} {σ : Priv (sig U)}
local notation "G" => sig U
local notation "ER" => envR (U := U) S ω
local notation "HH" => Env.H (envR (U := U) S ω)
local notation "SC" => scheme (U := U) P S R
local notation "LT" => lit (U := U) P S R held
variable (b C) in
def Owns (gw : Nat → Option (Fin U)) : Hd → Fin U → Prop
  | .given g, w => g < C.t ∧ gw g = some w | .rest u, w => ∃ p, C.pays.lookup u = some p ∧ (p b).w = w
  | .slot u j, w => ∃ p o, C.pays.lookup u = some p ∧ o ∈ (p b).outs ∧ o.1 = j ∧ (C.K b).adr.lookup o.2.2.1 = some w
theorem Owns.fn {gw h w w'} (a : Owns b C gw h w) (c : Owns b C gw h w') : w = w' := by
  cases h
  · exact Option.some.inj (a.2.symm.trans c.2)
  · obtain ⟨p, a, rfl⟩ := a; obtain ⟨p', c, rfl⟩ := c; cases a.symm.trans c; rfl
  · obtain ⟨p, o, a, m, rfl, e⟩ := a; obtain ⟨p', o', c, m', j, e'⟩ := c; cases a.symm.trans c
    obtain ⟨x, f, g⟩ := mem_outs.1 m; obtain ⟨x', f', g'⟩ := mem_outs.1 m'
    rw [j] at f' g'; cases f.symm.trans f'; cases g.symm.trans g'; exact Option.some.inj (e.symm.trans e')
theorem Owns.mono {gw gw' h w} {C' : Pub G} (a : Owns b C gw h w) (t : C.t ≤ C'.t) (p : C.pays <+: C'.pays)
    (d : (C.K b).adr <+: (C'.K b).adr) (g : ∀ x < C.t, gw' x = gw x) : Owns b C' gw' h w := by
  obtain ⟨_, p⟩ := p; obtain ⟨_, d⟩ := d
  cases h
  · exact ⟨a.1.trans_le t, (g _ a.1).trans a.2⟩
  · exact a.imp fun _ c => ⟨p ▸ look_app c.1, c.2⟩
  · obtain ⟨x, o, a, m, j, e⟩ := a; exact ⟨x, o, p ▸ look_app a, m, j, d ▸ look_app e⟩
variable (P H ws ch) in
def UpOk (m : Form × Box) : Prop := (∀ x ∈ m.2.v, Known P H ws ch x) ∧ ∀ j < m.1.eff.c, At P H ws ch ch.length (m.1.inst P 0 j)
theorem UpOk.mono {m bs} (a : UpOk P H ws ch m) (s : ws ⊆ ws') : UpOk P H ws' (ch ++ bs) m :=
  ⟨fun x g => (a.1 x g).mono s, fun j l => (a.2 j l).mono s le_rfl (by simp)⟩
theorem UpOk.mono' {m} (a : UpOk P H ws ch m) (s : ws ⊆ ws') : UpOk P H ws' ch m := by simpa using a.mono (bs := []) s
theorem Known.mono' {x} (a : Known P H ws ch x) (s : ws ⊆ ws') : Known P H ws' ch x := by simpa using a.mono (bs := []) s
theorem Taken.mono {Q Q' : Hd → Fin U → Prop} {l l' tk bs} (a : Taken H ch Q l tk) (q : ∀ h w, Q h w → Q' h w)
    (s : tk.map (·.2.2.2) ⊆ l') : Taken H (ch ++ bs) Q' l' tk :=
  ⟨fun z m => let ⟨a, ⟨c, d, e⟩, f, _⟩ := a.1 z m
    ⟨a, ⟨c, List.mem_append_left _ d, e⟩, q _ _ f, s (List.mem_map_of_mem m)⟩, a.2⟩
theorem Taken.mono' {Q Q' : Hd → Fin U → Prop} {l l' tk} (a : Taken H ch Q l tk) (q : ∀ h w, Q h w → Q' h w)
    (s : tk.map (·.2.2.2) ⊆ l') : Taken H ch Q' l' tk := by simpa using a.mono (bs := []) q s
variable (P S ω b C σ ws) in
structure LInv : Prop where
  mined : Mined P HH ws (fullChain P C.L)
  box : ∀ x ∈ σ.box.1, Known P HH ws (fullChain P C.L) x
  ups : ∀ m ∈ σ.ups, UpOk P HH ws (fullChain P C.L) m.2.up
  own : ∃ gw l, Taken HH (fullChain P C.L) (Owns b C gw) l σ.took ∧ ∀ y ∈ (C.K b).notes, Owns b C gw y.1 y.2.owner
theorem LInv.grow (I : LInv P S ws ω b C σ) {σ' : Priv G} (s : ws ⊆ ws') (t : σ'.took = σ.took := by rfl)
    (x : ∀ x ∈ σ'.box.1, x ∈ σ.box.1 ∨ Known P HH ws' (fullChain P C.L) x := by exact fun _ => .inl)
    (u : ∀ m ∈ σ'.ups, m ∈ σ.ups ∨ UpOk P HH ws' (fullChain P C.L) m.2.up := by exact fun _ => .inl) : LInv P S ws' ω b C σ' :=
  ⟨⟨I.1.1, I.1.2, fun y m j l => by simpa using (I.1.3 y m j l).mono (bs := []) s (forms_lt' m).le le_rfl⟩,
    fun y m => (x y m).elim (fun m => (I.box y m).mono' s) id, fun y m => (u y m).elim (fun m => (I.ups y m).mono' s) id,
    t ▸ I.own⟩
theorem LInv.after (I : LInv P S ws ω b C σ) {q a}
    (h : (∀ v t, a ≠ .took v t) ∧ ∀ l, a ≠ .joined l := by exact ⟨nofun, nofun⟩) :
    LInv P S ws ω b (C.after P.E q a) σ := by
  have f : (C.after P.E q a).L = C.L ∧ ((C.after P.E q a).K b).notes = (C.K b).notes ∧ C.pays <+: (C.after P.E q a).pays ∧
      (C.K b).adr <+: ((C.after P.E q a).K b).adr := by
    simp only [Pub.after, Pub.book]; split
    · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_append ..⟩
    · exact ⟨rfl, rfl, List.prefix_append .., List.prefix_append ..⟩
    · rename_i d _ _ _ _ _
      by_cases e : b = d
      · subst e; simp only [Function.update_self]; exact ⟨trivial, rfl, List.prefix_rfl, List.prefix_append ..⟩
      · simp only [Function.update_of_ne e]; exact ⟨trivial, trivial, List.prefix_rfl, List.prefix_rfl⟩
    · exact ⟨rfl, rfl, List.prefix_append .., List.prefix_rfl⟩
    · exact absurd rfl (h.1 _ _)
    · exact absurd rfl (h.2 _)
    · exact ⟨rfl, rfl, List.prefix_rfl, List.prefix_rfl⟩
  obtain ⟨gw, l, c, d⟩ := I.own
  have m := fun h w (o : Owns b C gw h w) => o.mono (C' := C.after P.E q a) (Nat.le_succ _) f.2.2.1 f.2.2.2 fun _ _ => rfl
  exact ⟨f.1 ▸ I.1, f.1 ▸ I.2, f.1 ▸ I.3, gw, _, f.1 ▸ c.mono' m fun _ => id, f.2.1 ▸ fun y k => m _ _ (d y k)⟩
theorem rel_ok {E : Env U Nat} {e y L z m} (g : release P S E e y L = some z) (k : z.made = some m) :
    UpOk P E.H (build P E.H (e.plan P E) 0 ((fullChain P L).take (P.L + 1 + y.r)) 0).vw (fullChain P L) m.up := by
  simp only [release, moveR, List.getElem?_cons_zero, Option.bind_some, prove] at g
  split at g <;> cases g
  cases k
  rename_i q; split at q <;> cases q
  rename_i Y q; split at q <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at q
  obtain ⟨⟨l, -, v⟩, rfl⟩ := q
  have : ∀ j < (e.eff P E).c, At P E.H (build P E.H (e.plan P E) 0 ((fullChain P L).take (P.L + 1 + y.r)) 0).vw (fullChain P L)
      (fullChain P L).length ((build P E.H (e.plan P E) (e.sig P S E) ((fullChain P L).take (P.L + 1 + y.r)) y.f).inst P 0 j) :=
    fun j c => ⟨_, by
      rw [WForm.v, getD_lt (by simpa [build, Entry.eff, Entry.plan, plan, Eff.c] using c)]; exact List.getElem_mem _, _, l, v j c⟩
  refine ⟨fun x m => ?_, this⟩
  obtain ⟨j, m, rfl⟩ := List.mem_map.1 (List.append_nil _ ▸ m)
  exact .inr (this j (List.mem_range.1 (List.mem_filter.1 ‹_›).1))
theorem exec_ok (i) : (σ.exec SC ω b C i).2.took = σ.took ∧ (σ.exec SC ω b C i).2.ups = σ.ups ∧
    (σ.exec SC ω b C i).2.box = σ.box ∧ ∀ z m, (σ.exec SC ω b C i).1 = some z → z.made = some m →
      ∃ y, i.ver C.t = some y ∧ UpOk P HH (proved P S ω (σ.exec SC ω b C i).2 C.L y) (fullChain P C.L) m.up := by
  simp only [Priv.exec]
  cases c : σ.alg SC C i with
  | none => exact ⟨rfl, rfl, rfl, nofun⟩
  | some m =>
  refine ⟨rfl, rfl, ?_⟩
  generalize (C.K b).who i = l
  rcases i with _ | _ | ⟨u, _⟩ | ⟨u, _⟩ | ⟨_, _, _ | _ | _⟩ <;>
    simp only [Priv.alg, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at c
  · subst c; exact ⟨rfl, by rintro _ _ ⟨⟩ ⟨⟩⟩
  · obtain ⟨_, -, _, -, rfl⟩ := c
    rcases l with _ | ⟨w, l⟩; exact ⟨rfl, nofun⟩
    simp only [Option.elim, Priv.run, scheme, List.map_cons, List.head?_cons]
    split
    swap; exact ⟨rfl, nofun⟩
    refine ⟨rfl, fun z m g k => ⟨_, rfl, (rel_ok g k).mono' fun x a => List.mem_flatMap.2 ⟨w, List.mem_finRange _,
      List.mem_flatMap.2 ⟨(u, _), ?_, a⟩⟩⟩⟩
    simp
  · subst c
    rcases l with _ | ⟨w, l⟩; exact ⟨rfl, nofun⟩
    refine ⟨rfl, fun z m g k => ?_⟩
    obtain ⟨e, d, g⟩ := Option.bind_eq_some_iff.1 g
    refine ⟨_, rfl, (rel_ok g k).mono' fun x a => List.mem_flatMap.2 ⟨w, List.mem_finRange _,
      List.mem_flatMap.2 ⟨(u, e), ?_, a⟩⟩⟩
    simpa [Priv.run, scheme] using look_mem d
  · obtain ⟨_, -, rfl⟩ := c
    cases l; exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ _ ⟨⟩ ⟨⟩⟩]
  · subst c; cases l; exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ _ ⟨⟩ ⟨⟩⟩]
theorem mapM_rel {α β} {f : α → Option β} : ∀ {l l'}, List.mapM f l = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], _, e => by cases e; exact .nil
  | a :: l, _, e => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨x, c, y, d, rfl⟩ := e; exact .cons c (mapM_rel d)
theorem rel_mem {α β} {Q : α → β → Prop} {l l' y} (g : List.Forall₂ Q l l') (m : y ∈ l') : ∃ x ∈ l, Q x y := by
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨x, a, b⟩ := (f2_get g).2 m; exact ⟨x, List.mem_of_getElem? a, b⟩
theorem rel_nodup {α β γ} {Q : α → β → Prop} {f : β → γ} {l l'} (g : List.Forall₂ Q l l') (d : l.Nodup)
    (h : ∀ a ∈ l, ∀ c ∈ l, ∀ x y, Q a x → Q c y → f x = f y → a = c) : (l'.map f).Nodup := by
  induction g with
  | nil => exact .nil
  | cons a g ih =>
    refine List.nodup_cons.2 ⟨fun m => ?_, ih (List.nodup_cons.1 d).2 fun a m c m' => h a (.tail _ m) c (.tail _ m')⟩
    obtain ⟨y, m, e⟩ := List.mem_map.1 m
    obtain ⟨c, k, q⟩ := rel_mem g m
    exact (List.nodup_cons.1 d).1 (h _ (.tail _ k) _ (.head _) _ _ q a e ▸ k)
theorem pw_sym {α} {r : α → α → Prop} {l : List α} (h : l.Pairwise r) (s : ∀ a b, r a b → r b a) {a b} (ha : a ∈ l)
    (hb : b ∈ l) (n : a ≠ b) : r a b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  rcases Nat.lt_trichotomy i j with c | rfl | c
  exacts [List.pairwise_iff_getElem.1 h i j hi hj c, absurd rfl n, s _ _ (List.pairwise_iff_getElem.1 h j i hj hi c)]
theorem exec_eq (I : LInv P S ws ω b C σ) {i} (ok : (C.K b).ok P.M C.L.length i)
    (x0 : ∀ x ∈ sideOf (C.K b) i, onPay P (C.K b) x.1 x.2 0) : σ.exec LT ω b C i = σ.exec SC ω b C i := by
  rcases i with _ | _ | ⟨u, p, r, f⟩ | _ | ⟨_, _, _ | _ | _⟩ <;> try rfl
  simp only [Priv.exec, Priv.alg]
  cases e : p.ins.mapM fun h => (σ.took.lookup h).map (·.2); rfl
  cases p.outs.mapM fun o => (σ.res o.2.2.1).map (·, o.2.2.2); rfl
  obtain ⟨-, -, ⟨-, nd, w1⟩, -⟩ := of_decide_eq_true ok
  obtain ⟨gw, l, t, d⟩ := I.own
  have own : ∀ h ∈ p.ins, ∀ z, σ.took.lookup h = some z → z.1 ∈ (C.K b).owners p.ins := fun h m z c => by
    obtain ⟨-, y, g, -⟩ := w1 h m
    exact List.mem_filterMap.2 ⟨h, m, by
      rw [show _ = _ from g]; exact congrArg some ((d _ (look_mem g)).fn (t.1 _ (look_mem c)).2.2.1)⟩
  have := rel_nodup (f := fun x => cmOf HH x.2) (mapM_rel e) nd fun a m c m' x y g g' e => by
    obtain ⟨z, g, rfl⟩ := Option.map_eq_some_iff.1 g; obtain ⟨z', g', rfl⟩ := Option.map_eq_some_iff.1 g'
    by_contra n
    exact pw_sym t.2 (fun _ _ k e => (k e.symm).symm) (look_mem ‹_ = some z›) (look_mem ‹_ = some z'›)
      (fun k => n (congrArg Prod.fst k)) (of_decide_eq_true (x0 _ rfl) _ (own a m z ‹_›) _ (own c m' z' ‹_›)) e
  simp only [Option.bind_some, Option.map_some, Option.elim, Priv.run, lit, if_pos this]
theorem fold_eq {α} {J : Priv G → Prop} {f g : Priv G → α → Priv G} : ∀ (l : List α) {σ}, J σ →
    (∀ σ, ∀ a ∈ l, J σ → f σ a = g σ a ∧ J (g σ a)) → l.foldl f σ = l.foldl g σ ∧ J (l.foldl g σ)
  | [], _, j, _ => ⟨rfl, j⟩
  | a :: l, σ, j, h => by
    rw [List.foldl_cons, List.foldl_cons, (h σ a (.head _) j).1]
    exact fold_eq l (h σ a (.head _) j).2 fun σ x m => h σ x (.tail _ m)
variable {X : Pub (sig U) → Query (sig U) → Bool}
theorem step_eq (hP : P.Ok) (I : LInv P S ws ω b C σ) {q} (x0 : Xs P [0] C q) (al : C.allows P.E P.M X q)
    (c : ∀ l, notes σ q = some l → Clean HH (callsV P HH (dress P HH ws
      (fullChain P (C.after P.E q (answer P.E SC ω b C σ q).1).L)) ++ l.flatMap (·.calls HH))) :
    answer P.E LT ω b C σ q = answer P.E SC ω b C σ q ∧ LInv P S (ws ++ (verOf b C.t q).toList.flatMap (proved P S ω
      (answer P.E SC ω b C σ q).2 C.L)) ω b (C.after P.E q (answer P.E SC ω b C σ q).1) (answer P.E SC ω b C σ q).2 := by
  have sub := @List.subset_append_left _ ws
  replace al := (Bool.and_eq_true_iff.1 al).2
  cases q with
  | seen i β =>
    have e := exec_eq (R := R) (held := held) I ((of_decide_eq_true al).1 b) fun x m => of_decide_eq_true x0 b x m 0 (.head _)
    obtain ⟨e1, e2, e3, e4⟩ := exec_ok (P := P) (S := S) (R := R) (ω := ω) (b := b) (C := C) (σ := σ) (i b)
    simp only [answer, verOf]; split
    · refine ⟨rfl, LInv.after (I.grow (sub _))⟩
    refine ⟨by rw [e]; rfl, ?_⟩
    rcases z : (σ.exec SC ω b C (i b)).1 with _ | ⟨rq, _ | m⟩
    · exact LInv.after (I.grow (sub _) (by exact e1) (by exact fun _ m => .inl (e3 ▸ m)) (by exact fun _ m => .inl (e2 ▸ m)))
    · exact LInv.after (I.grow (sub _) (by exact e1) (by exact fun _ m => .inl (e3 ▸ m)) fun _ m => .inl (by simpa [Priv.show, e2] using m))
    obtain ⟨y, v, u⟩ := e4 _ m z rfl
    have u := u.mono' (List.subset_append_right ws _)
    simp only [v, Option.toList_some, List.flatMap_singleton]
    refine LInv.after (I.grow (sub _) (by exact e1) (fun x k => ?_) fun x k => ?_)
    · exact (Multiset.mem_add.1 k).symm.imp (e3 ▸ id) (u.1 x)
    · exact (List.mem_append.1 k).imp (e2 ▸ id) fun k => by cases List.mem_singleton.1 k; exact u
  | unseen d i =>
    simp only [answer, verOf]; split
    · exact ⟨rfl, LInv.after (I.grow (sub _))⟩
    obtain rfl : d = b := not_not.1 ‹_›
    have e := exec_eq (R := R) (held := held) I al fun x m => of_decide_eq_true x0 x m 0 (.head _)
    obtain ⟨e1, e2, e3, e4⟩ := exec_ok (P := P) (S := S) (R := R) (ω := ω) (b := d) (C := C) (σ := σ) i
    split
    · exact ⟨rfl, LInv.after (I.grow (sub _))⟩
    · rename_i y v _
      refine ⟨by rw [e], LInv.after (I.grow (sub _) (by exact e1) (by exact fun _ m => .inl (e3 ▸ m)) fun x k => ?_)⟩
      refine (List.mem_append.1 k).imp_right fun k => ?_
      obtain ⟨m, g, rfl⟩ := List.mem_map.1 k
      obtain ⟨z, g, g'⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 g)
      obtain ⟨y', v', u⟩ := e4 z m g g'
      simp only [v', Option.toList_some, List.flatMap_singleton]
      exact u.mono' (List.subset_append_right ws _)
    · refine ⟨by rw [e]; rfl, LInv.after (LInv.grow (ws := ws) ?_ (sub _) rfl (fun _ => .inl) fun _ => .inl)⟩
      exact List.foldlRecOn (motive := LInv P S ws ω d C) _ _
        (I.grow (fun _ => id) e1 (fun _ m => .inl (e3 ▸ m)) fun _ m => .inl (e2 ▸ m)) fun σ j a _ => ⟨j.1, j.2, j.3, j.4⟩
  | hear s y =>
    exact ⟨rfl, LInv.after (I.grow (sub _) (u := fun _ m => .inl (by
      simpa [answer, Priv.show, Priv.run, scheme] using m)))⟩
  | build k x β =>
    refine ⟨rfl, ?_⟩
    have I' := I.grow (σ' := σ) (sub [])
    simp only [answer]
    cases e : (x b).mapM σ.find; exact I'.after
    simp only [Option.elim]; split; exact I'.after
    simp only [Priv.run, scheme, Prod.map, id]
    split
    swap; exact LInv.after (I'.grow fun _ => id)
    rename_i hc
    refine LInv.after (I'.grow (fun _ => id) (x := fun y m => ?_))
    refine (Multiset.mem_add.1 m).symm.imp_right fun m => ?_
    obtain ⟨Y, g, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, l, rfl⟩ := List.mem_map.1 m
    refine .inr ((List.mem_append.1 g).elim (fun g => ?_) fun g =>
      (I'.box _ ((hc.2.1 Y (List.mem_append_left _ g)).2 j (List.mem_range.1 l)).1).at rfl)
    simp only [List.mem_map, List.mem_filterMap] at g
    obtain ⟨_, ⟨_, ⟨z, g', rfl⟩, k⟩, rfl⟩ := g
    obtain ⟨a, -, f⟩ := rel_mem (mapM_rel e) g'
    cases z <;> cases k
    cases a; cases f
    obtain ⟨_, f, ⟨⟩⟩ := Option.map_eq_some_iff.1 f
    exact (I'.ups _ (List.mem_of_find?_eq_some f)).2 j (List.mem_range.1 l)
  | give a x =>
    obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 (of_decide_eq_true al b)
    have c := c _ rfl
    rw [show ∀ r, (C.after P.E (.give a x) r).L = C.L from fun r => by cases r <;> rfl] at c
    obtain ⟨gw, l, t, d⟩ := I.own
    have m := fun h w' (o : Owns b C gw h w') => o.mono (C' := { C with t := C.t + 1 }) (gw' := Function.update gw C.t w)
      (Nat.le_succ _) List.prefix_rfl List.prefix_rfl fun _ l => Function.update_of_ne l.ne ..
    have o : Owns b { C with t := C.t + 1 } (Function.update gw C.t w) (.given C.t) w :=
      ⟨Nat.lt_succ_self _, Function.update_self ..⟩
    obtain ⟨e1, e2⟩ := take_eq (R := R) (held := held) (x := (a, x)) (I.1.facts hP c) (t.mono' m fun _ => .tail _) (.head _) o
    simp only [answer, e, Option.elim, e1, verOf, Option.toList_none, List.flatMap_nil, List.append_nil, Prod.map, id, true_and]
    cases (σ.take SC ω C (.given C.t) w (a, x)).1
    · exact ⟨I.1, I.2, I.3, _, _, e2, fun y k => m _ _ (d y k)⟩
    · refine ⟨I.1, I.2, I.3, _, _, e2.mono' (fun h _ => by cases h <;> exact id) fun _ => id, fun y k => ?_⟩
      have : Owns b { C with t := C.t + 1 } (Function.update gw C.t w) y.1 y.2.owner := by
        refine (List.mem_append.1 k).elim (fun k => m _ _ (d y k)) fun k => ?_
        rw [e] at k; cases List.mem_singleton.1 k; exact o
      revert this; cases y.1 <;> exact id
  | block B =>
    have c := c _ rfl
    simp only [answer, verOf, Option.toList_none, List.flatMap_nil, List.append_nil, show (LT).valid = (SC).valid from rfl,
      show (LT).has = (SC).has from rfl] at c ⊢
    split
    swap; exact ⟨rfl, I.after⟩
    rename_i hv
    rw [if_pos hv] at c
    obtain ⟨⟨ru, n5⟩, n6, -⟩ := of_decide_eq_true hv
    have pa : fullChain P (C.L ++ [B]) = fullChain P C.L ++ [B] := (List.append_assoc ..).symm
    have mi : Mined P HH ws (fullChain P (C.L ++ [B])) := ⟨ru, n6, fun y k j l => by
      have n2 := (ru.2.2.1 y k).2.1.1
      have := (n5 y k j l).1
      rw [pa] at k this ⊢
      rcases List.mem_append.1 (forms_snoc' _ _ ▸ k) with k | k
      · exact (I.1.3 y k j l).mono (fun _ => id) (forms_lt' k).le le_rfl
      · obtain ⟨Y, -, rfl⟩ := List.mem_map.1 k
        rw [List.take_append_of_le_length n2] at this
        exact ((I.box _ this).at rfl).mono (fun _ => id) le_rfl le_rfl⟩
    obtain ⟨gw, l, t, d⟩ := I.own
    generalize hl : List.filterMap _ _ = ls
    have := fold_eq (f := land LT ω b { C with L := C.L ++ [B] }) (g := land SC ω b { C with L := C.L ++ [B] })
      (J := fun σ' => Taken HH (fullChain P (C.L ++ [B])) (Owns b C gw) (σ.ups.flatMap (fun m => m.2.rest.2 :: m.2.ops) ++
        σ.took.map (·.2.2.2)) σ'.took ∧ σ'.box = σ.box ∧ σ'.ups = σ.ups) ls
      ⟨pa ▸ t.mono (fun _ _ => id) (List.subset_append_right ..), rfl, rfl⟩ fun σ' x k j => by
        obtain ⟨u, -, k⟩ := List.mem_filterMap.1 (hl ▸ k)
        have k : ∀ y ∈ x.2.rest.2 :: x.2.ops, y ∈ σ.ups.flatMap (fun m => m.2.rest.2 :: m.2.ops) ++ σ.took.map (·.2.2.2) :=
          fun y m => List.mem_append_left _ (List.mem_flatMap.2 ⟨x, List.mem_of_find?_eq_some k, m⟩)
        have tk := fun {σ h w x} => take_eq (R := R) (held := held) (C := { C with L := C.L ++ [B] }) (σ := σ)
          (Q := Owns b C gw) (h := h) (w := w) (x := x) (mi.facts hP c)
        simp only [land]
        cases e : C.pays.lookup x.1.u; exact ⟨rfl, j⟩
        obtain ⟨e1, e2⟩ := tk (h := .rest x.1.u) j.1 (k _ (.head _)) ⟨_, e, rfl⟩
        simp only [Option.elim, e1]
        refine fold_eq (J := fun σ' => Taken _ _ _ _ σ'.took ∧ σ'.box = σ.box ∧ σ'.ups = σ.ups) _ ⟨e2, j.2⟩ fun σ2 o m j => ?_
        have m := List.of_mem_zip (List.mem_filter.1 m).1
        cases f : (C.K b).adr.lookup o.1.2.2.1; exact ⟨rfl, j⟩
        cases σ2.res o.1.2.2.1; exact ⟨rfl, j⟩
        obtain ⟨e1, e2⟩ := tk (h := .slot x.1.u o.1.1) (x := (‹_›, o.2)) j.1 (k _ (.tail _ m.2)) ⟨_, _, e, m.1, rfl, f⟩
        exact ⟨congrArg Prod.snd e1, e2, j.2⟩
    obtain ⟨e1, e2, e3, e4⟩ := this
    have m := fun h w' (o : Owns b C gw h w') => o.mono (C' := C.after P.E (.block B) (.joined (ls.map fun x => (x.1.u, x.1.f))))
      (Nat.le_succ _) List.prefix_rfl List.prefix_rfl fun _ _ => rfl
    refine ⟨by rw [e1], mi, e3 ▸ fun x k => pa ▸ (I.box x k).mono fun _ => id, e4 ▸ fun x k => pa ▸ (I.ups x k).mono fun _ => id,
      gw, _, e2.mono' m fun _ => id, List.forall_mem_append.2 ⟨fun y k => m _ _ (d y k), fun y k => ?_⟩⟩
    simp only [List.mem_flatMap, Side.made, List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff, Option.mem_toList] at k
    obtain ⟨x, -, p, e, rfl | ⟨o, k, w, f, rfl⟩⟩ := k
    exacts [⟨p, e, rfl⟩, ⟨p, o, e, (List.mem_filter.1 k).1, rfl, f⟩]
end PrivacyGame.Recursive
