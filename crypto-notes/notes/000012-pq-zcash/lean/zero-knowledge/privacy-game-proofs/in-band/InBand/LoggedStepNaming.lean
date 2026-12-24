import InBand.LoggedInvariant
/-! Running an instruction; naming; showing -/
namespace PrivacyGame.Logged
open PrunedLedger Hide
open Recursive (stop need needAll got)
set_option synthInstance.maxSize 4000
variable {U E N : Nat} {P : Par} {ω : K Tag Nat → Nat} {n : T → T} {C : Pub (sig U)} {a : Aux}
  {W : List (Loc U × Nat)} {σ : Hid (Hon U) (Id U)} {t : Bool → Bool}
local notation "G" => sig U
theorem Inv.congr {C'} (I : Inv P E C a W σ) (b : C'.pays = C.pays) (c : (C'.K σ.s).adr = (C.K σ.s).adr)
    (d : (C'.K σ.s).notes = (C.K σ.s).notes) (e : (C'.K σ.s).pays = (C.K σ.s).pays) (f : C.t ≤ C'.t) (g : C'.L = C.L)
    (h : C'.landed = C.landed) : Inv P E C' a W σ := by
  have ad : adrs (C'.K σ.s) = adrs (C.K σ.s) := by funext w; simp only [adrs, c]
  have l := I.link
  refine ⟨⟨b ▸ l.keys, b ▸ l.len, fun i u p x => l.ent i u p (by unfold Hist.At at x ⊢; rwa [← b]), fun u p x => ?_, e ▸ l.pk,
    fun x m => (l.z x m).imp_left (·.trans_le f)⟩, b ▸ I.nts, d ▸ I.dom, ad ▸ I.adr, by simpa only [Coin, ad] using I.src,
    b ▸ I.val, I.box, g ▸ h ▸ I.chain, by rw [b, h, seenW, c]; exact I.more⟩
  refine (l.pend u p (e ▸ x)).imp (fun y z => y ?_) fun y z x =>
    (y z x).mono id (by simp only [Side.rest, d]) (c ▸ id)
  simpa only [Planned, Owns, Caps, capOf, Book.owners, Side.rest, d] using z
theorem DetOf.needAll {α} {f : α → M Bool} {l b} (h : ∀ a ∈ l, Det n (f a) true) : Det n (needAll b f l) () :=
  (Det.each (fun _ => true) l h).bind (by
    simp only [need, List.all_map, Function.comp_def, id, List.all_eq_true, implies_true, if_true]; exact .pure rfl)
theorem mem_two {α} {l : List α} {x} (m : x ∈ l) : ∃ g < (l.length + 1) / 2, x ∈ (l.drop (2 * g)).take 2 := by
  obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 m
  have := lt_of e
  exact ⟨j / 2, by omega, List.mem_of_getElem? (i := j % 2) (by
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, ← e]; congr 1; omega)⟩
theorem mem_group {Y : Bun} (f : Y.Form) {v} (m : v ∈ Y.words) : ∃ g < (Y.N + 1) / 2, v ∈ Y.group g := by
  simp only [Bun.words, Bun.group, List.mem_append, List.mem_flatten] at m ⊢
  rcases m with (m | m) | ⟨l, m, c⟩
  · obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 m
    exact ⟨j, f.2.1 ▸ lt_of e, .inl (.inl (List.mem_of_getElem? (i := 0) (by simpa using e)))⟩
  · obtain ⟨g, c, d⟩ := mem_two m; exact ⟨g, f.2.2.1 ▸ c, .inl (.inr d)⟩
  · obtain ⟨g, c', d⟩ := mem_two m; exact ⟨g, f.2.2.2 ▸ c', .inr ⟨l, d, c⟩⟩
theorem word_key {p : Side G} {y wd v} (m : v ∈ (bunOf P p y wd).words) : ∃ κ ∈ keysOf P (sizeOf P p) y.r, wd κ = v := by
  simp only [Bun.words, bunOf, bun, List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons] at m
  rcases m with (⟨g, m, rfl⟩ | rfl | ⟨g, m, rfl⟩) | ⟨_, ⟨q, m, rfl⟩, c⟩
  · exact ⟨_, by simpa [keysOf] using m, rfl⟩
  · exact ⟨_, .head _, rfl⟩
  · exact ⟨_, by simpa [keysOf] using m, rfl⟩
  · obtain ⟨x, c', rfl⟩ := List.mem_map.1 c; exact ⟨_, by simpa [keysOf, c'] using m, rfl⟩
theorem Inv.shown (I : Inv P E C a W σ) {Y v} (g : Proved a.B Y) (m : v ∈ Y.words) (o : v ∉ σ.ans) : ∃ y, (y, Y) ∈ a.ups :=
  let ⟨j, c, d⟩ := mem_group g.1 m
  let ⟨r, e, f⟩ := (I.box _ (g.2 j c)).resolve_right fun s => o (s d); ⟨r.1, (show r.2 = Y from f) ▸ e⟩
theorem PubOk.key (k : PubOk P E C a W) {y Y v} (u : (y, Y) ∈ a.ups) (m : v ∈ Y.words) :
    Y.r = y.r ∧ ∃ i p κ, C.toHist.At i y.u p ∧ (.key i p y κ, v) ∈ W := by
  obtain ⟨i, p, wd, f, e, l⟩ := k.ups _ u
  obtain rfl : Y = bunOf P (p false) y wd := e
  obtain ⟨κ, x, rfl⟩ := word_key m; exact ⟨rfl, i, p, κ, f, l κ x⟩
theorem Inv.onchain (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {x v} (c : Cl n x) (e : n (tm x) = .w v)
    (m : ∃ Y ∈ C.L.flatten, v ∈ Y.words) : ∃ i p y κ z, y.u ∈ C.landed ∧ (.key i p y κ, v) ∈ W ∧
      Int σ.h ((Loc.key i p y κ).sym E σ.s σ.π) z ∧ Eqv n x z := by
  have X := I.ctx F
  obtain ⟨na, z, d, q⟩ := X.entry c e
  obtain ⟨Y, b, g⟩ := m
  obtain ⟨y, u, l⟩ := (I.chain Y b v g).resolve_left na
  obtain ⟨-, i, p, κ, -, m⟩ := k.key u g
  obtain ⟨-, z', j, d'⟩ := I.val _ m
  exact ⟨i, p, y, κ, z, l, m, X.uniq d' d ▸ j, q⟩
theorem filed_mem {L : Led} {x} (m : x ∈ filed P L) : ∃ Y ∈ L.flatten, x.2 ∈ Y.words := by
  simp only [filed, files, dated, List.mem_flatMap, List.mem_filter] at m
  obtain ⟨b, h1, ⟨Y, h2, l, h3, h4⟩, -⟩ := m
  exact ⟨Y, List.mem_flatten.2 ⟨_, List.fst_mem_of_mem_zipIdx h1, h2⟩,
    List.mem_append_right _ (List.mem_flatten.2 ⟨l, h3, (List.of_mem_zip h4).2⟩)⟩
theorem Inv.free (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {p e b} (o : Ent0 P σ.h (C.K σ.s) p e)
    (w : ∀ x ∈ p.ins, x ∉ (C.K σ.s).spent) : Det n (freeT P b C.L e) () := by
  refine DetOf.needAll fun x m => (Det.eqT _ _).bind (.pure ?_)
  have m := List.mem_product.1 (show (x.1, x.2) ∈ _ from m)
  obtain ⟨j, g⟩ := List.mem_iff_getElem?.1 m.1
  obtain ⟨z, c, y, d, e1, e2⟩ := (f2_get o.ins).2 g
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, (I.ctx F).w]
  intro f
  obtain ⟨i, p', y', κ, z', l, w', j, q⟩ := I.onchain k F (x := .nf e.a x.1 x.2.1) trivial f.symm (filed_mem m.2)
  have := I.inj k F (.nf d) j (e1 ▸ e2 ▸ q)
  cases κ <;> simp only [Loc.sym, reduceCtorEq, Pos.label, Sym.lab.injEq, Prod.mk.injEq] at this
  obtain ⟨p'', r1, r2⟩ := k.spent _ l
  cases r1.symm.trans (k.ok _ w').2.1.1
  generalize slotAt σ.π (2 * i) _ = j' at this
  cases g' : (p' σ.s).ins[j']? <;> simp [g'] at this
  exact w z (List.mem_of_getElem? c) (r2 _ (this.1 ▸ List.mem_of_getElem? g'))
theorem Inv.look (I : Inv P E C a W σ) {x r} (e : (C.K σ.s).notes.lookup x = some r) :
    ∃ y, σ.h.notes.lookup x = some y ∧ y.a = r.owner := by
  have := congrArg (List.lookup x) I.dom
  rwa [look_map NT.a, look_map Rec.owner, e, Option.map_some, Option.map_eq_some_iff] at this
theorem f2_look {h : Hon U} {b} : ∀ l : List Hd, (∀ x ∈ l, ∃ y, h.notes.lookup x = some y ∧ y.a = b) →
    List.Forall₂ (fun x y => ∃ z, h.notes.lookup x = some z ∧ z.a = b ∧ z.x = y) l
      (l.filterMap fun x => (h.notes.lookup x).map (·.x))
  | [], _ => .nil
  | x :: l, g => by
    obtain ⟨y, e, rfl⟩ := g x (.head _)
    simp only [List.filterMap_cons, e, Option.map_some]
    exact .cons ⟨y, e, rfl, rfl⟩ (f2_look l fun z m => g z (.tail _ m))
theorem adrs_add (K : Book G) (t b w w') : adrs (K.add t b (.addr w)) w' = adrs K w' ++ if w = w' then [b] else [] := by
  simp only [adrs, Book.add, List.filter_append, List.map_append]; split <;> simp [*]
theorem look_ne {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x y z} (c : x ≠ y) :
    (l ++ [(y, z)]).lookup x = l.lookup x := by
  have : (x == y) = false := by simpa using c
  simp [List.lookup_append, List.lookup, this]
theorem look_nd {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {x} (d : (l.map (·.1)).Nodup) (m : x ∈ l) :
    l.lookup x.1 = some x.2 := by
  obtain ⟨y, e⟩ := look_some (List.mem_map_of_mem (f := (·.1)) m)
  rw [e, List.inj_on_of_nodup_map d m (look_mem e) rfl]
abbrev allShown : List Nat := [0, 1, 2, 3, 4, 5, 7, 8, 9]
theorem seen_add (K : Book G) (t b w) : seenW (K.add t b (.addr w)) = seenW K ++ if b.isLeft then [w] else [] := by
  simp only [seenW, Book.add, List.filter_append, List.map_append]; cases b <;> rfl
theorem Inv.addr (I : Inv P E C a W σ) {w b D ks f} (d : σ.D ⊆ D) (d' : ∀ z ∈ D, z ∈ σ.D ∨
      z.1 = .pk w ((adrs (C.K σ.s) w).length + 1) ∨ z.1 = .sel w ((adrs (C.K σ.s) w).length + 1) ∨ ∃ i, z.1 = .ek w i)
    (e : ∀ v, b = .inl v → (.pk w ((adrs (C.K σ.s) w).length + 1), v.1) ∈ D)
    (mo : ∀ w' i e, (.ek w' i, e) ∈ D ↔ (w', i, e) ∈ (seenW (C.K σ.s) ++ if b.isLeft then [w] else []).zip ks) :
    Inv P E { C with K := fun d => (C.K d).add C.t b (.addr w) } { a with ks := ks } W
      { σ with D := D, h := { σ.h with ks := f } } := by
  have l := I.link
  have gr : Grow σ.h { σ.h with ks := f } := ⟨id, id⟩
  refine ⟨⟨l.keys, l.len, l.ent, fun u p x => (l.pend u p (by simpa [Book.add] using x)).imp_right fun y z x =>
    (y z x).mono id rfl look_app, fun u x => l.pk u (by rw [← x]; simp only [Book.add, List.append_nil]), l.z⟩,
    fun y m => (I.nts y m).mono gr id (fun _ => id) d fun _ => id, I.dom, fun w' i v g => ?_, fun z m => ?_,
    fun l b => (I.val l b).imp (.mono gr id d) (.imp fun _ b => ⟨b.1.mono gr, d b.2⟩), I.box, I.chain, I.more.tab,
    seen_add .. ▸ mo, fun u a => let ⟨e, q, a, b, c⟩ := I.more.lnd u a; ⟨e, q, a, b, fun q l j x y =>
      let ⟨y, a, b, c, k, f⟩ := c q l j x y; ⟨y, a, b, c, k, f.imp_right (.imp fun _ f => ⟨f.1, d f.2⟩)⟩⟩⟩
  · dsimp only at g; rw [adrs_add] at g; split at g
    · rcases app_cases g with g | ⟨rfl, rfl⟩
      · exact d (I.adr _ _ _ g)
      · subst w'; exact e v rfl
    · exact d (I.adr _ _ _ (by simpa using g))
  · rcases d' z m with m | m
    · exact (I.src z m).imp (.imp_right fun ⟨w', j, x, y⟩ => ⟨w', j, x, y.trans (by dsimp only; rw [adrs_add]; simp)⟩)
        fun ⟨l, b, c⟩ => ⟨l, b, c.mono gr⟩
    · exact .inl (.inr ⟨_, _, m, by dsimp only; rw [adrs_add]; simp⟩)
theorem Inv.exec (I : Inv P E C a W σ) (k : PubOk P E C a W) (F : σ.Fix ω tm n) {i b}
    (o : (C.K σ.s).ok P.M C.L.length i) : ∃ h, Det n (execT P σ.s b C σ.h i) h ∧
    (i.ver 0 = none → h = σ.h) ∧
    Inv P E { C with t := C.t + 1, K := fun d => (C.K d).add C.t (.inr C.t) i } a W { σ with h := h } := by
  cases i with
  | addr w =>
    refine ⟨σ.h, Det.bind (DetOf.needAll fun j m => ?_) (.pure rfl), fun _ => rfl,
      (I.addr (w := w) (b := .inr C.t) (fun _ => id) (fun _ => .inl) nofun (by simpa using I.more.eks)).congr rfl rfl rfl rfl (Nat.le_succ _) rfl rfl⟩
    refine (Det.eqT _ _).bind (.pure ?_)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun e => by have := ((I.ctx F).eqv (x := .pk ..) (y := .pk ..) trivial trivial e).2; simp at m; omega
  | redo u r f =>
    simp only [Book.ok, decide_eq_true_eq] at o
    obtain ⟨p, c, w, -⟩ := o
    refine ⟨σ.h, ?_, nofun, I.congr rfl (by simp [Book.add]) rfl (by simp [Book.add]) (Nat.le_succ _) rfl rfl⟩
    simp only [execT]
    cases d : σ.h.pend.lookup u; exact .pure rfl
    exact (I.free k F ((I.link.pend u p c).2 _ d) fun x m => (w.2.2 x m).1).bind (.pure rfl)
  | pay u p r f =>
    simp only [Book.ok, decide_eq_true_eq, Option.isNone_iff_eq_none] at o
    obtain ⟨c, hon, w, -⟩ := o
    have l := I.link
    have I' := I.congr (C' := { C with K := fun d => { C.K d with adr := (C.K d).adr ++ [] } }) rfl (by simp) rfl rfl le_rfl rfl rfl
    have pk : ∀ u', ((C.K σ.s).pays ++ [(u, p)]).lookup u' = none → u' ≠ u ∧ σ.h.pend.lookup u' = none := fun u' x => by
      simp only [List.lookup_append, Option.or_eq_none_iff] at x; exact ⟨by simpa using look_none.1 x.2, l.pk _ x.1⟩
    simp only [execT]
    split
    swap
    · refine ⟨σ.h, .pure rfl, nofun, ⟨l.keys, l.len, l.ent, fun u' p' x => ?_, fun u' x => (pk u' x).2,
        fun x m => (l.z x m).imp_left Nat.lt_succ_of_lt⟩, I.nts, I.dom, I'.adr, I'.src, I.val, I.box, I.chain, I'.more⟩
      rcases look_cases x with x | ⟨-, x⟩
      · exact (l.pend u' p' x).imp_right fun y z x => (y z x).mono id rfl look_app
      · obtain ⟨rfl, rfl⟩ := look_one x; exact ⟨fun y => absurd y ‹_›, by rw [l.pk _ c]; nofun⟩
    have ow := And.left ‹Planned P _ p›
    have g : Ent0 P σ.h (C.K σ.s) p (entry P σ.s C σ.h p r) := ⟨f2_look _ fun x m => by
      obtain ⟨-, z, d, -⟩ := w.2.2 x m
      exact (I.look d).imp fun _ y => ⟨y.1, y.2.trans (ow _ (List.mem_filterMap.2 ⟨x, m, by rw [show _ = _ from d]; rfl⟩))⟩,
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun o m => ⟨fun v e => by simp only [e]; rfl, fun x e => by
        obtain ⟨w, d⟩ := Option.isSome_iff_exists.1 (hon o m (Bool.of_not_eq_false fun c => by
          obtain ⟨_, c, -⟩ := (out_name (u := 0) m).2.2 c; cases e.symm.trans c))
        rw [e] at d; exact ⟨w, _, d, by simp only [e, adrT, Sum.elim_inr, d]; rfl⟩⟩), rfl, rfl⟩
    have gr : Grow σ.h { σ.h with pend := σ.h.pend ++ [(u, entry P σ.s C σ.h p r)] } := ⟨id, id⟩
    refine ⟨_, (I.free k F g fun x m => (w.2.2 x m).1).bind (.pure rfl), nofun, ⟨l.keys, l.len, fun i u p x =>
      (l.ent i u p x).imp_right (.imp fun _ y => ⟨look_app y.1, y.2⟩), fun u' p' x => ?_,
      fun u' x => (look_ne (pk u' x).1).trans (pk u' x).2, fun x m => ?_⟩, I.nts, I.dom, I'.adr, fun z m => (I'.src z m).imp_right fun ⟨l, b, c⟩ => ⟨l, b, c.mono gr⟩,
      fun l m => (I.val l m).imp_right (.imp fun _ c => ⟨c.1.mono gr, c.2⟩), I.box, I.chain,
      I'.more.mono gr (fun _ => id) id (fun _ => id) (fun _ _ _ => id) fun _ => id⟩
    · rcases look_cases x with x | ⟨-, x⟩
      · dsimp only; rw [look_ne fun e => by rw [e, c] at x; cases x]
        exact (l.pend u' p' x).imp_right fun y z x => (y z x).mono id rfl look_app
      · obtain ⟨rfl, rfl⟩ := look_one x
        dsimp only; rw [look_new (l.pk _ c)]
        exact ⟨fun _ => rfl, fun _ e => by cases e; exact g.mono id rfl look_app⟩
    · simp only [List.mem_append, List.mem_singleton] at m ⊢
      rcases m with m | rfl
      · have := (l.z x m).1
        exact ⟨by omega, fun y m' e => m'.elim (fun m' => (l.z x m).2 y m' e) fun m' => by subst m'; exact absurd e this.ne⟩
      · exact ⟨Nat.lt_succ_self _, fun y m' e => m'.elim (fun m' => absurd e (l.z y m').1.ne') fun m' => m' ▸ rfl⟩
  | _ => exact ⟨σ.h, .pure rfl, fun _ => rfl, I.congr rfl (by simp [Book.add]) rfl (by simp [Book.add]) (Nat.le_succ _) rfl rfl⟩
theorem PubOk.add (k : PubOk P E C a W) (hP : P.Ok) {C' : Pub G} {ks} (b : C'.toHist = C.toHist) (c : C'.landed = C.landed)
    (ad : ∀ d, (C.K d).adr <+: (C'.K d).adr ∧ (seenW (C'.K d)).length = ks.length)
    (g : ∀ d, ∃ r i, (i.ver 0 ≠ none → (C.K d).ok P.M C.L.length i ∧ i.room) ∧ (C'.K d).notes = (C.K d).notes ∧
      (C'.K d).spent = (C.K d).spent ∧ (C'.K d).pays = ((C.K d).add C.t r i).pays ∧
      (C'.K d).vers = ((C.K d).add C.t r i).vers) : PubOk P E C' { a with ks := ks } W := by
  choose r i o e1 e2 e3 e4 using g
  have sm : ∀ d x, ((C.K d).adr.lookup x).isSome → ((C'.K d).adr.lookup x).isSome := fun d x m => by
    obtain ⟨y, m⟩ := Option.isSome_iff_exists.1 m; obtain ⟨l, e⟩ := (ad d).1; rw [← e, look_app m]; rfl
  refine ⟨by rw [hist, b]; exact k.adm, b ▸ fun x m d => (k.pays x m d).imp_left fun y => e3 d ▸ look_app y, fun d => ?_, fun d => ?_,
    b ▸ c ▸ fun u m => (k.spent u m).imp fun _ y => ⟨y.1, fun d => e2 d ▸ y.2 d⟩,
    ⟨k.gn.1, fun d => ⟨fun y m => sm d _ ((k.gn.2 d).1 y m), (ad d).2⟩⟩, b ▸ k.ups,
    by rw [hist, b]; exact k.ok, b ▸ fun y m => (k.tr y m).imp_right fun g d => by
      rw [e4]; exact List.map_subset _ (List.subset_append_left ..) (g d)⟩
  · rw [e3, e1]; refine List.forall_mem_append.2 ⟨fun x m => (k.bk d x m).imp_right (.imp_right fun g o m c =>
      sm d _ (g o m c)), fun x m => ?_⟩
    have o := o d
    cases e : i d <;> simp only [e, List.not_mem_nil, List.mem_singleton] at m o
    subst m
    obtain ⟨-, hon, w, -⟩ := of_decide_eq_true (o nofun).1
    exact ⟨⟨w.2.1, (hP _ _ _ (of_decide_eq_true (o nofun).2).2).2⟩, fun y m => Option.isSome_iff_exists.2
      ((w.2.2 y m).2.imp fun _ => And.left), fun o m c => sm d _ (hon o m c)⟩
  · simp only [e3, e4, Side.rest, e1]
    refine List.forall_mem_append.2 ⟨fun y m => (k.vers d y m).imp fun _ z => ⟨look_app z.1, z.2⟩, fun y m => ?_⟩
    have o := o d
    cases e : i d <;> simp only [e, Ins.ver, Option.toList, List.not_mem_nil, List.mem_singleton, Book.ok,
      decide_eq_true_eq, Option.isNone_iff_eq_none] at m o <;> subst m
    · exact ⟨_, look_new (o nofun).1.1, (o nofun).1.2.2.2.2.1⟩
    · exact (o nofun).1.imp fun _ z => ⟨look_app z.1, z.2.2.2.1⟩
theorem sim_name {𝓑} {K : Bool → Hon U → Play Tag} : ∀ (l : List (Nat × Pay G)) {C : Pub G}, (∀ z ∈ W, z.1.Ok P (hist C a)) →
    (l.map (·.1)).Nodup →
    (∀ x ∈ l, C.pays.lookup x.1 = none ∧ ∀ d, (C.K d).pays.lookup x.1 = some (x.2 d) ∧ Planned P (C.K d) (x.2 d)) →
    Sim N ω tm (sh P (C.pays ++ l)) 𝓑 K (Inv P E { C with pays := C.pays ++ l } a W) →
    Sim N ω tm (sh P C.pays) 𝓑 (fun s h => nameT P (t s) l h (K s)) (Inv P E C a W)
  | [], C, _, _, _, h => by rw [List.append_nil] at h; exact h
  | x :: l, C, ok, nd, g, h => by
    obtain ⟨fr, lk⟩ := g x (.head _)
    have le : C.toHist.Le { C.toHist with pays := C.pays ++ [x] } := ⟨List.prefix_append .., fun _ => id, fun _ => id⟩
    have ih := sim_name l (C := { C with pays := C.pays ++ [x] }) (fun z m => (ok z m).mono (by exact ⟨le.1, fun _ => id, le.3⟩))
      (List.nodup_cons.1 nd).2 (fun y m => ⟨by
        have : y.1 ≠ x.1 := fun e => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨y, m, e⟩)
        simp [List.lookup_append, (g y (.tail _ m)).1, this], (g y (.tail _ m)).2⟩) (by simpa using h)
    rw [show sh P (C.pays ++ [x]) = sh P C.pays ++ [(sz P x.2, fun _ => 0)] ++ [(sz P x.2 - 1, fun _ => 0)] by simp [sh]] at ih
    let en := fun h : Hon U => (h.pend.lookup x.1).getD (entry P false C h (x.2 false) 0)
    have he : ∀ σ, Inv P E C a W σ → σ.h.pend.lookup x.1 = some (en σ.h) ∧ σ.h.plans.lookup x.1 = none := fun σ I => by
      obtain ⟨e, b⟩ := Option.isSome_iff_exists.1 ((I.link.pend _ _ (lk σ.s).1).1 (lk σ.s).2)
      exact ⟨by simp [en, b], look_none.2 (I.link.keys ▸ look_none.1 fr)⟩
    have sec : ∀ σ, Inv P E C a W σ → ∀ D n r j, r ≤ 1 → Hid.Fix ω tm { σ with D := D ++ σ.D } n →
        (∀ z ∈ D, ∃ r' j', z.1 = .co (en σ.h).t r' j' ∧ r' ≤ 1 ∧ (r', j') ≠ (r, j)) →
        Hide.Sec n (tm (U := U) (.co (en σ.h).t r j)) := fun σ I D n r j hr F g => by
      have old : ∀ t r j v, (Id.co t r j, v) ∈ σ.D → (r ≠ 2 ∧ r ≠ 5) ∧ (r ≤ 1 → t ≠ (en σ.h).t) := fun t r j v m => by
        rcases I.src _ m with (⟨u, e, r, _, b, l, c⟩ | ⟨_, _, e, -⟩) | ⟨l, -, g⟩
        · cases c; refine ⟨by omega, fun _ c => ?_⟩
          obtain ⟨e', m', d⟩ := I.link.of b
          cases (I.link.z _ m').2 _ (look_mem (he σ I).1) (d ▸ c); cases b.symm.trans (he σ I).2
        · simp at e
        · generalize l.sym E _ _ = b at g; generalize hx : (Id.co t r j, v).1 = x at g
          cases g <;> cases hx <;> simp
      refine Ctx.co ⟨F, fun t r j v m => (List.mem_append.1 m).elim (fun m => ?_) fun m => (old _ _ _ _ m).1⟩
        fun v m => (List.mem_append.1 m).elim (fun m => ?_) fun m => (old _ _ _ _ m).2 hr rfl
      · obtain ⟨_, _, e, c, -⟩ := g _ m; cases e; omega
      · obtain ⟨_, _, e, -, c⟩ := g _ m; cases e; exact c rfl
    let ci := fun h : Hon U => (h.plans.getLast?.map (·.2.e.ci)).getD []
    refine Sim.mono (Sim.plan (x := fun _ h j => .co (en h).t 0 j)
      (upd := fun _ h c => { h with plans := h.plans ++ [(x.1, (en h).ord c [])] })
      (I' := fun σ' => ∃ σ c, Inv P E C a W σ ∧ c.length = sz P x.2 ∧ σ' = ⟨σ.s, σ.π ++ [c],
        { σ.h with plans := σ.h.plans ++ [(x.1, (en σ.h).ord c [])] }, ext (.co (en σ.h).t 0) c ++ σ.D, σ.ans⟩)
      (fun σ c n I _ F => sec σ I _ n 0 _ (by omega) F fun z m => ?_) (fun σ c I l => ⟨σ, c, I, l, rfl⟩)
      (Sim.plan (x := fun _ h j => .co (en h).t 1 j)
        (upd := fun _ h c => { h with plans := h.plans.dropLast ++ [(x.1, (en h).ord (ci h) c)] }) ?_ ?_ ih))
      fun σ n I F => ⟨I, fun b u g => ?_⟩
    · obtain ⟨j, lt, e⟩ := mem_ext m; exact ⟨0, j, e, by omega, by simp; omega⟩
    · rintro _ c n ⟨σ, c0, I, -, rfl⟩ _ F
      refine sec σ I (ext (.co (en σ.h).t 1) c ++ ext (.co (en σ.h).t 0) c0) n 1 _ le_rfl
        (by rw [List.append_assoc]; exact F) fun z m => (List.mem_append.1 m).elim (fun m => ?_) fun m => ?_ <;>
        obtain ⟨j, lt, e⟩ := mem_ext m
      exacts [⟨1, j, e, by omega, by simp; omega⟩, ⟨0, j, e, by omega, by simp⟩]
    · rintro _ c ⟨σ, c0, I, l0, rfl⟩ lc
      simp only [ci, List.dropLast_concat, List.getLast?_concat, Option.map_some, Option.getD_some, List.append_assoc]
      change Inv P E _ a W ⟨σ.s, σ.π ++ [c0, c], { σ.h with plans := σ.h.plans ++ [(x.1, (en σ.h).ord c0 c)] },
        ext (.co (en σ.h).t 1) c ++ (ext (.co (en σ.h).t 0) c0 ++ σ.D), σ.ans⟩
      have l := I.link
      have gr : Grow σ.h { σ.h with plans := σ.h.plans ++ [(x.1, (en σ.h).ord c0 c)] } := ⟨look_app, id⟩
      have s1 : σ.D ⊆ ext (.co (en σ.h).t 1) c ++ (ext (.co (en σ.h).t 0) c0 ++ σ.D) := fun _ m => by simp [m]
      have sy : ∀ z ∈ W, z.1.sym E σ.s (σ.π ++ [c0, c]) = z.1.sym E σ.s σ.π := fun z m => sym_app (ok z m) l.len _
      have nw := look_new (y := (en σ.h).ord c0 c) (he σ I).2
      refine ⟨⟨by simp [l.keys], by simp [l.len]; omega, fun i u p b => ?_, fun u p b => (l.pend u p b).imp_right fun y z x =>
        (y z x).mono id rfl id, l.pk, l.z⟩, fun y m => (I.nts y m).mono gr look_app (fun _ => id) s1 fun _ => id,
        I.dom, fun w i v e => s1 (I.adr w i v e), List.forall_mem_append.2 ⟨fun z m => ?_, List.forall_mem_append.2
          ⟨fun z m => ?_, fun z m => (I.src z m).imp (.imp_left fun ⟨u, e, r, j, b, c⟩ => ⟨u, e, r, j, look_app b, c⟩)
            fun ⟨y, b, c⟩ => ⟨y, b, sy _ b ▸ c.mono gr⟩⟩⟩,
        fun y m => (I.val y m).imp (.mono gr look_app s1) (.imp fun _ g => ⟨sy _ m ▸ g.1.mono gr, s1 g.2⟩), I.box, I.chain,
        I.more.mono gr (fun _ => id) look_app s1 (fun _ _ _ m => (List.mem_append.1 m).elim (fun m => nomatch (mem_ext m).choose_spec.2)
          fun m => (List.mem_append.1 m).resolve_left fun m => nomatch (mem_ext m).choose_spec.2) fun _ => id⟩
      · rcases look_cases b.1 with d | ⟨-, d⟩
        · have o : C.toHist.At _ u p := ⟨d, rfl⟩
          cases b.2.trans (o.mono le).2.symm
          have := lt_of o.get
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [l.len]; omega), List.getElem?_append_left (by rw [l.len]; omega)]
          exact (l.ent _ u p o).imp_right (.imp fun _ y => ⟨y.1, look_app y.2⟩)
        · obtain ⟨rfl, rfl⟩ := look_one d
          have : i = C.pays.length := by
            rw [b.2]; simp [List.idxOf_append_of_notMem (look_none.1 fr)]
          subst this
          simp only [← l.len, List.getD, List.getElem?_append_right, Nat.le_refl, Nat.sub_self, Nat.le_add_right,
            Nat.add_sub_cancel_left]
          exact ⟨⟨l0, lc⟩, _, (he σ I).1, nw⟩
      · obtain ⟨j, -, e⟩ := mem_ext m; exact .inl (.inl ⟨_, _, 1, j, nw, le_rfl, e⟩)
      · obtain ⟨j, -, e⟩ := mem_ext m; exact .inl (.inl ⟨_, _, 0, j, nw, by omega, e⟩)
    · simp only [ci, List.dropLast_concat, List.getLast?_concat, Option.map_some, Option.getD_some] at g
      simp only [nameT, (he σ I).1]; exact g
end PrivacyGame.Logged
