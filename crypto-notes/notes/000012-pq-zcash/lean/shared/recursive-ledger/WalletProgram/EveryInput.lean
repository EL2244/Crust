import WalletProgram.ProgramStep
/-! Every input; all lives of all copies. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {E : Env} {T : E.I → Option (Ch E.sys)} {X : E.Pv} {c : Ctx E} {s : State E} {U U' : List E.I} {i : In E} (tr : Truth (S := E.sys) T)
theorem shut_id (l : List E.Q) : (l.map shut).map (·.id) = l.map (·.id) := by rw [map_map]; exact map_congr_left fun q _ => by simp only [Function.comp, shut]; split <;> rfl
theorem shut_st (l : List E.Q) : (l.map shut).map (·.st) = l.map (·.st) := by rw [map_map]; exact map_congr_left fun q _ => by simp only [Function.comp, shut]; split <;> rfl
theorem shut_fine {k} {q : E.Q} (h : X.fine k q.id q.sigs) : X.fine k (shut q).id (shut q).sigs := by
  unfold shut; split; exact X.nil h; exact h
theorem sync_ok {g k} : Spec T X c g U (s.sync k) := trivial
theorem keys_step {s0 : State E} (j : Inv T X s U) {k o} (n : E.n ≠ 1 → ∃ r ∈ s.en.file, k = E.keysR r ∧ min E.n (E.t r) ≤ s.en.seen.length) (n1 : E.n = 1 → ∃ l, E.keys1 l = some k ∧ l.length = E.accts ∧ ∀ d ∈ l, X.card 0 d) (ky : s.core = none → X.key k) (p : Step T X c s0 U i (s, []) U) (b : s0.core = s.core) (bl : s0.load = s.load ∧ s.synced = s0.synced)
    (h : ∀ x ∈ o, ∀ t U', t.en = s.en → t.core.isSome = true → Top T c s0 U i t U' x) : ∃ U', Step T X c s0 U i ((keys s k).1, o ++ (keys s k).2) U' := by
  unfold keys; split; exact ⟨U, p.inv, fun x u => .inr (h x (by simpa using u) _ _ rfl ‹_›), p.word.imp_right (.imp_right fun ⟨q, a, b, d⟩ => ⟨q, a, b.imp_right nofun, d⟩), p.keeps, fun a y u => (p.news a y u).imp_right nofun, p.key, p.boot, p.file⟩
  rename_i z; have z : s.core = none := by simpa using z
  have z0 := b.trans z; have e := j.sig.en; have ld := j.sig.load k (ky z)
  refine ⟨[], ⟨⟨?_, ?_, nofun, e.ros, e.nd, e.seen, e.fit, fun a _ u => by cases u; exact n a, e.booted, e.crd, fun a _ u => by cases u; exact n1 a⟩, fun _ u => ?_, fun q u => ⟨⟨mem_map_of_mem u, mem_map_of_mem u⟩, fun _ v => ?_⟩, fun x u => ?_⟩,
    fun x u => (mem_append.1 u).symm.imp (fun u => by cases mem_singleton.1 u; trivial) fun u => h x u _ _ rfl rfl, .inr (.inl ⟨.inl z0, rfl⟩), (absurd z0 ·), (absurd z0 ·), by simp [State.sig, z0], fun _ _ u => by cases u; rw [bl.1]; exact ⟨rfl, rfl, rfl, bl.2, ky z⟩, p.file⟩
  · simp only [State.sig, shut_id] at ld ⊢; cases d : s.load k; exact nofun; exact (ld _ d).2.1
  · simp only [State.sig, shut_st] at ld ⊢; cases d : s.load k; exact nofun; exact (ld _ d).2.2.1
  · cases u; simp only [State.sig] at ld; cases d : s.load k; exact .empty (S := E.sys) k; exact (ld _ d).1
  · cases v; obtain ⟨y, u', rfl⟩ := mem_map.1 u; simp only [State.sig] at ld; cases d : s.load k <;> rw [d] at u'; cases u'; exact shut_fine ((ld _ d).2.2.2 y u')
  · obtain ⟨_, a, -⟩ := j.held x u; simp [State.sig, z] at a
theorem look {α β} [DecidableEq α] {l : List (α × β)} {a b} (h : l.lookup a = some b) : (a, b) ∈ l := by obtain ⟨_, _, g, _⟩ := lookup_eq_some_iff.1 h; simp [g]
theorem enStep (j : Inv T X s U) {t : State E} {o} (n : EnOk X t.en t.cards (s.sig.kv.map (·.1))) (f : ∀ x ∈ s.en.file, t.en.file = some x) (h : ∀ x ∈ o, Top T c s U i t U x)
    (b : t.core = s.core := by rfl) (d : t.pend = s.pend := by rfl) (e : t.held = s.held := by rfl) (l : t.load = s.load := by rfl) (nd : ∀ j, i ≠ .user (.drop j) := by exact nofun) (tp : t.top = s.top ∧ (t.synced = true → s.synced = true) := by exact ⟨rfl, id⟩) : Step T X c s U i (t, o) U :=
  ⟨j.mild b d e l n, fun x u => .inr (h x u), .inl ⟨rfl, fun r m => ⟨by simpa only [State.sig, d] using m, nd r⟩⟩, fun _ q m => .inl (mem_map_of_mem (d ▸ m)), fun _ p m => .inl (by simpa only [State.sig, d] using m),
    fun k m => ⟨k, by simpa only [State.sig, b] using m, rfl, .inl ⟨rfl, tp⟩⟩, fun z _ u => (nomatch (b.trans z).symm.trans u), f⟩
theorem all_ {p : Out E → Prop} {f} (h : ∀ m < E.n, p (f m)) : ∀ x ∈ toAll f, p x := fun _ u => by obtain ⟨m, v, rfl⟩ := mem_map.1 u; exact h m (mem_range.1 v)
theorem made_ok (j : Inv T X s U) {r w kp} : Ok T X c s.sig U (act c s (.made r w kp)) := by
  unfold act; dsimp only; split; rotate_left; exact .nil j nof
  rename_i h z; have hh := j.held _ (look (Option.filter_eq_some_iff.1 z).1); generalize ht : Option.getD .. = t
  have ⟨a, b⟩ : Inv T X t U ∧ t.sig = s.sig := by subst ht; cases f : s.file h.q.rid; exact ⟨j, rfl⟩; exact j.upd (by have := j.pend _ (file_inv f).1; exact this)
  cases f : Option.filter _ w
  · exact ⟨a.of rfl rfl rfl fun _ m => .inl (mem_filter.1 m).1, b, one trivial⟩
  · exact (arm_ok a (b ▸ hh) (Option.filter_eq_some_iff.1 f).2).to b
theorem takes_size {S : Sys} {k} : ∀ {xs : List (Offer S)} {v w}, xs.foldlM (View.take k) v = some w → w.ids.size = v.ids.size + xs.length
  | [], _, _, h => by cases h; rfl
  | x :: xs, v, w, h => by
    simp only [foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, View.take, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨_, ⟨-, y, -, rfl⟩, h⟩ := h; rw [takes_size h]; simp [View.push]; omega
theorem adopt_tip {S : Sys} {a b : St S} {f xs g} (h : a.adopt f xs g = some b) (n : xs ≠ []) : b.got = g ∧ b.v.ids.size = (a.v.cut f).ids.size + xs.length ∧ ∃ x ∈ xs, b.v.tip = x.1.id ∧ b.time = x.1.time := by
  have e := (adopt_eq h).2.1; have sz := takes_size e; obtain ⟨l, x, rfl⟩ := (eq_nil_or_concat xs).resolve_left n
  simp only [concat_eq_append, foldlM_append, foldlM_cons, foldlM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, View.take, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨v, -, w, ⟨-, y, -, rfl⟩, e⟩ := e; refine ⟨?_, sz, x, by simp, by rw [← Option.some.inj e]; simp [View.tip, View.push], ?_⟩ <;>
  (simp only [St.adopt, Option.map_eq_some_iff] at h; obtain ⟨_, -, rfl⟩ := h; simp)
include tr
theorem user_step (j : Inv T X s U) (u) (ok : InOk T X c s U (.user u)) : ∃ U', Step T X c s U (.user u) (user c s u) U' := by
  unfold user; split
  · split
    · refine ⟨U, enStep j j.sig.en (fun _ => id) ?_⟩; split; exact one rfl; exact nofun
    split
    · exact ⟨U, enStep j j.sig.en (fun _ => id) fun x v => by obtain ⟨m, v', rfl⟩ := mem_map.1 v; exact ⟨mem_range.1 (mem_filter.1 v').1, ‹_›, .inl rfl⟩⟩
    · exact ⟨U, enStep j j.sig.en (fun _ => id) (all_ fun _ v => ⟨v, rfl⟩)⟩
  · split; rotate_left; exact same (o := []) j nof
    have j0 {t} : Inv T X { s with core := s.core.map (boot ·.k none), held := [], synced := false, top := t } [] :=
      ⟨⟨j.sig.fn, j.sig.fs, j.sig.load, by have := j.sig.en; simp only [State.sig, Option.map_map] at this ⊢; exact this⟩, fun k u => by obtain ⟨k0, -, rfl⟩ := Option.map_eq_some_iff.1 u; exact .empty (S := E.sys) k0.k,
        fun q u => ⟨(j.pend q u).1, fun k v => by
          simp only [State.sig, Option.map_map] at v; obtain ⟨k0, a, rfl⟩ := Option.map_eq_some_iff.1 v; have := (j.pend q u).2 _ (Option.mem_map_of_mem _ a); exact this⟩, nofun⟩
    refine ⟨[], j0, fun o u => .inl (by simp at u; rcases u with rfl | rfl <;> trivial), .inr (.inl ⟨.inr rfl, rfl⟩), fun _ q u => .inl (mem_map_of_mem u), fun _ _ => .inl, fun k u => ?_, fun n k u => by simp [n] at u, fun _ => id⟩
    obtain ⟨k0, a, rfl⟩ := Option.map_eq_some_iff.1 u; simp only [State.sig, a]; exact ⟨_, rfl, rfl, .inr (.inr ⟨trivial, rfl⟩)⟩
  · exact (side_ok j).step'
  · exact (bal_ok j).step'
  · exact same (o := []) j nof
  · exact same (o := []) j nof (m := filter_sublist.subset)
  · rename_i r; cases f : s.file r
    · refine same (o := []) j nof (nd := fun x v y => ?_); cases y; obtain ⟨q, v', y⟩ := mem_map.1 v; simpa [show q.rid = r from congrArg (·.1) y] using find?_eq_none.1 f q v'
    obtain ⟨m, rfl⟩ := file_inv f; exact ⟨U, quit_step j m (fun _ => nof) rfl fun _ y => by cases y; rfl⟩
  have nd : ∀ r, (r, false) ∈ s.sig.st → In.user u ≠ .user (.drop r) := fun r _ y => ‹∀ i, u = User.drop i → False› _ (In.user.inj y)
  split; exact same j (one trivial) (nd := nd)
  · dsimp only; split; exact same j (one trivial) (nd := nd); split; rotate_left; exact same j (one trivial) (nd := nd)
    split; rotate_left; exact same j (one trivial)
    exact ⟨U, Ok.step ((cares_ok (s := { s with ok := c.now / 1000 }) tr (j.mild rfl rfl rfl rfl j.sig.en)).then fun _ a b => (bal_ok a).to b) (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
  rename_i k o; have ⟨ck, op⟩ := on_inv j o; split
  · cases f : find? _ s.pend.reverse; exact pay_step j o (.inl ⟨_, rfl, by cases g : find? _ s.pend; exact .inl rfl; exact .inr ⟨_, mem_of_find?_eq_some g, by have := find?_some g; simp at this; exact this.1, rfl⟩⟩) ok
    have m := mem_reverse.1 (mem_of_find?_eq_some f); have g := find?_some f; simp only [Bool.and_eq_true, decide_eq_true_eq] at g
    exact go_step tr j ck m (.inr ⟨_, rfl, g.1.1⟩)
  · refine ⟨U, enStep j j.sig.en (fun _ => id) fun y v => ?_⟩
    simp only [Option.mem_toList, mem_flatMap, mem_map] at v; obtain ⟨a, x, d, v, rfl⟩ := v
    have v := mem_filter.1 v; simp only [Bool.and_eq_true, decide_eq_true_eq] at v; exact ⟨rfl, v.2.1, k, _, rfl, op, v.1, by rw [x, v.2.2]⟩
  · split <;> exact same (o := []) j nof
  · cases g : Option.bind ..; exact same (o := []) j nof
    simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, contains_iff_mem] at g; obtain ⟨q, ⟨f, g⟩, r⟩ := g; obtain ⟨m, rfl⟩ := file_inv f
    exact pay_step j o (.inr ⟨q, m, rfl, g.1.1, r⟩) ok
  iterate 2
    cases f : s.file _; exact same (o := []) j nof
    obtain ⟨m, rfl⟩ := file_inv f; exact go_step tr j ck m (.inl (by simp))
  · exact same (o := []) j nof (nd := nd)
theorem act_step (j : Inv T X s U) (ok : InOk T X c s U i) : ∃ U', Step T X c s U i (act c s i) U' := by
  have e := j.sig.en
  cases i <;> unfold act <;> dsimp only
  case user u => exact user_step tr j u ok
  case part m b x =>
    split; exact same j (one trivial)
    rename_i z; simp only [not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, Bool.not_eq_false, Bool.not_eq_true'] at z; have r : s.sig.en.ros = none := z.2.2.1
    split
    · have f : s.en.file = none := by cases f : s.en.file; rfl; exact nomatch r.symm.trans (e.ros _ f)
      refine ⟨U, enStep j ?_ (by simp [f]) (all_ fun _ v => by simp [v, Top, En.offer, z.2.2.1, z.1])⟩; simp only [En.offer, z.2.2.1, Option.isNone_none, ite_true]
      exact ⟨by simp [f], e.nd, fun m u => by simpa [r] using e.seen m u, fun a x u => by simpa [r] using e.fit a x u, e.keys, e.booted, e.crd, e.one⟩
    · refine ⟨U, enStep j e (fun _ => id) ?_⟩; split; exact nofun; exact all_ fun _ v => ⟨v, z.1, r, _, _, _, rfl⟩
    · exact same (o := []) j nof
  case card m d =>
    have ky := ok.2; unfold act at ky; dsimp only at ky
    have kc (t : State E) (k) (z : t.core = none) : ∃ y ∈ (keys t k).1.core, y.k = k := by unfold keys; rw [z]; exact ⟨_, rfl, rfl⟩
    split; exact same (o := []) j nof
    have lt : m < E.n := by omega
    have cr : ∀ x ∈ (m, d) :: s.cards, x.1 < E.n ∧ X.card x.1 x.2 := fun x u => (mem_cons.1 u).elim (fun v => v ▸ ⟨lt, ok.1 lt⟩) (e.crd x)
    split
    · split; exact same (o := []) j nof
      rename_i n _; have p : Step T X c s U (.card m d) ({ s with cards := (m, d) :: s.cards }, []) U := enStep j ⟨e.ros, e.nd, e.seen, (absurd n ·), e.keys, e.booted, cr, e.one⟩ (fun _ => id) nof
      cases f : Option.filter .. with
      | none => exact ⟨U, p⟩
      | some k =>
        rw [if_neg ‹_›, if_pos n, if_neg ‹_›, f] at ky
        have f := Option.filter_eq_some_iff.1 f
        exact keys_step (o := []) p.inv (absurd n ·) (fun _ => ⟨_, f.1, by simpa using f.2, fun y u => by obtain ⟨x, u', rfl⟩ := mem_map.1 u; have := cr x u'; exact (show x.1 = 0 by omega) ▸ this.2⟩) (fun z => let ⟨y, a, b⟩ := kc { s with cards := (m, d) :: s.cards } k z; b ▸ ky z y a (.inl ⟨_, b ▸ f.1⟩)) p rfl ⟨rfl, rfl⟩ nof
    split; exact same j (one trivial)
    rename_i n1 _ en o g; obtain ⟨r, a, f, nm, b, sn, w⟩ := En.card_file g
    have fl : ∀ x ∈ s.en.file, en.file = some x := fun x u => w.elim (·.2.trans u) fun w => w.2.1.trans (a.symm.trans (e.ros x u))
    have ct : ∀ y ∈ o, en.seen.length = if s.en.file.isNone then E.n else E.t y := fun y u => by
      simp only [En.card, Option.map_eq_some_iff] at g; obtain ⟨z, -, g⟩ := g; split at g <;> split at g <;> cases g <;> cases u <;> simp_all
    have od : ∀ x ∈ en.file, X.booted x ∨ E.n ≤ en.seen.length := fun x u => by
      cases z : s.en.file; exact w.elim (fun w => nomatch (w.2.trans z).symm.trans u) fun w => .inr (Nat.le_of_eq (w.2.2 z).symm)
      cases (fl _ z).symm.trans u; exact (e.booted _ z).imp_right fun a => sn ▸ Nat.le_succ_of_le a
    rw [if_neg ‹_›, if_neg n1, g] at ky
    have tp : ∀ x ∈ o.toList.map (fun r => Out.roster r), ∀ (t : State E) U', t.en = en → t.core.isSome = true → Top T c s U (.card m d) t U' x := fun x u t _ v cs => by
      obtain ⟨y, u', rfl⟩ := mem_map.1 u; have u' := Option.mem_toList.1 u'
      exact ⟨n1, cs, v ▸ w.elim (fun w => nomatch w.1.symm.trans u') fun w => w.2.1.trans (w.1.symm.trans u'), v ▸ ct y u'⟩
    have p : Step T X c s U (.card m d) ({ s with en, cards := (m, d) ::  s.cards }, []) U := enStep j
      ⟨fun x u => b ▸ w.elim (fun w => e.ros x (w.2 ▸ u)) fun w => a.trans (w.2.1.symm.trans u), sn ▸ nodup_cons.2 ⟨nm, e.nd⟩,
        fun x u => b ▸ (mem_cons.1 (sn ▸ u)).elim (fun v => ⟨r, a, m, lt, d, v, f, ok.1 lt⟩) (e.seen x), fun n x u => b ▸ (mem_cons.1 u).elim (fun v => ⟨r, a, v ▸ f⟩) (e.fit n x),
        fun n k u => let ⟨x, y, z⟩ := e.keys n k u; ⟨x, fl x y, z.1, sn ▸ Nat.le_succ_of_le z.2⟩, fun x u => od x u, cr, e.one⟩ fl nof
    rcases w with ⟨rfl, -⟩ | ⟨rfl, w, -⟩; exact ⟨U, by simpa [R.then] using p⟩; exact keys_step p.inv (fun _ => ⟨r, w, rfl, by have := ct r rfl; dsimp only; split at this <;> omega⟩) (absurd · n1) (fun z => let ⟨y, a, b⟩ := kc { s with en, cards := (m, d) :: s.cards } (E.keysR r) z; b ▸ ky z y a (.inr ⟨_, b⟩)) p rfl ⟨rfl, rfl⟩ tp
  case pressed m r g =>
    split; rotate_left; exact same (o := []) j nof
    rename_i k q ck f; obtain ⟨mq, rfl⟩ := file_inv f; have hq := j.pend q mq
    split; exact same (o := []) j nof
    have j1 : Inv T X { s with asked := s.asked.filter (· ≠ (q.rid, m)) } U := j.of rfl rfl rfl fun _ => .inl
    split
    · rename_i y z; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at z
      obtain ⟨d, fd, y, ⟨gy, ⟨rd, -, gd⟩, nw⟩, rfl⟩ := z; have md := mem_of_find?_eq_some fd; have ad := find?_some fd; simp only [Bool.and_eq_true, decide_eq_true_eq] at ad
      have h2 : Has X s.sig { q with sigs := (E.place d.2, y) :: q.sigs, nay := false } := ⟨hq.1, fun x u => by
        have := hq.2 x u; simp only [State.sig, ck] at u; cases u
        exact ok k ck q mq y gy d.2 rd rfl (ad.1 ▸ md) ad.2 gd (fun v => by obtain ⟨w, v', v''⟩ := mem_map.1 v; simpa [v''] using lookup_eq_none_iff.1 nw w v') this⟩
      refine ⟨U, Ok.step (Ok.then (Ok.upd j1 h2 (one trivial)) fun s' a b => ?_) (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
      split; exact (form_ok tr a (b ▸ h2)).to b; exact ⟨a, b, nof⟩
    · split; exact ⟨U, Ok.step (Ok.upd j1 (by exact hq) (one trivial)) (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
      split
      · exact same j (one trivial)
      · split; exact same (o := []) j nof; exact ⟨U, (poll_ok j1 hq).step (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
  case tip w =>
    split; exact same (o := []) j nof
    exact ⟨U, Ok.step ((bal_ok j).then fun _ a b => (Ok.nil a fun x u => by obtain ⟨_, -, rfl⟩ := mem_map.1 u; trivial).to b) (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
  case blocks f bs top =>
    split; exact same j (one trivial)
    rename_i k z; simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, Bool.not_eq_true', all_eq_true] at z; obtain ⟨k0, ⟨ck, z⟩, ad⟩ := z
    have ek := (adopt_eq ad).1; have et : Tk T k0.k = T := funext fun _ => by simp [Tk, funext (show ∀ L, kept k0.k L = L by simp [kept, z.1.1.1.1])]
    have := tend_step (o2 := []) (i := .blocks f bs top) (c := c) (o1 := .save :: if k.v.ids.size < top then [s.sync k] else []) tr j ck
      (by unfold Rch; rw [ek]; exact .adopt (j.core _ ck) (fun x u => by obtain ⟨y, u', rfl⟩ := mem_map.1 u; rw [et]; exact ok z.1.1.1.1 _ ck y u' (z.2 y u')) ad) ek
      ⟨rfl, let ⟨a, sz, x, u, v⟩ := adopt_tip ad (by simpa using z.1.1.2); ⟨by obtain ⟨y, u', rfl⟩ := mem_map.1 u; exact ⟨_, z.2 y u', v.1, v.2, _, .inl ⟨_, _, _, rfl, u'⟩⟩, fun t0 _ => by
        have t0 : s.top = 0 := t0 z.1.1.1.1; have z1 := z.1.1.1.2; have z2 := z.1.2
        by_cases tm : k0.time = 0 <;> simp [State.sig, Sig.mx, ck, t0, z.1.1.1.1, a, tm, View.cut] at sz z1 z2 ⊢ <;> omega⟩⟩
      (fun _ => by split <;> simp [Spec, State.sync]) rfl rfl rfl
    exact ⟨U, by rw [append_nil] at this; exact this⟩
  case feed f h b last =>
    split; exact same j (one trivial)
    rename_i k z; simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true] at z; obtain ⟨k0, ⟨ck, z⟩, B, rd, ad⟩ := z
    have ek := (adopt_eq ad).1; have et : Tk T k0.k = fun i => (T i).map (thinCh (S := E.sys) k0.k (E.thin k0.k)) := funext fun _ => by simp [Tk, funext (show ∀ L, kept k0.k L = _ from fun _ => if_pos z.1)]
    obtain ⟨⟨M, on, v, -⟩, -⟩ := inv (Tk_truth tr _) (j.core _ ck); have p := (adopt_eq ad).2.1
    simp only [foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, View.take, Option.ite_none_right_eq_some] at p; obtain ⟨_, ⟨p, -⟩, -⟩ := p
    rw [v, cut_view] at p rd; rw [tip_eq] at p; rw [viewOf_eq] at rd
    obtain ⟨L, o⟩ := ok z.2 _ ck _ _ (p ▸ on.drop (Tk_truth tr _) (M.length - f)) rd
    exact ⟨U, tend_step (o1 := []) tr (by exact j.mild rfl rfl rfl rfl e) ck (by unfold Rch; rw [ek, et]; exact feed_reach tr (et ▸ j.core _ ck) o ad) ek ⟨rfl, let ⟨a, sz, x, u, v⟩ := adopt_tip ad nofun; ⟨⟨h, z.2, by cases mem_singleton.1 u; exact ⟨v.1, v.2, _, .inr ⟨_, _, rfl⟩⟩⟩, fun _ t1 => by
        have t1 := t1 z.1; simp only [State.sig, Sig.mx, ck, z.1, Option.map_some, Option.getD_some, length_singleton, Bool.and_eq_true, decide_eq_true_eq] at sz t1 ⊢; split at a <;> refine ⟨nofun, ?_⟩ <;> omega⟩⟩
      (fun _ => one trivial) rfl rfl rfl⟩
  case proved r b =>
    split; rotate_left; exact same (o := []) j nof
    rename_i h z; have hh := j.held _ (look (Option.filter_eq_some_iff.1 z).1); have ⟨k, a, _, d, _⟩ := hh
    exact ⟨U, Ok.step (g := s.sig) ⟨j.of rfl rfl rfl fun x u => (mem_cons.1 u).symm.imp (fun m => (mem_filter.1 m).1) fun v => by rw [v]; exact hh, rfl, one ⟨k, a, _, d, rfl, rfl⟩⟩ (.inl ⟨rfl, fun _ v => ⟨v, nofun⟩⟩)⟩
  case made r w kp => exact (made_ok j).step'
  case aux w b => split; exact same (o := []) j nof; exact (side_ok j).step'
  case wake => exact (wake_ok tr j).step'
end LedgerRules.ConsentProgram
