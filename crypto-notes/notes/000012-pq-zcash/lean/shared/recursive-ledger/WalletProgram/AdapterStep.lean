import WalletProgram.FreeFrames
import WalletProgram.ShellAdapter
/-! The adapter's step as a sequence of program steps. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
variable {N : HushGames.Net} {E : Env} {L : Link N E} {g : HushGames.Cfg N} {T : E.I → Option (Ch (L.env g).sys)} {X : (L.env g).Pv} {h : Host L g} {V : List E.I} {now co} {a : L.Eg → E.A}
def Dull : GOut L → Prop | .get .. | .say _ => True | _ => False
/-- what the world sees of one output -/
inductive Gen (h : Host L g) (V : List E.I) : Out (L.env g) → GOut L → Prop
  | dull {o y} : Dull y → Gen h V o y
  | ones {i} : Gen h V .ones (.ask 0 0 (g.grp, .one i)) | leaf {m} : Gen h V (.leaf m) (.ask m 0 (g.grp, .leaf))
  | share {m r} : Gen h V (.share m r) (.ask m 0 (g.grp, .share r)) | enrol {m r} : Gen h V (.enrol m r) (.ask m 0 (g.grp, .enrol r))
  | shw {m d x} : Gen h V (.shw m d x) (.ask m h.id (g.grp, .shw d x))
  | press {m x z p} : p ∈ h.s.sig.pl → Gen h V (.press m p.1 x z) (.ask m (L.unaid p.2.1) (g.grp, .press p.1 x))
  | pack {s w q t} : Gen h V (.pack s w q t) (.send s (L.form w))
  | job {j x p d} : Act h.s.sig V p → h.via.lookup p.2.1 = some d → Gen h V (.job j x) (.job d (j, x, E.txid p.2.2))
  | serv {w b s y} : L.serv b = some y → Gen h V (.aux w b) (.serv s y)
  | bal {n v l k} : k ∈ h.s.sig.kv → Gen h V (.bal n (some v) l) (.show (L.up v.tip) (L.held k.1 (v.held.map (·.x))) (L.sent k.1 v.chain) ((l.map (·.aid)).eraseDups.map fun x => (L.unaid x, fate (E := E) v.mined l x)) (L.lines k.1 (v.held.map (·.x)) v.chain))
  | keep {r} : Gen h V (.roster r) (.keep (L.ro g.grp r))
structure Same (h h' : Host L g) : Prop where (sig : h'.s.sig = h.s.sig) (misc : h'.s.misc = h.s.misc) (rest : h'.fs = h.fs ∧ h'.via = h.via ∧ h'.id = h.id ∧ h'.hs = h.hs) (tr : h'.s.tried = h.s.tried ∧ h'.s.once = h.s.once ∧ h'.s.pend.map ({ · with kept := [] }) ⊆ h.s.pend.map ({ · with kept := [] }))
theorem Same.trans {b c : Host L g} (x : Same h b) (y : Same b c) : Same h c := ⟨y.sig.trans x.sig, y.misc.trans x.misc, by simp [y.rest, x.rest], y.tr.1.trans x.tr.1, y.tr.2.1.trans x.tr.2.1, y.tr.2.2.trans x.tr.2.2⟩
theorem Gen.to {b : Host L g} (x : Same h b) {o y} (z : Gen h V o y) : Gen b V o y := by
  cases z with
  | shw => rw [← x.rest.2.2.1]; exact .shw | press m => exact .press (x.sig ▸ m) | job m n => exact .job (x.sig ▸ m) (x.rest.2.1 ▸ n) | bal m => exact .bal (x.sig ▸ m)
  | dull m => exact .dull m | serv m => exact .serv m | ones => exact .ones | leaf => exact .leaf | share => exact .share | enrol => exact .enrol | pack => exact .pack | keep => exact .keep
theorem made_misc {c : Ctx E} {s : State E} {j w k} (e : s.seen = c.now) : step c s (.made j w k) = (act c s (.made j w k)).then (fun s => if c.now < s.beat then (s, []) else ({ s with beat := c.now + E.gap / 2 }, [.timer (c.now + E.gap / 2)])) ∧
    (step c s (.made j w k)).1.misc = s.misc ∧ (step c s (.made j w k)).1.core = s.core := by
  refine (and_iff_left_of_imp fun z => ?_).2 (by unfold step; rw [if_neg (by omega)]; cases s; cases e; rfl); rw [z]; refine ⟨(Frm.then ?_ fun _ => by split <;> frm).1, ?_⟩; rotate_left
  · refine Eq.trans (b := (act c s (.made j w k)).1.core) (by unfold R.then; dsimp only; split <;> rfl) ?_; unfold act; dsimp only; split; rotate_left; rfl
    cases s.file _ <;> exact elim_ (p := fun r : R E => r.1.core = s.core) rfl fun _ => rfl
  unfold act; dsimp only; split; rotate_left; frm; cases s.file _ <;> exact elim_ (by frm) fun _ => by frm
theorem made_tr {c : Ctx E} {s : State E} {j w k} (e : s.seen = c.now) : let t := (step c s (.made j w k)).1; t.tried = s.tried ∧ t.once = s.once ∧ t.pend.map ({ · with kept := [] }) ⊆ s.pend.map ({ · with kept := [] }) := by
  rw [(made_misc e).1]; suffices let t := (act c s (.made j w k)).1; t.tried = s.tried ∧ t.once = s.once ∧ t.pend.map ({ · with kept := [] }) ⊆ s.pend.map ({ · with kept := [] }) by unfold R.then; dsimp only; split <;> exact this
  unfold act; dsimp only; split; rotate_left; exact ⟨rfl, rfl, fun _ => id⟩
  cases f : s.file _ <;> cases Option.filter .. <;> refine ⟨rfl, rfl, fun y u => ?_⟩ <;> first | exact u | skip
  all_goals obtain ⟨_, v, rfl⟩ := mem_map.1 u; obtain ⟨t, v', rfl⟩ := mem_map.1 v; split; exact mem_map.2 ⟨_, (file_inv f).1, rfl⟩; exact mem_map_of_mem v'
theorem emit_misc (e : h.s.seen = now) (o) : (h.emit now co a o).s.misc = h.s.misc ∧ (h.emit now co a o).s.core = h.s.core := by
  unfold Host.emit; repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact (made_misc (E := L.env g) (by exact e)).2
variable (T X) in
def Emits (h : Host L g) (V : List E.I) (os : List (Out (L.env g))) (b : Host L g) : Prop := Inv T X b.s V ∧ Same h b ∧ ∃ l, b.out = h.out ++ l ∧ (∀ y ∈ l, ∃ o ∈ os, Gen b V o y) ∧
  ∀ m x z, ∀ p ∈ h.s.sig.pl, .press m p.1 x z ∈ os → .ask m (L.unaid p.2.1) (g.grp, .press p.1 x) ∈ l
theorem emit_ok (j : Inv T X h.s V) (e : h.s.seen = now) (o) : Emits T X h V [o] (h.emit now co a o) := by
  have pt {l e} (x : ∀ y ∈ l, Gen h V o y) (z : ∀ m x z, ∀ p ∈ h.s.sig.pl, .press m p.1 x z = o → .ask m (L.unaid p.2.1) (g.grp, .press p.1 x) ∈ l := by exact nofun) : Emits T X h V [o] (Host.put { h with e := e } l) :=
    ⟨j, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => id⟩, l, rfl, fun y u => ⟨o, mem_singleton_self _, (x y u).to (by exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => id⟩)⟩, fun _ _ _ p u v => z _ _ _ p u (mem_singleton.1 v)⟩
  have no {b : Host L g} (x : Inv T X b.s V) (y : Same h b) (z : b.out = h.out) (n : ∀ m j x z, .press m j x z ≠ o := by exact nofun) : Emits T X h V [o] b := ⟨x, y, [], by simp [z], nofun, fun _ _ _ _ _ v => absurd (mem_singleton.1 v) (n _ _ _ _)⟩
  have sm : Same h h := ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => id⟩
  cases o <;> simp only [Host.emit]
  case ones => exact pt fun y u => by obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact .ones
  case press m i x z =>
    refine pt (fun y u => ?_) fun _ _ _ p u v => ?_
    · obtain ⟨q, f, rfl⟩ := mem_map.1 u; obtain ⟨f', rfl⟩ := file_inv (Option.mem_toList.1 f); exact .press (p := q.id) (mem_map_of_mem f')
    · cases v; obtain ⟨q, u', rfl⟩ := mem_map.1 u; cases f : h.s.file q.rid; simpa using find?_eq_none.1 f q u'
      have := j.sig.fn _ (mem_map_of_mem (file_inv f).1) _ u (file_inv f).2; have := congrArg (·.2.1) this; simp_all
  case sync => split; exact pt fun y u => (by obtain ⟨_, -, rfl⟩ := mem_map.1 u; exact .dull trivial); exact pt (one (.dull trivial))
  case aux => split; exact no j ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => id⟩ rfl; exact pt fun y u => by obtain ⟨_, v, rfl⟩ := mem_map.1 u; exact .serv (Option.mem_toList.1 v)
  case job =>
    refine pt fun y u => ?_; simp only [Option.mem_toList, Option.bind_eq_some_iff, Option.filter_eq_some_iff, Option.map_eq_some_iff, Option.any_eq_true, Bool.not_eq_true', Bool.and_eq_true] at u
    obtain ⟨b, ⟨u, q, f, s, -⟩, d, v, rfl⟩ := u; obtain ⟨k, -, m, n, -⟩ := j.held _ (look u); exact .job (p := b.q.id) ⟨m, mem_map.2 ⟨q, (file_inv f).1, Prod.ext (file_inv f).2 s⟩, n.1⟩ v
  case make =>
    split; rotate_left; exact no j sm rfl
    generalize L.make .. = y; have m := made_misc (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (j := ‹_›) (w := y.1) (k := y.2) e
    have o := (made_ok (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (r := ‹_›) (w := y.1) (kp := y.2) j).then (f := fun s => if now < s.beat then (s, []) else ({ s with beat := now + E.gap / 2 }, [.timer (now + E.gap / 2)])) fun s i e => by
      split; exact ⟨i, e, nofun⟩; exact ⟨i.of rfl rfl rfl fun _ => .inl, e, one trivial⟩
    exact no (m.1 ▸ o.1) ⟨m.1 ▸ o.2.1, m.2.1, ⟨rfl, rfl, rfl, rfl⟩, made_tr (E := L.env g) e⟩ rfl
  case bal n v l => cases v; exact no j sm rfl; exact pt fun y u => by obtain ⟨k, v, rfl⟩ := mem_map.1 u; exact .bal (h := h) (Option.mem_map_of_mem (fun k => (k.k, k.v, k.time, k.got)) (Option.mem_toList.1 v))
  case leaf => exact pt (one .leaf)
  case share => exact pt (one .share)
  case enrol => exact pt (one .enrol)
  case shw => exact pt (one .shw)
  case pack => exact pt (one .pack)
  case roster => exact pt (one .keep)
  case ask | note => exact pt (one (.dull trivial))
  all_goals exact no j sm rfl
theorem emits_ok : ∀ (os : List _) {h : Host L g}, Inv T X h.s V → h.s.seen = now → Emits T X h V os (os.foldl (Host.emit · now co a) h)
  | [], _, j, _ => ⟨j, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ => id⟩, [], by simp, nofun, nofun⟩
  | o :: os, h, j, e => by
    obtain ⟨j1, s1, l1, e1, g1, p1⟩ := emit_ok (co := co) (a := a) j e o; obtain ⟨j2, s2, l2, e2, g2, p2⟩ := emits_ok os j1 ((congrArg (·.2.2.1) s1.misc).trans e)
    refine ⟨j2, s1.trans s2, l1 ++ l2, by rw [foldl_cons, e2, e1, append_assoc], fun y u => (mem_append.1 u).elim (fun u => ?_) fun u => ?_, fun m x z p u v => (mem_cons.1 v).elim (fun v => mem_append_left _ (p1 m x z p u (mem_singleton.2 v))) fun v => mem_append_right _ (p2 m x z p (s1.sig ▸ u) v)⟩
    · obtain ⟨b, x, z⟩ := g1 y u; exact ⟨b, mem_singleton.1 x ▸ mem_cons_self, z.to s2⟩
    · obtain ⟨b, x, z⟩ := g2 y u; exact ⟨b, mem_cons_of_mem _ x, z⟩
theorem step_seen {c : Ctx E} {s : State E} {i} : (step c s i).1.seen = c.now := by
  obtain ⟨_, _, _, _, _, _, f, -⟩ := step_misc (c := c) (s := s) i; refine (congrArg (·.2.2.1) f.1).trans ?_; unfold wk; split <;> rfl
abbrev cx (h : Host L g) (now : Nat) (co : E.I) (a : L.Eg → E.A) : Ctx (L.env g) := ⟨now, now, co, a h.e⟩
theorem run_ok (tr : Truth (S := (L.env g).sys) T) (j : Inv T X h.s V) {i} (ok : InOk T X (cx h now co a) (wk (cx h now co a) h.s) (if slept (cx h now co a) h.s then [] else V) i) : let c := cx h now co a; let r := step c h.s i
    ∃ V', Step T X c (wk c h.s) (if slept c h.s then [] else V) i r V' ∧ Emits T X { h with s := r.1 } V' r.2 (h.run now co a i) :=
  let ⟨V', p⟩ := step_ok tr j ok; ⟨V', p, emits_ok _ p.inv step_seen⟩
theorem fold_ind {α β} {Q : β → Prop} {f : β → α → β} : ∀ {l : List α} {b}, (∀ b, ∀ a ∈ l, Q b → Q (f b a)) → Q b → Q (l.foldl f b)
  | [], _, _, q => q | x :: l, b, s, q => fold_ind (l := l) (b := f b x) (fun b y m => s b y (mem_cons_of_mem _ m)) (s b x mem_cons_self q)
theorem run_misc {i} : (h.run now co a i).s.misc = (step (cx h now co a) h.s i).1.misc ∧ (h.run now co a i).s.core = (step (cx h now co a) h.s i).1.core := by
  unfold Host.run; exact fold_ind (Q := fun b : Host L g => b.s.misc = (step (cx h now co a) h.s i).1.misc ∧ b.s.core = (step (cx h now co a) h.s i).1.core)
    (fun _ o _ q => have := emit_misc ((congrArg (·.2.2.1) q.1).trans step_seen) o; ⟨this.1.trans q.1, this.2.trans q.2⟩) ⟨rfl, rfl⟩
theorem run_dull {u} (d : (∃ x, u = .lost x) ∨ (∃ x, u = .drop x) ∨ ∃ j, u = .go .doubt j) (z : ∀ y ∈ h.out, Dull y) : ∀ y ∈ (h.run now co a (.user u)).out, Dull y :=
  by unfold Host.run; exact fold_ind (Q := fun b : Host L g => ∀ y ∈ b.out, Dull y) (fun b o m q => by
    rcases step_out m with m | ⟨_, rfl⟩; rotate_left; exact q
    rcases dull d o m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> exact fun y u => (mem_append.1 u).elim (q y) (fun v => by cases mem_singleton.1 v; trivial)) z
abbrev GIn (L : Link N E) := HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E)
/-- the program steps that an input of the world can cause; h0: the host before it -/
inductive Al (h0 : Host L g) (now : Nat) (h : Host L g) : GIn L → In (L.env g) → List N.Hdr → HushGames.Sigs N.I → Prop
  | lost {i a ag hd m} : (∀ o ∈ h.out, Dull o) → Al h0 now h (.act i a ag hd) (.user (.lost m)) [] []
  | word {i x ln lg v ag hd k y u} : h0.s.core = some k → L.act k.k i x ln lg v.isSome = some y → (u = .pay y ∨ ∃ q ∈ h.s.pend, q.aid = L.aid i ∧ u = .go .redo q.rid) →
      ((∀ o ∈ h.out, Dull o) ∨ ∀ p ∈ h.s.sig.pl, p.2.1 ≠ L.aid i) → Al h0 now h (.act i (.pay x ln lg v) ag hd) (.user u) [] []
  | doubt {i a hd} : (∀ q ∈ h.s.pend, q.aid ≠ L.aid i) → Al h0 now h (.act i a false hd) (.user (.go .doubt (L.aid i))) [] []
  | issue {i s j ag hd k x} : h.s.core = some k → L.choice k.k s j = some x → h.id = i → h.out = [] → Al h0 now h (.act i (.addr s j) ag hd) (.user (.issue x)) [] []
  | drop {i r} : Al h0 now h (.drop i) (.user (.drop r)) [] []
  | stale {t} : h.out = [] → Al h0 now h .stale (.user (.go .oldTip t)) [] []
  | part {m q b x s} : h = h0 → Al h0 now h (.rep m q (some (.part b x, s))) (.part m b x) [] []
  | card {m q d s} : h = h0 → Al h0 now h (.rep m q (some (.card d, s))) (.card m d) [] []
  | pressed {m q j x s} : h = h0 → Al h0 now h (.rep m q (some (.pressed j x, s))) (.pressed m j (some x)) [] s
  | blocks {s hs pf f bs t} : h = h0 → Al h0 now h (.net s hs pf (.blocks f bs t)) (.blocks f bs t) hs []
  | feed {x m f y b z l} : (∀ u ∈ m, ∃ s pf, x = .net s u.1 pf (.eng u.2)) → (x = .tick ∨ ∃ s a b c, x = .net s a b c) → (f, y, b, z) ∈ (L.lane h0.e now m).2.2 → ((∀ o ∈ h.out, Dull o) ∨ h.s.synced = false) → Al h0 now h x (.feed f y b l) h.hs []
  | plain {x i} : ((∀ i, x ≠ .drop i) ∧ (∀ i p a b c d e, x ≠ .act i (.pay p a b c) d e) ∧ ∀ i a b d e, x ≠ .act i (.addr a b) d e) → (i = .user .look ∨ i = .wake ∨ (∃ b, i = .user (.opt b)) ∨ (∃ m j, i = .pressed m j none) ∨ (∃ s, i = .tip s) ∨ (∃ j b, i = .proved j b) ∨ ∃ s b, i = .aux s b) → Al h0 now h x i [] []
theorem step_ind {Q : Host L g → Prop} {x} (o : h.out = []) (z : Q h)
    (ini : ∀ b : Host L g, b.s = h.s → b.fs = h.fs → (∀ y ∈ b.out, Dull y) → (∀ y ∈ b.hs, y ∈ h.hs ∨ ∃ s hs pf m, x = .net s hs pf m ∧ y ∈ hs) →
      (∀ y ∈ b.via, y ∈ h.via ∨ ∃ i p ln lg ag hd, x = .act i (.pay p ln lg (some y.2)) ag hd ∧ y.1 = L.aid i) → Q b)
    (run : ∀ b i hs sg pf, Q b → Al h now b x i hs sg → Q (b.run now co (L.ora · hs sg pf) i))
    (dbt : ∀ b j, Q b → Al h now b x (.user (.go .doubt j)) [] [] ∧ (∃ k, h.s.core = some k) → (b.run now co (L.ora · [] [] []) (.user (.go .doubt j))).s.sig.pl ⊆ b.s.sig.pl) : Q (h.step now co x) := by
  have say : Q (h.put [.say 9]) := ini _ rfl rfl (by simp [Host.put, o, Dull]) (fun _ => .inl) fun _ => .inl
  have lane (m) (hm : ∀ u ∈ m, ∃ s pf, x = .net s u.1 pf (.eng u.2)) (nd : x = .tick ∨ ∃ s a b c, x = .net s a b c) : Q (h.lane now co m) := by
    unfold Host.lane; dsimp only
    have : ∀ (l : List _) n (b : Host L g), l ⊆ (L.lane h.e now m).2.2 → n + l.length = (L.lane h.e now m).2.2.length → Q b → ((∀ o ∈ b.out, Dull o) ∨ b.s.synced = false ∨ l = []) →
        Q ((l.zipIdx n).foldl (fun b (x, n) => b.run now co (L.ora · b.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && n + 1 = (L.lane h.e now m).2.2.length))) b) := fun l => by
      induction l with
      | nil => exact fun _ _ _ _ q _ => q
      | cons y l ih =>
        intro n b s e q d; refine ih (n + 1) _ (subset_of_cons_subset s) (by simp at e; omega) (run _ _ _ _ _ q (.feed hm nd (s mem_cons_self) (by simpa using d))) (.inr ?_)
        cases l; exact .inr rfl; refine .inl ?_; dsimp only; rw [decide_eq_false (by simp at e; omega), Bool.and_false]
        obtain ⟨_, _, _, _, _, _, f, ⟨w, -⟩, -⟩ := step_misc (c := cx b now co (L.ora · b.hs [] [])) (s := b.s) (.feed y.1 y.2.1 y.2.2.1 false); exact (congrArg (·.2.2.2.2.2.2) (run_misc.1.trans f.1)).trans (w _ _ _ rfl)
    have d : ∀ y ∈ h.out ++ (L.lane h.e now m).2.1.map (HushGames.Out.get (h.s.srv.length - 1)), Dull y := by simp [o, Dull]
    refine this _ 0 _ (fun _ => id) (by simp) ?_ (.inl (by exact d)); refine ini _ rfl rfl d (fun y u => (mem_append.1 u).symm.imp_right fun u => ?_) fun _ => .inl
    cases m; cases u; obtain ⟨s, pf, e⟩ := hm _ rfl; exact ⟨_, _, _, _, e, u⟩
  unfold Host.step; dsimp only; split
  · split; rotate_left; exact say
    rename_i i p ln lg v ag hd _ y e; obtain ⟨k, ck, e⟩ := Option.bind_eq_some_iff.1 e; generalize hb : foldl .. = b
    have ⟨q, d⟩ : Q b ∧ ∀ o ∈ b.out, Dull o := hb ▸ fold_ind (Q := fun b : Host L g => Q b ∧ ∀ o ∈ b.out, Dull o) (fun b _ _ q => ⟨run _ _ _ _ _ q.1 (.lost q.2), run_dull (.inl ⟨_, rfl⟩) q.2⟩)
      ⟨ini _ rfl rfl (by simp [o]) (fun _ => .inl) fun y u => (mem_append.1 u).symm.imp_right fun u => by cases v; cases u; cases mem_singleton.1 u; exact ⟨_, _, _, _, _, _, rfl, rfl⟩, by simp [o]⟩
    generalize hb' : b.run .. = b'
    have q' : Q b' := hb' ▸ run _ _ _ _ _ q (.word ck e (by
      cases f : find? _ b.s.pend; exact .inl rfl; have := find?_some f; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact .inr ⟨_, mem_of_find?_eq_some f, this.1.1.1, rfl⟩) (.inl d))
    split; rotate_left; exact q'
    rename_i t; simp only [Bool.and_eq_true, Bool.not_eq_true', all_eq_true, decide_eq_true_eq] at t; obtain ⟨⟨rfl, t⟩, -⟩ := t
    exact run _ _ _ _ _ (run _ _ _ _ _ q' (.doubt t)) (.word ck e (.inl rfl) (.inr fun p u => by obtain ⟨q, u', rfl⟩ := mem_map.1 (dbt _ _ q' ⟨.doubt t, _, ck⟩ u); exact t q u'))
  · cases e : Option.bind ..; exact say; obtain ⟨k, ck, e⟩ := Option.bind_eq_some_iff.1 e
    exact run _ _ _ _ _ (ini _ rfl rfl (by simp [o]) (fun _ => .inl) fun _ => .inl) (.issue ck e rfl o)
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · exact fold_ind (fun _ _ _ q => run _ _ _ _ _ q .drop) z
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · cases h.s.core; exact z; exact run _ _ _ _ _ z (.stale o)
  · exact run _ _ _ _ _ z (.part rfl)
  · exact run _ _ _ _ _ z (.card rfl)
  · exact z
  · exact run _ _ _ _ _ z (.pressed rfl)
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · exact z
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · exact run _ _ _ _ _ z (.blocks rfl)
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · exact run _ _ _ _ _ z (.plain ⟨nofun, nofun, nofun⟩ (by simp))
  · exact lane _ (fun _ u => by cases u; exact ⟨_, _, rfl⟩) (.inr ⟨_, _, _, _, rfl⟩)
  · exact run _ _ _ _ _ (lane _ nofun (.inl rfl)) (.plain ⟨nofun, nofun, nofun⟩ (by simp))
end LedgerRules.ConsentProgram
