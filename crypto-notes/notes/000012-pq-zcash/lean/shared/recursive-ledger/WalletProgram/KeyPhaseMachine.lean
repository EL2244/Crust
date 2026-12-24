import WalletProgram.ShellAdapter
import HostLayer.ShellParts
/-! The key phase of the program: a small machine on key, cards, roster, parts. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
structure KS (E : Env) where (key : Option E.K) (cards : List (Nat × E.Cd)) (en : En E.Ro) (parts : List ((Nat × Bool) × E.Pt)) (found : Bool)
variable {E : Env} {c : Ctx E} {s t : State E}
def State.ks (s : State E) : KS E := ⟨s.core.map (·.k), s.cards, s.en, s.parts, s.found⟩
def KS.got (s : KS E) (b : Bool) : Option (List E.Pt) := (List.range E.n).mapM fun m => s.parts.lookup (m, b)
def KS.part (s : KS E) (m : Nat) (b : Bool) (x : E.Pt) : KS E × List (Out E) :=
  if !s.found ∨ E.n ≤ m ∨ s.en.ros.isSome ∨ (s.parts.lookup (m, b)).isSome then (s, []) else let s := { s with parts := ((m, b), x) :: s.parts }
    match (s.got false).bind E.ros1, s.got true with
    | some r, some l => let r := E.ros2 r l; ({ s with en := s.en.offer r }, toAll (.enrol · r))
    | some r, none => (s, if b then [] else toAll (.share · r)) | _, _ => (s, [])
def KS.card (s : KS E) (m : Nat) (d : E.Cd) : KS E × List (Out E) := if E.n ≤ m then (s, []) else if E.n = 1 then
    if s.key.isSome ∨ E.accts ≤ E.cdAcct d ∨ s.cards.any (E.cdAcct ·.2 = E.cdAcct d) then (s, []) else
      ({ s with cards := (m, d) :: s.cards, key := (E.keys1 (d :: s.cards.map (·.2))).filter fun _ => s.cards.length + 1 = E.accts }, [])
  else match s.en.card E.n E.t (toString m) (E.fit · d) with
    | none => (s, [])
    | some (en, o) => ({ s with en, cards := (m, d) :: s.cards, key := s.key <|> o.map E.keysR }, o.toList.map fun r => .roster r)
def Out.ky : Out E → Bool | .ones | .leaf _ | .share .. | .enrol .. | .roster _ => true | _ => false
def Kf (a : KS E × List (Out E)) (r : R E) : Prop := r.1.ks = a.1 ∧ r.2.filter (·.ky) = a.2
abbrev Kq (s : State E) (r : R E) := Kf (s.ks, []) r
theorem Kf.then {a} {r : R E} {f} (x : Kf a r) (b : ∀ t, Kq t (f t)) : Kf a (r.then f) := ⟨(b _).1.trans x.1, by simp only [R.then, filter_append, x.2, (b _).2, append_nil]⟩
theorem Kq.each {α} {f : α → State E → R E} (h : ∀ a t, Kq t (f a t)) (l) : Kq s (each l s f) := by
  unfold LedgerRules.ConsentProgram.each; have : Kq s (s, []) := ⟨rfl, rfl⟩; generalize ((s, []) : R E) = r at this
  induction l generalizing r with | nil => exact this | cons a l i => exact i _ (this.then (h a))
theorem Kq.to {r} (h : Kq t r) (e : t.ks = s.ks) : Kq s r := ⟨h.1.trans e, h.2⟩
theorem on_cor {k} (h : s.on c = some k) : s.core = some k := (Option.filter_eq_some_iff.1 h).1
theorem no_ky {α} {l : List α} {f : α → Out E} (h : ∀ a, (f a).ky = false) : (l.map f).filter (·.ky) = [] := by simp [h]
theorem all_ky {α} {l : List α} {f : α → Out E} (h : ∀ a, (f a).ky = true) : (l.map f).filter (·.ky) = l.map f := by simp [h]
theorem form_kq {q fee n} : Kq s (form c s q fee n) := by
  unfold form; split; exact ⟨rfl, rfl⟩
  rename_i k o; dsimp only; split; exact ⟨rfl, rfl⟩
  rename_i m k' e; obtain ⟨-, -, -, -, rfl⟩ := out_eq (made_eq (Option.filter_eq_some_iff.1 e).1).1
  split <;> refine ⟨by simp only [State.ks, arm, State.upd, on_cor o]; rfl, ?_⟩; rfl; cases q.deleg <;> rfl
theorem poll_kq {q} : Kq s (poll c s q) := by
  unfold poll; split; exact ⟨rfl, rfl⟩
  refine ⟨rfl, ?_⟩; dsimp only; generalize take _ _ = l; split; rfl; exact no_ky fun _ => rfl
theorem care_kq {q} : Kq s (care c q s) := by
  unfold care; split; exact ⟨rfl, rfl⟩
  dsimp only; repeat' split
  all_goals first | exact ⟨rfl, rfl⟩ | exact form_kq | exact poll_kq | exact Kf.then ⟨rfl, rfl⟩ fun _ => form_kq
theorem fire_kq {h} : Kq s (fire c h s) := by
  unfold fire; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact form_kq.to rfl
theorem side_kq {m} : Kq s (side c s m) := by unfold side; split; exact ⟨rfl, rfl⟩; exact ⟨rfl, no_ky fun _ => rfl⟩
theorem tend_kq {k} : Kq { s with core := some k } (tend c s k) := by
  unfold tend; refine Kf.then (Kf.then (Kf.then (side_kq.to rfl) fun _ => ?_) fun _ => ?_) fun _ => ⟨rfl, rfl⟩
  exact .each (fun _ _ => fire_kq) _; exact .each (fun _ _ => care_kq) _
theorem go_kq {k q} (o : s.core = some k) : Kq s (go c s k q) := by
  unfold go; dsimp only; split <;> first | refine form_kq.to ?_ | refine poll_kq.to ?_
  all_goals simp only [State.ks, State.upd, o]; rfl
theorem pay_kq {k x} (o : s.core = some k) : Kq s (pay c s k x) := by
  unfold pay; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact Kf.then ⟨by simp only [State.ks, o]; rfl, rfl⟩ fun _ => poll_kq
theorem elim_kq {α} {o : Option α} {a f} (x : Kq s a) (y : ∀ z, Kq s (f z)) : Kq s (o.elim a f) := by cases o; exact x; exact y _
def KS.step (s : KS E) : In E → KS E × List (Out E)
  | .part m b x => s.part m b x | .card m d => s.card m d | .user (.lost m) => ({ s with cards := s.cards.filter (·.1 ≠ m) }, [])
  | .user .found => if E.n = 1 then (s, if s.key.isNone then [.ones] else []) else match s.en.ros with
    | some r => (s, ((List.range E.n).filter fun m => !s.en.seen.contains (toString m)).map (.enrol · r)) | none => ({ s with found := true, parts := [] }, toAll .leaf)
  | _ => (s, [])
theorem keys_kf {k} : Kf ({ s.ks with key := s.ks.key <|> some k }, []) (keys s k) := by
  unfold keys; cases e : s.core <;> simp only [State.ks, e] <;> refine ⟨?_, rfl⟩ <;> simp [State.ks, e, (boot_eq (S := E.sys) ..).1]
theorem user_kq {u} (a : ∀ m, u ≠ .lost m) (b : u ≠ .found) : Kq s (user c s u) := by
  have old : Kq s ((each s.pend { s with ok := c.now / 1000 } (care c)).then (bal c)) := Kf.then ((Kq.each (fun _ _ => care_kq) _).to rfl) fun _ => ⟨rfl, rfl⟩
  cases u <;> simp only [user]
  case found => exact absurd rfl b
  case lost => exact absurd rfl (a _)
  case rescan => split; exact ⟨by simp only [State.ks, Option.map_map]; rfl, rfl⟩; exact ⟨rfl, rfl⟩
  case drop i => cases s.file i <;> exact ⟨rfl, rfl⟩
  case opt => exact side_kq
  case look => exact ⟨rfl, rfl⟩
  case server => exact ⟨rfl, rfl⟩
  all_goals repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact old | contradiction | exact elim_kq (pay_kq (on_cor ‹_›)) fun _ => go_kq (on_cor ‹_›) | exact elim_kq ⟨rfl, rfl⟩ fun _ => go_kq (on_cor ‹_›) | exact elim_kq ⟨rfl, rfl⟩ fun _ => pay_kq (on_cor ‹_›) | skip
  refine ⟨rfl, filter_eq_nil_iff.2 fun x m => ?_⟩; obtain ⟨_, -, m⟩ := mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := mem_map.1 m; nofun
theorem act_kf (i) : Kf (s.ks.step i) (act c s i) := by
  cases i
  case user u =>
    by_cases a : ∃ m, u = .lost m; obtain ⟨_, rfl⟩ := a; exact ⟨rfl, rfl⟩
    by_cases b : u = .found
    · subst b; simp only [act, user, KS.step]; split; (cases e : s.core <;> simp only [State.ks, e] <;> exact ⟨by simp only [State.ks, e], rfl⟩)
      rw [show s.ks.en.ros = s.en.ros from rfl]; cases s.en.ros <;> exact ⟨rfl, all_ky fun _ => rfl⟩
    · have := user_kq (c := c) (s := s) (fun m e => a ⟨m, e⟩) b; cases u <;> first | exact this | exact absurd rfl b | exact absurd ⟨_, rfl⟩ a
  case part m b x =>
    simp only [act, KS.step, KS.part]; show Kf (if !s.found ∨ E.n ≤ m ∨ s.en.ros.isSome ∨ (s.parts.lookup (m, b)).isSome then _ else _) _; split; exact ⟨rfl, rfl⟩
    simp only [show ∀ y, KS.got { s.ks with parts := ((m, b), x) :: s.ks.parts } y = got { s with parts := ((m, b), x) :: s.parts } y from fun _ => rfl]
    cases Option.bind _ _ <;> cases got _ true <;> cases b <;> first | exact ⟨rfl, all_ky fun _ => rfl⟩ | exact ⟨rfl, rfl⟩
  case card m d =>
    simp only [act, KS.step, KS.card]; split; exact ⟨rfl, rfl⟩; split
    · cases e : s.core; rotate_left; simp only [State.ks, e]; exact ⟨by simp [State.ks, e], by simp⟩
      simp only [State.ks, e, Option.map_none, map_cons, length_cons, Option.isSome_none]; split; exact ⟨by simp only [State.ks, e]; rfl, rfl⟩
      cases Option.filter _ _; exact ⟨rfl, rfl⟩; exact keys_kf
    · rw [show s.ks.en = s.en from rfl]; rcases s.en.card E.n E.t (toString m) (E.fit · d) with _ | ⟨_, _ | _⟩; exact ⟨rfl, rfl⟩; exact ⟨by simp [R.then, State.ks], rfl⟩
      exact ⟨keys_kf.1, by simp only [R.then, filter_append, Option.elim, keys_kf.2]; rfl⟩
  case wake => exact Kq.each (fun _ _ => fire_kq) _
  case blocks =>
    simp only [act]; split; exact ⟨rfl, rfl⟩
    rename_i e; obtain ⟨k0, x, y⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨tend_kq.1.trans (by simp only [State.ks, KS.step, (Option.filter_eq_some_iff.1 x).1, Option.map_some, (adopt_eq y).1]), by simp only [R.then, filter_append, tend_kq.2]; split <;> rfl⟩
  case feed =>
    simp only [act]; split; exact ⟨rfl, rfl⟩
    rename_i e; obtain ⟨k0, x, y⟩ := Option.bind_eq_some_iff.1 e; obtain ⟨_, -, y⟩ := Option.bind_eq_some_iff.1 y
    exact Kf.then (tend_kq.to (by simp only [State.ks, (Option.filter_eq_some_iff.1 x).1, Option.map_some, (adopt_eq y).1])) fun _ => ⟨rfl, rfl⟩
  case made => simp only [act]; split; rotate_left; exact ⟨rfl, rfl⟩; cases s.file _ <;> exact elim_kq ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩
  case tip => simp only [act]; split; exact ⟨rfl, rfl⟩; exact Kf.then ⟨rfl, rfl⟩ fun _ => ⟨rfl, no_ky fun _ => rfl⟩
  all_goals simp only [act]; repeat' (first | split | dsimp only)
  all_goals first | exact ⟨rfl, rfl⟩ | exact side_kq | exact poll_kq.to rfl | exact Kf.then ⟨rfl, rfl⟩ fun _ => by first | exact form_kq | exact ⟨rfl, rfl⟩ | (split; exact form_kq; exact ⟨rfl, rfl⟩)
theorem step_kf (i) : Kf (s.ks.step i) (step c s i) := by
  unfold step; refine Kf.then ?_ fun _ => by split <;> exact ⟨rfl, rfl⟩
  refine (fun (u : State E) (e : u.ks = s.ks) => (e ▸ act_kf i : Kf (s.ks.step i) (act c u i))) _ ?_
  split; rotate_left; rfl; simp only [State.ks, Option.map_map]; congr 2; funext k; simp only [Function.comp]; split <;> rfl
/-! The adapter. -/
variable {N : HushGames.Net} {L : Link N E} {g : HushGames.Cfg N} {h : Host L g} {now co} {a : L.Eg → E.A}
def GOut.ky : GOut L → Bool | .ask _ _ (_, .shw ..) | .ask _ _ (_, .press ..) => false | .ask .. | .keep _ => true | _ => false
variable (L g) in
def kout : Out (L.env g) → List (GOut L)
  | .ones => (List.range E.accts).map fun i => .ask 0 0 (g.grp, .one i) | .leaf m => [.ask m 0 (g.grp, .leaf)] | .share m r => [.ask m 0 (g.grp, .share r)] | .enrol m r => [.ask m 0 (g.grp, .enrol r)]
  | .roster r => [.keep (L.ro g.grp r)] | _ => []
/-- b: the host after; its key state is k, os: the new key outputs -/
structure Hk (h b : Host L g) (k : KS (L.env g)) (os : List (Out (L.env g))) : Prop where
  (ks : b.s.ks = k) (out : b.out.filter GOut.ky = h.out.filter GOut.ky ++ os.flatMap (kout L g)) (sub : h.out ⊆ b.out)
  shn : ∀ t a c d e, .show t a c d e ∈ b.out → .show t a c d e ∈ h.out ∨ k.key.isSome
theorem emit_hk (o) : Hk h (h.emit now co a o) h.s.ks ([o].filter (·.ky)) := by
  have pt {l e} (x : l.filter GOut.ky = ([o].filter (·.ky)).flatMap (kout L g)) (y : ∀ t a c d e, .show t a c d e ∈ l → h.s.ks.key.isSome) : Hk h (Host.put { h with e := e } l) h.s.ks ([o].filter (·.ky)) :=
    ⟨rfl, by simp only [Host.put, filter_append, x], subset_append_left .., fun _ _ _ _ _ m => (mem_append.1 m).imp_right (y _ _ _ _ _)⟩
  unfold Host.emit; split
  case h_11 => split; exact ⟨(step_kf (E := L.env g) _).1, by simp [Out.ky], fun _ => id, fun _ _ _ _ _ => .inl⟩; exact ⟨rfl, by simp [Out.ky], fun _ => id, fun _ _ _ _ _ => .inl⟩
  case h_10 => split; exact ⟨rfl, by simp [Out.ky], fun _ => id, fun _ _ _ _ _ => .inl⟩; exact pt (by simp [Out.ky, GOut.ky]) (by simp)
  case h_7 => split <;> exact pt (by simp [Out.ky, GOut.ky]) (by simp)
  case h_12 => exact pt (by simp [Out.ky, GOut.ky]) (by cases e : h.s.core <;> simp [State.ks, e])
  case h_9 => refine pt ?_ ?_ <;> generalize Option.filter _ _ = z <;> cases z <;> simp [Out.ky, GOut.ky]
  case h_16 => exact ⟨rfl, by cases o <;> simp_all [Out.ky], fun _ => id, fun _ _ _ _ _ => .inl⟩
  all_goals exact pt (by simp [Out.ky, GOut.ky, kout]) (by simp)
theorem Hk.trans {b d : Host L g} {k k' o o'} (x : Hk h b k o) (y : Hk b d k' o') (m : k.key.isSome → k'.key.isSome) : Hk h d k' (o ++ o') :=
  ⟨y.ks, by simp [y.out, x.out], x.sub.trans y.sub, fun _ _ _ _ _ u => (y.shn _ _ _ _ _ u).elim (fun u => (x.shn _ _ _ _ _ u).imp_right m) .inr⟩
theorem emits_hk : ∀ (os : List _) (h : Host L g), Hk h (os.foldl (Host.emit · now co a) h) h.s.ks (os.filter (·.ky))
  | [], _ => ⟨rfl, by simp, fun _ => id, fun _ _ _ _ _ => .inl⟩
  | o :: os, h => by have x := emit_hk (h := h) (now := now) (co := co) (a := a) o; have := x.trans (x.ks ▸ emits_hk os _) id; rwa [← filter_append] at this
theorem run_hk (i) : Hk h (h.run now co a i) (h.s.ks.step i).1 (h.s.ks.step i).2 := by
  have x := step_kf (E := L.env g) (c := ⟨now, now, co, a h.e⟩) (s := h.s) i; have := emits_hk (now := now) (co := co) (a := a) (step (E := L.env g) ⟨now, now, co, a h.e⟩ h.s i).2 { h with s := (step (E := L.env g) ⟨now, now, co, a h.e⟩ h.s i).1 }
  rw [x.1, x.2] at this; exact ⟨this.ks, this.out, this.sub, this.shn⟩
theorem Hk.refl : Hk h h h.s.ks [] := ⟨rfl, by simp, fun _ => id, fun _ _ _ _ _ => .inl⟩
theorem Hk.run {b : Host L g} {k i} (x : Hk h b k []) (e : ∀ s : KS (L.env g), s.step i = (s, []) := by exact fun _ => rfl) : Hk h (b.run now co a i) k [] := by
  have := run_hk (h := b) (now := now) (co := co) (a := a) i; rw [e, x.ks] at this; exact x.trans this id
theorem Hk.pre {b d : Host L g} {k o} (x : Hk b d k o) (e : b.out = h.out := by rfl) : Hk h d k o := ⟨x.ks, e ▸ x.out, e ▸ x.sub, e ▸ x.shn⟩
theorem Hk.fold {α} {f : Host L g → α → Host L g} {k} (s : ∀ b y, Hk h b k [] → Hk h (f b y) k []) : ∀ (l : List α) {b}, Hk h b k [] → Hk h (l.foldl f b) k []
  | [], _, x => x | y :: l, b, x => fold s l (s b y x)
theorem lane_hk {m} : Hk h (h.lane now co m) h.s.ks [] := Hk.fold (fun _ _ x => x.run) _ ⟨rfl, by simp [Host.put, GOut.ky], subset_append_left .., fun _ _ _ _ _ m => .inl (by simpa [Host.put] using m)⟩
theorem say_hk {n} : Hk h (h.put [.say n]) h.s.ks [] := ⟨rfl, by simp [Host.put, GOut.ky], subset_append_left .., fun _ _ _ _ _ m => .inl (by simpa [Host.put] using m)⟩
abbrev QIn (L : Link N E) := HushGames.In N (Msg E L.Em) (Gp N × Req E) (Rep E)
inductive Trq (s : KS (L.env g)) : QIn L → KS (L.env g) × List (Out (L.env g)) → Prop
  | same {x} : (∀ m q d y, x ≠ .rep m q (some (.card d, y))) → (∀ m q b d y, x ≠ .rep m q (some (.part b d, y))) → Trq s x (s, [])
  | card {m q d y} : Trq s (.rep m q (some (.card d, y))) (s.card m d)
  | part {m q b d y} : Trq s (.rep m q (some (.part b d, y))) (s.part m b d)
  | lost {i x a hd l} : s.key.isSome → l <+ s.cards → (∀ d ∈ s.cards, hd = [] ∨ d.1 ∈ hd → d ∈ l) → Trq s (.act i x a hd) ({ s with cards := l }, [])
attribute [local irreducible] Host.run Host.lane Host.put in
theorem hstep (x) : ∃ r, Trq h.s.ks x r ∧ Hk h (h.step now co x) r.1 r.2 := by
  unfold Host.step; dsimp only; split
  case h_1 hd =>
    split; rotate_left; exact ⟨_, .same nofun nofun, say_hk⟩
    rename_i e; obtain ⟨k, e, -⟩ := Option.bind_eq_some_iff.1 e; generalize hb : foldl _ _ _ = b
    obtain ⟨l, p, q, z⟩ : ∃ l, l <+ h.s.cards ∧ (∀ d ∈ h.s.cards, hd = [] ∨ d.1 ∈ hd → d ∈ l) ∧ Hk h b { h.s.ks with cards := l } [] := by
      subst hb; generalize hl : filter _ _ = o; have : ∀ d ∈ o, hd ≠ [] ∧ d.1 ∉ hd := fun d m => by have := (mem_filter.1 (hl ▸ m)).2; simpa using this
      clear hl; generalize hb : Host.mk .. = b; have z : ∃ l, l <+ h.s.cards ∧ (∀ d ∈ h.s.cards, hd = [] ∨ d.1 ∈ hd → d ∈ l) ∧ Hk h b { h.s.ks with cards := l } [] := hb ▸ ⟨_, .refl _, fun _ m _ => m, Hk.refl.pre⟩
      clear hb; induction o generalizing b with | nil => exact z | cons y o i => ?_
      obtain ⟨l, p, q, z⟩ := z; refine i (fun d m => this d (mem_cons_of_mem _ m)) _ ⟨l.filter (·.1 ≠ y.1), filter_sublist.trans p, fun d m u => mem_filter.2 ⟨q d m u, ?_⟩, ?_⟩
      · have := this y mem_cons_self; grind
      · have := run_hk (h := b) (now := now) (co := co) (a := (L.ora · [] [] [])) (.user (.lost y.1)); rw [z.ks] at this; exact z.trans this id
    refine ⟨_, .lost (by simp [State.ks, e]) p q, ?_⟩
    generalize hu : Option.getD _ _ = u; have z := z.run (now := now) (co := co) (a := (L.ora · [] [] [])) (i := .user u) fun _ => by subst hu; cases find? _ _ <;> rfl
    split; exact z.run.run; exact z
  case h_2 => refine ⟨_, .same nofun nofun, ?_⟩; cases Option.bind _ _; exact say_hk; exact Hk.refl.run.pre
  case h_4 => exact ⟨_, .same nofun nofun, Hk.fold (fun _ _ x => x.run) _ .refl⟩
  case h_6 => refine ⟨_, .same nofun nofun, ?_⟩; cases h.s.core; exact .refl; exact Hk.refl.run
  case h_7 => exact ⟨_, .part, run_hk _⟩
  case h_8 => exact ⟨_, .card, run_hk _⟩
  all_goals first | exact ⟨_, .same nofun nofun, .refl⟩ | exact ⟨_, .same nofun nofun, Hk.refl.run⟩ | exact ⟨_, .same nofun nofun, lane_hk⟩ | exact ⟨_, .same nofun nofun, lane_hk.run⟩
/-- one step of the linked program -/
structure Qs (s : KS (L.env g)) (y : L.prog.St × List (GOut L)) (r : KS (L.env g) × List (Out (L.env g))) : Prop where
  (st : ∃ b : Host L g, y.1 = ⟨g, b⟩ ∧ b.s.ks = r.1) (out : y.2.filter GOut.ky = r.2.flatMap (kout L g)) (shn : ∀ t a c d e, .show t a c d e ∈ y.2 → r.1.key.isSome)
theorem pstep_q (t co x) : ∃ r, Trq h.s.ks x r ∧ Qs h.s.ks (L.prog.step ⟨g, h⟩ t co x) r :=
  let ⟨r, a, b⟩ := hstep (h := { h with out := [] }) (now := 1000 * t) (co := L.dn co) x; ⟨r, a, ⟨_, rfl, b.ks⟩, b.out, fun _ _ _ _ _ m => (b.shn _ _ _ _ _ m).resolve_left nofun⟩
def ks0 (f : Option E.Ro) (fd : Bool) : KS E := ⟨none, [], .start f, [], fd⟩
theorem boot_ky (fs a r) (n : g.grp.isSome → (L.env g).n ≠ 1) : let f := (r.filter fun x => L.ro g.grp (L.unro x.1) = x.1).map (L.unro ·.1); let fd := r.isNone && g.grp.isSome
    Qs (ks0 (E := L.env g) f fd) (L.prog.boot g fs a r) (ks0 (E := L.env g) f fd, if (L.env g).n = 1 then [.ones] else if fd then toAll .leaf else f.toList.flatMap fun r => toAll (.enrol · r)) := by
  intro f fd; have x := emits_hk (now := 0) (co := E.gen) (a := (L.ora · [] [] [])) (ConsentProgram.start (E := L.env g) (L.load g fs) f).2 { s := (ConsentProgram.start (E := L.env g) (L.load g fs) f).1, e := L.boot g.born a, fs }
  suffices ∀ b : Host L g, L.prog.boot g fs a r = (⟨g, b⟩, b.out) → ∀ h k o, h.out = [] → Hk h b k o → Qs k (L.prog.boot g fs a r) (k, o) by
    refine this _ rfl { s := (ConsentProgram.start (E := L.env g) (L.load g fs) f).1, e := L.boot g.born a, fs } _ _ rfl ?_; show Hk _ (if fd then _ else _) _ _; cases e : fd
    · refine Eq.mp ?_ x; congr 1; simp only [start]; split; rfl; cases f; rfl; simp [toAll, Out.ky]
    · simp only [fd, Bool.and_eq_true, Option.isNone_iff_eq_none] at e; obtain ⟨rfl, e⟩ := e; have y := x.trans (run_hk (now := 0) (co := E.gen) (a := (L.ora · [] [] [])) (.user .found)) nofun
      rw [x.ks] at y; simp only [KS.step, start, if_neg (n e)] at y ⊢; exact y
  intro b e h k o u y; rw [e]; exact ⟨⟨b, rfl, y.ks⟩, by simpa [u] using y.out, fun _ _ _ _ _ m => (y.shn _ _ _ _ _ m).resolve_left (by simp [u])⟩
end LedgerRules.ConsentProgram
