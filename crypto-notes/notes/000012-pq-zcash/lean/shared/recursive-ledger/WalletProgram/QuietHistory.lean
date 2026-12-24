import WalletProgram.RunUniverse
/-! QUIET, servers' clause, for any program: each clean line of a play is a history of the program. -/
namespace LedgerRules.HushGames
open List
variable {N : Net} {P : Prog N}
abbrev Vis (P : Prog N) := List (Nat × (P.Get ⊕ List Nat))
def vis (os : List (Out N P.Get P.Req P.Job)) : Vis P := os.filterMap fun | .get s x => some (s, Sum.inl x) | .serv s x => some (s, .inr (N.size x)) | _ => none
def tokH : In N P.Msg P.Req P.Rep → Option (Tok P) | .net s a b m => some (.net s a b m) | .tick => some .tick | .stale => some .stale | .act _ (.serv s) .. => some (.opt s) | _ => none
def loud (s : P.St) (x : In N P.Msg P.Req P.Rep) (y : P.St × List (Out N P.Get P.Req P.Job)) : Bool := (tokH x).isNone && (!(vis y.2).isEmpty || P.tip y.1 != P.tip s)
abbrev Gb (N : Net) := Option (N.I × Nat × Nat) × Nat
/-- S holds of the states passed; t bounds the clocks read -/
inductive Hist (S : P.St → Prop) (g : Gb N) : P.St → List (Nat × N.I × Tok P) → List (N.I × Vis P) → Nat → Prop
  | new {u me r t co cold y} : y = P.boot ⟨g.1, g.2, u, me⟩ [] P.adv0 r → S y.1 → Hist S g y.1 [(t, co, .boot g.2 u cold)] [(P.tip y.1, vis y.2)] t
  | load {s p d u me r t co cold y} : Hist S g s p d t → y = P.boot ⟨g.1, g.2, u, me⟩ (P.disk s).1 (if cold = true then P.adv0 else (P.disk s).2) r → S y.1 → Hist S g y.1 ((t, co, .boot g.2 u cold) :: p) ((P.tip y.1, vis y.2) :: d) t
  | tok {s p d t co x k y} : Hist S g s p d t → y = P.step s t co x → (if loud s x y then some .start else tokH x) = some k → S y.1 → Hist S g y.1 ((t, co, k) :: p) ((P.tip y.1, vis y.2) :: d) t
  | hush {s p d t co x y} : Hist S g s p d t → y = P.step s t co x → tokH x = none → loud s x y = false → S y.1 → Hist S g y.1 p d t
  | wait {s p d t t'} : Hist S g s p d t → t ≤ t' → Hist S g s p d t'
theorem Hist.mono {S S' : P.St → Prop} (m : ∀ s, S s → S' s) {g s p d t} (h : Hist S g s p d t) : Hist S' g s p d t := by
  induction h with
  | new a b => exact .new a (m _ b) | load _ a b i => exact .load i a (m _ b) | tok _ a b c i => exact .tok i a b (m _ c) | hush _ a b c e i => exact .hush i a b c (m _ e) | wait _ a i => exact .wait i a
/-- any line: states since a boot; b: a loud step was made -/
inductive Since : P.St → Bool → Nat → Prop
  | boot {g f a r t} : Since (P.boot g f a r).1 false t
  | step {s b t co x} : Since s b t → Since (P.step s t co x).1 (b || loud s x (P.step s t co x)) t
  | wait {s b t t'} : Since s b t → t ≤ t' → Since s b t'
def Host.key (h : Host P) := (h.st, h.ln.pub, h.ln.said, h.ln.mix || h.ln.edit, h.began, h.grp, h.born, h.own)
def World.key (w : World P) := (w.hosts.map (·.key), w.snaps, w.now)
variable (E : Env N)
def Clean (w : World P) (o : Option Nat × Nat × Nat) (s : P.St) : Prop := ∃ h ∈ w.snaps, (h.grp, h.born, h.own) = o ∧ h.st = s
def gOf (a : Option Nat) (b : Nat) : Gb N := ((a.bind (E.grps[·]?)).map fun g => (g.label, g.t, g.mem.length), b)
def Lined (w : World P) (k : P.St × List (Nat × N.I × Tok P) × List (N.I × Vis P) × Bool × Bool × Option Nat × Nat × Nat) : Prop :=
  Since k.1 k.2.2.2.2.1 w.now ∧ (k.2.2.2.1 = false → Hist (Clean w k.2.2.2.2.2) (gOf E k.2.2.2.2.2.1 k.2.2.2.2.2.2.1) k.1 k.2.1 k.2.2.1 w.now)
def TW (w : World P) : Prop := (∀ k ∈ w.hosts.map (·.key), Lined E w k) ∧ ∀ h ∈ w.snaps, Lined E w h.key
variable {E} {w v : World P}
theorem Lined.up {k} (h : Lined E w k) (a : w.snaps ⊆ v.snaps) (b : w.now ≤ v.now) : Lined E v k :=
  ⟨.wait h.1 b, fun c => .wait ((h.2 c).mono fun _ ⟨x, m, y⟩ => ⟨x, a m, y⟩) b⟩
theorem TW.of (h : TW E w) (e : v.key = w.key) : TW E v := by
  simp only [World.key, Prod.mk.injEq] at e; have u {k} (x : Lined E w k) : Lined E v k := x.up (by rw [e.2.1]; exact fun _ => id) (Nat.le_of_eq e.2.2.symm)
  exact ⟨fun k m => u (h.1 k (e.1 ▸ m)), fun k m => u (h.2 k (e.2.1 ▸ m))⟩
@[simp] theorem ring_key {g b} : (w.ring g b).key = w.key := by unfold World.ring; split <;> rfl
theorem at_key {i f} (h : ∀ x, (f x).key = x.key) : (w.at i f).key = w.key := by
  simp only [World.key, World.at, Prod.mk.injEq, and_true]; exact ext_getElem? fun j => by simp only [getElem?_map, getElem?_modify]; cases w.hosts[j]? <;> simp; split <;> simp [h]
@[simp] theorem arms_key {i f} : (w.at i fun x => x.arms f).key = w.key := at_key fun _ => rfl
theorem emit_key {i co o} : (emit E i co w o).key = w.key := by
  unfold emit; split; rfl
  cases o <;> dsimp only
  · exact at_key fun _ => by split <;> rfl
  · unfold onSend; refine (at_key fun _ => ?_).trans (Eq.trans (b := World.key (World.ring ..)) rfl (by simp)); rfl
  · have z (u : World P) (r) : World.key { u with recs := r } = u.key := rfl
    unfold onAsk; dsimp only; rw [z]; split
    · refine (at_key fun _ => ?_).trans (by simp); rfl
    · simp
  · simp
  · simp
  · unfold onShow; refine (at_key fun _ => ?_).trans (Eq.trans (b := World.key (World.ring ..)) rfl (by simp)); rfl
  · exact ring_key
theorem emits_key {i co} : ∀ {os} {w : World P}, (foldl (emit E i co) w os).key = w.key | [], _ => rfl | _ :: l, _ => (emits_key (os := l)).trans emit_key
theorem close_tw {i co h old tok os} (t : (∀ g, ∀ k ∈ (w.hosts.map (·.key)).set i g, k = g ∨ Lined E w k) ∧ ∀ h ∈ w.snaps, Lined E w h.key) (l : i < w.hosts.length) : let ld := tok.isNone && (!(vis os).isEmpty || P.tip h.st != old); let k := if ld then some .start else tok
    Since h.st (h.began || ld) w.now → (∀ S : P.St → Prop, (∀ s, Clean w (h.grp, h.born, h.own) s → S s) → S h.st → (h.ln.mix || h.ln.edit) = false →
      Hist S (gOf E h.grp h.born) h.st (k.elim h.ln.pub (fun z => (w.now, co, z) :: h.ln.pub)) (k.elim h.ln.said fun _ => (P.tip h.st, vis os) :: h.ln.said) w.now) → TW E (close E w i co h old tok os) := by
  intro ld k a b
  obtain ⟨g, w0, w1, ce, r, r1, kg⟩ : ∃ (g : Host P) (a b : World P), close E w i co h old tok os = (let u := os.foldl (emit E i co) { a with hosts := b.hosts.set i g }; { u with snaps := u.snaps ++ u.hosts[i]?.toList, files := u.files ++ (P.disk h.st).1 }) ∧
      a.key = w.key ∧ b.key = w.key ∧ g.key = (h.st, k.elim h.ln.pub (fun z => (w.now, co, z) :: h.ln.pub), k.elim h.ln.said (fun _ => (P.tip h.st, vis os) :: h.ln.said), h.ln.mix || h.ln.edit, h.began || ld, h.grp, h.born, h.own) := by
    refine ⟨_, _, _, rfl, by simp, by simp, ?_⟩
    have z {α β} (f : α → β) {x} {y : Tok P → α} : f (k.elim x y) = k.elim (f x) (f <| y ·) := by cases k <;> rfl
    erw [z Host.key]; clear_value k; simp only [ld]; generalize (P.tip h.st == old || _) = y; cases k <;> cases y <;> rfl
  rw [ce]; extract_lets w2
  have e : w2.key = _ := emits_key; simp only [World.key, Prod.mk.injEq, map_set] at e r r1; rw [r1.1, r.2.1, r.2.2] at e
  have hi : w2.hosts[i]?.map (·.key) = some g.key := by rw [← getElem?_map, e.1, getElem?_set_self (by simpa using l)]
  obtain ⟨x, hx, ex⟩ := Option.map_eq_some_iff.1 hi
  have u {k} (z : Lined E w k) : Lined E { w2 with snaps := w2.snaps ++ w2.hosts[i]?.toList, files := w2.files ++ (P.disk h.st).1 } k := z.up (by rw [← e.2.1]; exact subset_append_left ..) (Nat.le_of_eq e.2.2.symm)
  have z : Lined E { w2 with snaps := w2.snaps ++ w2.hosts[i]?.toList, files := w2.files ++ (P.disk h.st).1 } g.key := by
    rw [kg] at ex ⊢; simp only [Host.key, Prod.mk.injEq] at ex; refine ⟨e.2.2 ▸ a, fun c => .wait (b _ ?_ ?_ c) (Nat.le_of_eq e.2.2.symm)⟩
    exact fun _ ⟨y, m, q⟩ => ⟨y, mem_append_left _ (e.2.1 ▸ m), q⟩; exact ⟨x, by simp [hx], by simp only [ex], ex.1⟩
  refine ⟨fun k m => (t.1 _ k (e.1 ▸ m)).elim (· ▸ z) u, fun y m => (mem_append.1 m).elim (fun m => u (t.2 y (e.2.1 ▸ m))) fun m => ?_⟩
  rw [hx] at m; cases mem_singleton.1 m; exact ex ▸ z
theorem feed_tw {i co x} (t : TW E w) : TW E (feed E i co w x) := by
  unfold feed; split; exact t
  rename_i h0 hh; extract_lets _ _ h1; rename_i h _
  have e1 : h1.key = h0.key := by simp only [h1]; split <;> rfl
  have e : h.key = h0.key := by simp only [h]; split <;> exact e1
  have z := t.1 _ (mem_map.2 ⟨_, mem_of_getElem? hh, e.symm⟩)
  refine close_tw (tok := tokH x) ⟨fun _ k m => (mem_or_eq_of_mem_set m).symm.imp_right (t.1 k), t.2⟩ (List.getElem?_eq_some_iff.1 hh).1 (.step z.1) fun S m s c => ?_
  have y := (z.2 c).mono m; cases k : (if loud h.st x (P.step h.st w.now co x) then some Tok.start else tokH x) <;> erw [k]
  · split at k; cases k; exact .hush y rfl k (Bool.eq_false_iff.2 ‹¬_›) s
  · exact .tok y rfl k s
theorem fold_tw {α} {f : World P → α → World P} (h : ∀ w a, TW E w → TW E (f w a)) : ∀ {l w}, TW E w → TW E (foldl f w l) | [], _, t => t | a :: l, w, t => fold_tw h (l := l) (h w a t)
theorem map_key {l : List (Host P)} {f : Host P → Host P} (h : ∀ x, (f x).key = x.key) : (l.map f).map (·.key) = l.map (·.key) := by rw [map_map]; exact map_congr_left fun x _ => h x
theorem answer_key {k co no} : (answer E w k co no).key = w.key := by
  unfold answer; split; rfl; split; rfl
  extract_lets; rename_i v hs; have r : v.key = w.key := by repeat first | exact ring_key | refine ring_key.trans ?_
  rw [← r]; refine Prod.ext ?_ rfl
  simp only [World.key, hs, map_map]; conv => rhs; rw [← zipIdx_map_fst 0 v.hosts, map_map]
  exact map_congr_left fun x _ => by simp only [Function.comp]; split <;> rfl
theorem put_tw {i h} (t : TW E w) (l : Lined E w h.key) : TW E (put w i h) := by
  refine ⟨fun k m => ?_, t.2⟩; simp only [put] at m; split at m
  · rw [map_set] at m; exact (mem_or_eq_of_mem_set m).elim (t.1 k) (· ▸ l)
  · rw [map_append] at m; exact (mem_append.1 m).elim (t.1 k) fun m => mem_singleton.1 m ▸ l
theorem mine_key {c b} : (mine E w c b).key = w.key := by
  unfold mine; extract_lets d up v hs; have r : v.key = w.key := by simp [v]
  rw [← r]; exact Prod.ext (map_key fun _ => by repeat' split
                                                all_goals rfl) rfl
theorem TW.wait (t : TW E w) (d) : TW E { w with now := w.now + d } := ⟨fun k m => (t.1 k m).up (fun _ => id) (Nat.le_add_right ..), fun k m => (t.2 k m).up (fun _ => id) (Nat.le_add_right ..)⟩
theorem pass_tw {i h sl co} (t : TW E w) : TW E (pass E w i h sl co) := by
  unfold pass; extract_lets w1 nw net w2 w3 w5 w4
  have hn (w y) (t : TW E w) : TW E (net w y) := by simp only [net]; split; exact feed_tw t; exact t
  have h2 : TW E w2 := fold_tw hn (hn _ _ ((t.of (v := w1) (by simp only [w1]; split; rfl; exact at_key fun _ => rfl)).of (at_key fun _ => rfl)))
  have h3 : TW E w3 := fold_tw (fun w a t => by
    dsimp only; split; exact t; split; exact t.of (at_key fun _ => rfl); exact feed_tw (t.of answer_key)) h2
  have h4 : TW E w4 := by simp only [w4]; split; exact feed_tw h3; exact feed_tw (feed_tw h3)
  exact (fold_tw (fun _ _ => feed_tw) h4).of (at_key fun _ => by split <;> rfl)
theorem move_tw {m} (t : TW E w) (e : move E w m = some v) : TW E v := by
  cases m <;> simp only [move, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff, Option.ite_none_right_eq_some] at e
  case boot i own grp born upto src adv ro on co =>
    obtain ⟨_, gd, rfl⟩ := e
    have li : i ≤ w.hosts.length := by simp [guard] at gd; exact gd.1
    refine close_tw ⟨fun g k m => ?_, t.2⟩ (by simp only [put]; split <;> simp <;> omega) .boot fun S m s c => ?_
    · simp only [put] at m; split at m
      · rw [map_set, set_set] at m; exact (mem_or_eq_of_mem_set m).symm.imp_right (t.1 k)
      · rw [map_append, set_append_right _ _ (by simp; omega)] at m; exact (mem_append.1 m).symm.imp (fun m => by simpa [show i - w.hosts.length = 0 by omega] using m) (t.1 k)
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false, Option.elim, Bool.or_eq_false_iff] at s c ⊢
    have ad : adv = none ∨ adv = some none := by rcases adv with _ | _ | _ <;> simp_all
    generalize hs : src.getLeft?.bind _ = sn at s c ⊢; cases sn with
    | none => simp only [Option.map_none, Option.filter_none, Option.getD_none, Bool.not_eq_false', isEmpty_iff] at s c ⊢; rw [c.1] at s ⊢; exact .new (by rcases ad with rfl | rfl <;> rfl) s
    | some x =>
      obtain ⟨_, -, u⟩ := Option.bind_eq_some_iff.1 hs; rw [Option.filter_some] at c ⊢; split at c; rotate_left; simp at c
      rename_i q; rw [if_pos q]; simp only [Bool.and_eq_true, beq_iff_eq] at q; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := q
      exact .load (((t.2 x (mem_of_getElem? u)).2 (Bool.or_eq_false_iff.2 ⟨c.1, c.2.1⟩)).mono m) (by rcases ad with rfl | rfl <;> rfl) s
  case image => obtain ⟨s, a, rfl⟩ := e; exact put_tw t (t.2 s (mem_of_getElem? (Option.filter_eq_some_iff.1 a).1))
  case lose => obtain ⟨-, rfl⟩ := e; exact t.of (Prod.ext (map_key fun _ => by split <;> rfl) rfl)
  case wait => exact e ▸ t.wait _
  case act => obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact feed_tw (t.of (by split <;> rfl))
  case drop => obtain ⟨_, -, rfl⟩ := e; exact feed_tw (t.of (Prod.ext (map_key fun _ => rfl) rfl))
  case new => exact e.2 ▸ t.of rfl
  case mean => obtain ⟨_, -, rfl⟩ := e; exact t.of rfl
  case lie => exact e ▸ t.of rfl
  case press => exact e ▸ t.of answer_key
  case reply => obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := e; exact feed_tw t
  case forge => obtain ⟨_, -, _, -, rfl⟩ := e; exact feed_tw t
  case net => exact e.2 ▸ feed_tw t
  case mine => obtain ⟨_, -, _, -, _, -, rfl⟩ := e; exact t.of mine_key
  case pass => obtain ⟨_, -, rfl⟩ := e; exact pass_tw t
  all_goals exact e ▸ feed_tw t
theorem play_tw {U} (p : Play U E w) : TW E w := by
  induction p with | nil => exact ⟨nofun, nofun⟩ | cons _ e _ i => obtain ⟨_, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact (move_tw i (Option.filter_eq_some_iff.1 a).1).of ring_key
/-- a public part that the tokens determine -/
structure Blind (P : Prog N) (S : P.St → Prop) where
  (Pb : Type) (π : P.St → Pb) (ok : Gb N → P.St → Nat → Prop) (up : P.St → Prop)
  boot : ∀ g f a r t, let y := P.boot g f a r; ok (g.grp, g.born) y.1 t ∧ vis y.2 = [] ∧ P.tip y.1 = N.gen
  (step : ∀ {g s t} co x, ok g s t → ok g (P.step s t co x).1 t) (mono : ∀ {g s t t'}, ok g s t → t ≤ t' → ok g s t')
  new : ∀ g g' b u m m' r r', π (P.boot ⟨g, b, u, m⟩ [] P.adv0 r).1 = π (P.boot ⟨g', b, u, m'⟩ [] P.adv0 r').1
  load : ∀ {g g' b s s' t} u m m' r r' (cold : Bool), ok (g, b) s t → ok (g', b) s' t → π s = π s' →
    π (P.boot ⟨g, b, u, m⟩ (P.disk s).1 (if cold then P.adv0 else (P.disk s).2) r).1 = π (P.boot ⟨g', b, u, m'⟩ (P.disk s').1 (if cold then P.adv0 else (P.disk s').2) r').1
  tok : ∀ {g g' s s' t co x x'}, ok g s t → ok g' s' t → π s = π s' → let y := P.step s t co x; let y' := P.step s' t co x'; S y.1 → S y'.1 →
    tokH x = tokH x' → (tokH x = none → loud s x y = true ∧ loud s' x' y' = true) → π y.1 = π y'.1 ∧ P.tip y.1 = P.tip y'.1 ∧ vis y.2 = vis y'.2
  hush : ∀ {g s t co x}, ok g s t → tokH x = none → loud s x (P.step s t co x) = false → π (P.step s t co x).1 = π s
  once : ∀ {g s t co x}, ok g s t → (up s → loud s x (P.step s t co x) = false) ∧ (up s ∨ loud s x (P.step s t co x) = true → up (P.step s t co x).1)
variable {S : P.St → Prop} (B : Blind P S)
theorem Hist.ok {g s p d t} (h : Hist S g s p d t) : B.ok g s t ∧ p ≠ [] := by
  induction h with
  | new a | load _ a => exact ⟨a ▸ (B.boot ⟨g.1, g.2, _, _⟩ ..).1, nofun⟩ | tok _ a _ _ i => exact ⟨a ▸ B.step _ _ i.1, nofun⟩ | hush _ a _ _ _ i => exact ⟨a ▸ B.step _ _ i.1, i.2⟩ | wait _ a i => exact ⟨B.mono i.1 a, i.2⟩
theorem tok_kind {b : Bool} {x : In N P.Msg P.Req P.Rep} {k : Tok P} (e : (if b then some .start else tokH x) = some k) : (∀ a u c, k ≠ .boot a u c) ∧ (k = .start ↔ b = true) := by
  cases b; rotate_left; cases e; exact ⟨nofun, by simp⟩
  unfold tokH at e; simp only [Bool.false_eq_true, ite_false] at e; split at e <;> cases e <;> exact ⟨nofun, by simp⟩
theorem Hist.det {g s p d t} (h : Hist S g s p d t) : ∀ {g' s' p' d' t'}, Hist S g' s' p' d' t' → p = p' → B.π s = B.π s' ∧ d = d' := by
  induction h with
  | hush h a b c _ i => intro _ _ _ _ _ h' e; subst a; rw [B.hush (h.ok B).1 b c]; exact i h' e
  | wait _ _ i => exact i
  | new a =>
    intro g' _ _ _ _ h' e; induction h' with
    | hush h a b c _ i => subst a; rw [B.hush (h.ok B).1 b c]; exact i e | wait _ _ i => exact i e
    | load h | tok h => exact absurd (cons.inj e).2.symm (h.ok B).2
    | new b => simp only [cons.injEq, Prod.mk.injEq, Tok.boot.injEq] at e; obtain ⟨⟨-, -, e, rfl, -⟩, -⟩ := e; subst a b; rw [← e]; exact ⟨B.new .., by simp only [(B.boot _ _ _ _ 0).2]⟩
  | load h0 a _ j =>
    intro g' _ _ _ _ h' e; induction h' with
    | hush h a b c _ i => subst a; rw [B.hush (h.ok B).1 b c]; exact i e | wait _ _ i => exact i e
    | new => exact absurd (cons.inj e).2 (h0.ok B).2
    | tok _ _ k => exact absurd (Prod.mk.inj (Prod.mk.inj (cons.inj e).1).2).2.symm ((tok_kind k).1 _ _ _)
    | load h b =>
      simp only [cons.injEq, Prod.mk.injEq, Tok.boot.injEq] at e; obtain ⟨⟨rfl, -, e, rfl, rfl⟩, q⟩ := e; subst a b; obtain ⟨g1, g2⟩ := g'; cases e
      exact ⟨B.load _ _ _ _ _ _ (h0.ok B).1 (h.ok B).1 (j h q).1, by simp only [(B.boot _ _ _ _ 0).2, (j h q).2]⟩
  | tok h0 a k s0 j =>
    intro g' _ _ _ _ h' e; induction h' with
    | hush h a b c _ i => subst a; rw [B.hush (h.ok B).1 b c]; exact i e | wait _ _ i => exact i e
    | new => exact absurd (cons.inj e).2 (h0.ok B).2
    | load => exact absurd (Prod.mk.inj (Prod.mk.inj (cons.inj e).1).2).2 ((tok_kind k).1 _ _ _)
    | tok h b k' s1 =>
      simp only [cons.injEq, Prod.mk.injEq] at e; obtain ⟨⟨rfl, rfl, rfl⟩, q⟩ := e; subst a b; have u := (tok_kind k).2.symm.trans (tok_kind k').2
      have z := B.tok (h0.ok B).1 (h.ok B).1 (j h q).1 s0 s1 (by split at k <;> split at k' <;> simp_all [loud]) (fun n => by split at k <;> simp_all)
      exact ⟨z.1, by rw [z.2.1, z.2.2, (j h q).2]⟩
theorem Since.up {s b t} (h : Since s b t) : (∃ g, B.ok g s t) ∧ (b = true → B.up s) := by
  induction h with
  | boot => exact ⟨⟨_, (B.boot ..).1⟩, nofun⟩ | wait _ a i => exact ⟨i.1.imp fun _ x => B.mono x a, i.2⟩
  | step _ i => obtain ⟨⟨g, o⟩, u⟩ := i; exact ⟨⟨g, B.step _ _ o⟩, fun c => (B.once o).2 ((Bool.or_eq_true_iff.1 c).imp_left u)⟩
include B in
/-- The SERVERS' clause of QUIET: clean lines with equal public inputs said the same; a host is loud unasked once a life -/
theorem servers_quiet (t : TW E w) (c : ∀ {o g s p d n}, Hist (Clean w o) g s p d n → Hist S g s p d n) : (∀ a ∈ w.snaps, ∀ b ∈ w.snaps, (a.ln.mix || a.ln.edit) = false → (b.ln.mix || b.ln.edit) = false → a.ln.pub = b.ln.pub → a.ln.said = b.ln.said) ∧
    ∀ h ∈ w.hosts, h.began = true → ∀ co x, loud h.st x (P.step h.st w.now co x) = false :=
  ⟨fun a m b n x y e => ((c ((t.2 a m).2 x)).det B (c ((t.2 b n).2 y)) e).2, fun _ m b _ _ => let ⟨⟨_, o⟩, u⟩ := (t.1 _ (mem_map_of_mem m)).1.up B; (B.once o).1 (u b)⟩
end LedgerRules.HushGames
#print axioms LedgerRules.HushGames.servers_quiet
#print axioms LedgerRules.HushGames.play_tw
