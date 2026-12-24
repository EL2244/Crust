import WalletProgram.IssuedCards
import WalletProgram.DeviceAsks
import LedgerRules.WholePressSolo
import LedgerRules.SafeEndStatement
/-! LawL's device part on the recursive net, for any program whose device is SingleDevice.device. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.ChainCircuits.SingleDevice LedgerRules.Safe
variable (S : Setup)
def txK : SingleDevice.Ask → W4 × Int | .press _ _ _ q _ => (q.hd.m S.o S.b0.par, toInt q.hd.vbal) | .lane _ _ l => ((l.x.head S.c).1, 0) | _ => (.z, 0)
def zOf : SingleDevice.Ask → Option Text | .shwL _ _ z _ | .join _ z => z | a => a.lq.bind (·.z)
def tOf : SingleDevice.Ask → Nat | .join R _ => R.t.toNat | a => (a.card.map (·.1.t.toNat)).getD 0
abbrev dv (occ) (s : W4) (a : U × SingleDevice.Ask) := SingleDevice.device S.net S.o S.T (fun _ => KL S) S.c occ s.toNat a.1 a.2
variable {S} (P : Prog (net S))
structure Fits (q : P.Req) (a : SingleDevice.Ask) (y : P.Rep × Sigs W4) (r : Ans) : Prop where
  tags : ∀ k ∈ a.card, k.1.n < 256 → k.1.place < 256 → ∃ w, (w, k.2) ∈ P.tags q ∧ ∀ s, mac S s w = k.1.tag S.o S.b0.d (sd S s)
  gave : ∀ t ∈ P.gave y.1, ∃ k, r = .card (k, t)
  ros : ∀ R z, a = .join R z → (P.ros q).map (many S) = some (many S (R, z))
  text : ∀ z ∈ zOf a, z = ⟨1, tOf a, 0, 0, z.keys⟩
  lq : ∀ l ∈ a.lq, l.z.isSome
  sigs : ∀ g ∈ y.2, ∃ ps ls, r = .sigs ps ls ∧ P.about q = (txK S a).1 ∧ (g ∈ ps ∨ ∃ e ∈ ls, ∃ l ∈ a.lq, ∃ w ∈ laneMsg S.c l.y l.x (txK S a).1 (txK S a).2 e.1.2, g = (.ofNat e.1.1, .ofNat w))
structure DSpec where
  (ask : P.Req → W4 → U × SingleDevice.Ask) (occ : W4 → P.Req → W4 → Card W4 → SReq W4 → Bool)
  dev : ∀ {s q co pg y}, P.dev s q co = some (pg, y) → ∃ r, dv S (occ s q) s (ask q co) = some (pg.1, r) ∧ Fits P q (ask q co).2 y r
variable (S) in
def ac1 (s : W4) (i : Nat) : Ac := ⟨s, card1 S.o (KL S) S.b0.d (sd S s) (S.o.num i) (.ofNat S.b0.alg), [KL S (ChainCircuits.sub S.o (sd S s) 0 [S.o.num i])], [], (single S.net s.toNat (S.o.num i)).keys⟩
variable (S) in
def acN (s : W4) (R : Roster W4) (z : Option Text) : Ac := ⟨s, R.card S.o (KL S) S.b0.d (sd S s), R.ks, R.cs, if R.lz = .z then [] else z.toList.flatMap (·.keys)⟩
variable {P} (V : DSpec P) (F : Fam S.o S.b0.par S.Hs) (G : Env (net S)) (Y : Lst P)
def asks : List (W4 × SingleDevice.Ask) := Y.rq.flatMap fun q => G.seeds[q.1]?.toList.flatMap fun s => Y.word.map fun co => (s, (V.ask q.2 co).2)
def acs : List Ac := G.seeds.flatMap (fun s => (range S.T.cap).map (ac1 S s)) ++ (asks V G Y).filterMap fun | (s, .join R z) => some (acN S s R z) | _ => none
def keysK : List Key := (acs V G Y).map (·.key S)
open Classical in
noncomputable def quoK (k : Key) : Quo W4 := (((acs V G Y).find? fun x => decide (x.Ok S ∧ x.key S = k)).map (·.quo S)).getD ⟨0, [], .z⟩
def OwnK (p : Nat) (k : Key) (j : Nat) : Prop := ∃ x ∈ acs V G Y, x.Ok S ∧ G.seeds[p]? = some x.s ∧ x.key S = k ∧ x.c.place = j
def askC (xs : List Ac) (s : W4) (a : SingleDevice.Ask) : Cs :=
  { D := a.card.toList.flatMap (cardC S s ·.1) ++ match a with | .press k _ _ q _ => (0 :: S.rowFrom).flatMap fun t => devC (F.N t).sc (k.avk S.o S.b0.d (sd S s)) q | _ => []
    B := a.lq.toList.flatMap fun l => let e := (l.x.tx S.c l.y (txK S a).1 (txK S a).2 0).eff
      cSec S.c ((l.y, false, l.x), txK S a) ++ (Lane.cMu S.c.P e ++ (Lane.hMu S.c.P e).toList.flatMap fun mu => xs.map fun x => (Lane.tMsg, [mu, x.lam S]))
    X := (zOf a).toList.map fun z => ln 19 (z.less ++ z.keys) }
def callsK : Cs := .join ((acs V G Y).map (·.calls S) ++ (asks V G Y).map fun a => askC F (acs V G Y) a.1 a.2)
/-- beside OkSetup: lane keys are words; every row is one of F's -/
structure DOk : Prop where (ok : OkSetup S) (pk : ∀ a b, TransparentLane.pkOf S.net a b < 2 ^ 256) (row : ∀ b ∈ S.T.rows, ∃ t ∈ 0 :: S.rowFrom, b.par = upP S.b0.par (F.p t))
variable {V F G Y} (O : DOk F)
variable (S) in
def Rd (pg : Screen × List W4) : Scr W4 → Prop
    | .pay z _ => pg.1.kind < 2 ∧ ∃ l t n, pg.1.pages.head? = some (.pg (.acct z.src l t n)) ∧ z.lab = some (n == 1, if n == 1 then l else z.src)
    | .addr a f x b => ∃ l t n, b = (n == 1, if n == 1 then l else a) ∧ (pg.1.kind = 2 ∧ pg.1.pages = [.pg (.acct a l t n), .inf .addr f []] ∧ x = pg.2 ∨ pg.1.pages = [.pg (.acct a l t n)] ∧ f = fpOf S x ∧
        (pg.1.kind = 3 ∧ x = pg.1.told.map .ofNat ∨ pg.1.kind = 4 ∧ x = (0 :: pg.1.told.drop 2).map .ofNat))
    | .view _ => pg.1.kind = 5 | .part _ => pg.1.kind = 6 ∨ pg.1.kind = 7 | .one i a => pg.1.kind = 8 ∧ ∃ l, pg.1.pages = [.pg (.acct a l 1 1)] ∧ i = l.toNat
    | .enrol l a t n => pg.1.kind = 9 ∧ pg.1.pages = [.pg (.acct a l t n)]
theorem read_inv {pg s} (h : read S pg = some s) : Rd S pg s := by
  unfold read at h; dsimp only at h; split at h <;> (try split at h) <;> (try split at h) <;> (try simp only [Option.map_eq_some_iff] at h) <;> first | (cases h <;> simp_all [Rd]; done) | (obtain ⟨_, _, rfl⟩ := h; simp_all [Rd])
include O
theorem DOk.num (n : Nat) (h : n < 2 ^ 256) : S.o.num n = .ofNat n := by rw [O.ok.num.1]; exact congrArg W4.ofNat (by omega)
theorem DOk.pre : Pre S := ⟨fun a b x y e => by rw [O.num a x, O.num b y] at e; rw [← W4.toNat_ofNat x, e, W4.toNat_ofNat y], O.ok.size.2, O.pk⟩
theorem DOk.z : zero S.o = .z := O.num 0 (by decide)
theorem DOk.b0 : S.b0 ∈ S.T.rows := mem_of_head? O.ok.tab.2.1
theorem DOk.same {br b} (m : S.T.at? br = some b) : b.d = S.b0.d ∧ b.alg = S.b0.alg := by
  have v := O.ok.tab.1; simp only [Table.ok, Bool.and_eq_true, all_eq_true, beq_iff_eq] at v
  have := (v.2.1.1.1.1 b (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 m).1) _ O.b0).1.1.1.1.1; exact this.symm
theorem okAcct {s i} (h : i < S.T.cap) : (ac1 S s i).Ok S ∧ (ac1 S s i).key S = one S s i :=
  ⟨⟨rfl, rfl, ⟨Nat.le_refl 1, Nat.two_pow_pos _⟩, rfl, rfl, fun _ => ⟨rfl, by simp [ac1, single], forall_mem_singleton.2 (O.pk ..), rfl⟩, fun _ => ⟨rfl, rfl, nofun, i, h, rfl⟩, nofun⟩, by
    rw [one, enrol1, ite_eq_left (by have := O.ok.tab.2.2.2.2; simp; omega)]; rfl⟩
theorem okN {s R z b y} (d : b.d = S.b0.d) (t : ∀ x ∈ z, x = ⟨1, R.t.toNat, 0, 0, x.keys⟩) (h : Inv S.net S.o S.T (KL S) S.c s.toNat b y (.join R z)) : (acN S s R z).Ok S ∧ (acN S s R z).key S = many S (R, z) := by
  obtain ⟨l, ⟨r, c⟩, -⟩ := h; simp only [Roster.cks, d, all_cons, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c; obtain ⟨⟨⟨⟨⟨⟨-, c1⟩, -⟩, c2⟩, c3⟩, c4⟩, -, c5, -⟩ := c
  have i := c4 ▸ (List.getElem?_eq_some_iff.1 c5).1; have o : R.ks[_]? = _ := List.getElem?_eq_some_iff.2 ⟨i, getElem_idxOf i⟩; rw [O.z] at l
  by_cases e : R.lz = .z
  · exact ⟨⟨rfl, rfl, ⟨c2, c3⟩, o, rfl, fun n => (n (ite_eq_left e)).elim, nofun, fun _ => ⟨c1, rfl, c5, by rw [ite_eq_left (show (acN S s R z).zk = [] from ite_eq_left e)]; exact e⟩⟩, by simp [Ac.key, acN, many, e]; exact ⟨rfl, rfl, rfl⟩⟩
  replace l := l.resolve_left e; obtain ⟨x, m, l⟩ := l; cases m; have t := t x rfl; generalize x.keys = k at t; subst t
  simp only [lzRead, lzOk, O.ok.lane.2.1, O.ok.lane.2.2.2, hB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, and_true] at l
  obtain ⟨-, ⟨⟨⟨⟨_, ⟨b, rfl⟩, j⟩, -⟩, n⟩, u⟩, v⟩ := l; have z : (acN S s R (some ⟨1, R.t.toNat, 0, 0, k⟩)).zk = k := by simp [acN, e]
  have ne : k ≠ [] := by rintro rfl; cases v
  have j : R.lz = Text.lz S.net ⟨1, R.t.toNat, 0, 0, k⟩ := by rw [Text.lz, ite_eq_left b]; exact j.symm
  refine ⟨⟨rfl, rfl, ⟨c2, c3⟩, o, rfl, fun _ => ?_, nofun, fun _ => ⟨c1, rfl, c5, ?_⟩⟩, ?_⟩
  · rw [z]; exact ⟨n, u, fun w m => of_decide_eq_true (all_eq_true.1 b w (mem_append_right _ m)), v.trans (by simp only [Text.less, n]; rfl)⟩
  · rw [Ac.tx, z, ite_eq_right ne]; exact ⟨j, e⟩
  · rw [Ac.key, Ac.tx, z, ite_eq_right ne, many, Option.filter_some, ite_eq_left (by simp [e, ← j])]; rfl
variable {U : Univ P} (I : U.In Y) {a : Cs} (g : Good S a) (sb : (callsK V F G Y).Sub a)
omit O in include I in
theorem drew {p q s y} (h : Drew0 U G p q s y) : ∃ w ∈ G.seeds[p]?, ∃ co pg r, P.dev w q co = some (pg, y) ∧ read S pg = some s ∧ (w, (V.ask q co).2) ∈ asks V G Y ∧ dv S (V.occ w q) w (V.ask q co) = some (pg.1, r) ∧ Fits P q (V.ask q co).2 y r :=
  let ⟨u, w, m, co, pg, c, d, e⟩ := h; let ⟨r, f⟩ := V.dev d
  ⟨w, m, co, pg, r, d, e, mem_flatMap.2 ⟨_, I.rq u, mem_flatMap.2 ⟨w, Option.mem_toList.2 m, mem_map_of_mem (I.word c)⟩⟩, f⟩
omit O in
theorem in1 {p : Nat} {w i} (m : G.seeds[p]? = some w) (h : i < S.T.cap) : ac1 S w i ∈ acs V G Y := mem_append_left _ (mem_flatMap.2 ⟨w, mem_of_getElem? m, mem_map_of_mem (mem_range.2 h)⟩)
include I
/-- a card in a reply, or an enrolment drawn, is an Ac's -/
theorem card_ac {p q s y} (h : Drew0 U G p q s y) (c : P.gave y.1 ≠ [] ∨ s matches .enrol ..) : ∃ x ∈ acs V G Y, x.Ok S ∧ G.seeds[p]? = some x.s ∧ (∀ t ∈ P.gave y.1, t = x.c.tag S.o S.b0.d (sd S x.s)) ∧
    ∀ l a t n, s = .enrol l a t n → (P.ros q).map (many S) = some (x.key S) ∧ l = x.c.label ∧ a = (x.key S).au ∧ t = (x.key S).t ∧ n = x.ks.length := by
  obtain ⟨w, m, co, pg, r, -, e, i, d, f⟩ := drew (V := V) I h; obtain ⟨b, mb, v⟩ := SingleDevice.inv d; obtain ⟨e1, e2⟩ := O.same mb; have e := read_inv e
  have k : pg.1.kind = 9 ∨ ∃ k, r = .card k := c.symm.imp (fun c => by cases s <;> first | exact e.1 | cases c) fun c => let ⟨_, m⟩ := exists_mem_of_ne_nil _ c; let ⟨_, u⟩ := f.gave _ m; ⟨_, u⟩
  have k := SingleDevice.card_inv d k; rcases k with ⟨_, k⟩ | ⟨_, _, k⟩ <;> rw [k] at i f v
  · obtain ⟨u, -, v⟩ := v; rw [e1, e2] at v; replace v := Prod.mk.inj v; obtain ⟨v, rfl⟩ := v
    exact ⟨_, in1 m u, (okAcct O u).1, m, fun t z => let ⟨_, z⟩ := f.gave t z; by cases z; rfl, by rintro _ _ _ _ rfl; rw [Rd, v] at e; cases e.1⟩
  · obtain ⟨u, k'⟩ := okN O e1 f.text v; obtain ⟨-, -, v⟩ := v; rw [e1] at v; replace v := Prod.mk.inj v; obtain ⟨v, rfl⟩ := v
    exact ⟨_, mem_append_right _ (mem_filterMap.2 ⟨_, i, rfl⟩), u, m, fun t z => let ⟨_, z⟩ := f.gave t z; by cases z; rfl, by rintro _ _ _ _ rfl; rw [Rd, v] at e; cases e.2; exact ⟨k' ▸ f.ros _ _ rfl, rfl, rfl, rfl, rfl⟩⟩
theorem hon_ac {k} (h : Hon U G k) : ∃ x ∈ acs V G Y, x.Ok S ∧ x.key S = k ∧ (x.c.single = true ∨ x.c.label ∈ G.grps.map (·.label)) := by
  cases h with
  | one m u => obtain ⟨_, m⟩ := getElem?_of_mem m; exact ⟨_, in1 m u, (okAcct O u).1, (okAcct O u).2, .inl rfl⟩
  | many d y r => obtain ⟨x, m, o, -, -, e⟩ := card_ac (V := V) O I d.1 (.inr rfl); replace e := e _ _ _ _ rfl; obtain ⟨e, rfl, -⟩ := e; rw [r] at e; obtain ⟨_, u, v, -⟩ := y
                  exact ⟨x, m, o, (Option.some.inj e).symm, .inr (mem_map.2 ⟨_, u, v⟩)⟩
omit O I in include sb in
theorem acS {x} (m : x ∈ acs V G Y) : (x.calls S).Sub a := sb.of_join (mem_append_left _ (mem_map_of_mem m))
omit O I in include sb in
theorem askS {x} (m : x ∈ asks V G Y) : (askC F (acs V G Y) x.1 x.2).Sub a := sb.of_join (mem_append_right _ (mem_map_of_mem (f := fun a : W4 × SingleDevice.Ask => askC F (acs V G Y) a.1 a.2) m))
include g sb
omit I in
theorem quo_ac {x} (m : x ∈ acs V G Y) (o : x.Ok S) : quoK V G Y (x.key S) = x.quo S := by
  classical
  unfold quoK; cases e : find? _ _
  · exact (find?_eq_none.1 e x m (by simp [o])).elim
  · have := find?_some e; have := of_decide_eq_true this; exact (key_eq g O.pre (acS sb (mem_of_find?_eq_some e)) (acS sb m) this.1 o (congrArg _ this.2)).2.1
theorem hon_ok {k} (h : Hon U G k) : k ∈ keysK V G Y ∧ KeyOk S a k (quoK V G Y k) := by
  obtain ⟨x, m, o, rfl, -⟩ := hon_ac (V := V) O I h; rw [quo_ac O g sb m o]; exact ⟨mem_map_of_mem m, key_ok O.pre (acS sb m) o⟩
theorem law_avk {k k'} (h : Hon U G k) (h' : Hon U G k') (e : k.au = k'.au) : k = k' := by
  obtain ⟨x, m, o, rfl, -⟩ := hon_ac (V := V) O I h; obtain ⟨y, n, u, rfl, -⟩ := hon_ac (V := V) O I h'; exact (key_eq g O.pre (acS sb m) (acS sb n) o u e).1
omit I in
theorem law_one {p w i} (m : G.seeds[p]? = some w) (h : i < S.T.cap) : (one S w i).t = 1 ∧ (quoK V G Y (one S w i)).ks.length = 1 ∧ OwnK V G Y p (one S w i) 0 := by
  obtain ⟨o, k⟩ := okAcct O (s := w) h; refine ⟨k ▸ rfl, by rw [← k, quo_ac O g sb (in1 m h) o]; rfl, _, in1 m h, o, m, k, rfl⟩
theorem law_many {p q l v t n y} (h : Drew U G p q (.enrol l v t n) y) : ∃ R, P.ros q = some R ∧ (many S R).au = v ∧ (many S R).t = t ∧ (quoK V G Y (many S R)).ks.length = n ∧ ∃ j, OwnK V G Y p (many S R) j := by
  obtain ⟨x, m, o, w, -, e⟩ := card_ac (V := V) O I h.1 (.inr rfl); replace e := e _ _ _ _ rfl; obtain ⟨e, -, rfl, rfl, rfl⟩ := e; obtain ⟨R, r, e⟩ := Option.map_eq_some_iff.1 e
  exact ⟨R, r, by rw [e], by rw [e], by rw [e, quo_ac O g sb m o]; rfl, _, x, m, o, w, e.symm, rfl⟩
omit O I g sb in
theorem seed_p (w : G.wf) {p p' : Nat} {s} (u : G.seeds[p]? = some s) (v : G.seeds[p']? = some s) : p = p' := by
  simp only [Env.wf, Bool.and_eq_true, decide_eq_true_eq] at w; exact (getElem?_inj (List.getElem?_eq_some_iff.1 u).1 w.1.1.1).1 (u.trans v.symm)
theorem law_own (w : G.wf) {p p' k j} (h : Hon U G k) (u : OwnK V G Y p k j) : j < (quoK V G Y k).ks.length ∧ (OwnK V G Y p' k j → p = p') ∧
    ∀ vk, At (quoK V G Y k) k j vk → ∃ s ∈ G.seeds, mine S s (G.grps.map (·.label)) vk = true := by
  obtain ⟨x, m, o, s, rfl, rfl⟩ := u; obtain ⟨y, n, v, e, l⟩ := hon_ac (V := V) O I h; rw [quo_ac O g sb m o]; obtain ⟨-, -, e1, e2, -⟩ := key_eq g O.pre (acS sb n) (acS sb m) v o (congrArg _ e); rw [e1, e2] at l
  refine ⟨(List.getElem?_eq_some_iff.1 o.own).1, fun ⟨z, n, v, t, e, j⟩ => ?_, fun vk t => ⟨_, mem_of_getElem? s, ?_⟩⟩
  · have k := congrArg Quo.ks (key_eq g O.pre (acS sb n) (acS sb m) v o (congrArg _ e)).2.1; have := v.own; rw [j, show z.ks = x.ks from k, o.own] at this
    exact seed_p w s ((seed_eq g O.pre (acS sb m) (acS sb n) (leaf_eq g O.pre (acS sb m) (acS sb n) (congrArg Prod.fst (Option.some.inj this)))).1 ▸ t)
  simp only [mine, seeds, labs, Bool.or_eq_true, any_eq_true, mem_append, mem_map, mem_flatMap, mem_range, beq_iff_eq]; have b := o.le
  refine (at_own o t).imp (fun e => ⟨x.seed S, ?_, .inl e.symm⟩) fun e => ⟨x.lb S, ?_, by rw [e.2, W4.toNat_ofNat (O.pk ..)]⟩ <;> cases c : x.c.single
  · exact .inr ⟨_, mem_map.1 (l.resolve_left (by simp [c])), by simp [Ac.seed, Card.seed, c]⟩
  · obtain ⟨-, -, -, i, u, v⟩ := o.one c; exact .inl ⟨i, u, by simp [Ac.seed, Card.seed, c, v]⟩
  · exact .inr ⟨_, mem_map.1 (l.resolve_left (by simp [c])), _, by omega, _, by omega, rfl⟩
  · obtain ⟨t, n, -, i, u, v⟩ := o.one c; exact .inl ⟨i, u, by rw [Ac.lb, t, n, v]; rfl⟩
/-- a card that passes is one that this device gave; the text that it reads is the account's -/
theorem card_tie {p q s y w co pg} (h : Drew U G p q s y) (m : G.seeds[p]? = some w) (c : U.word co) (d : P.dev w q co = some (pg, y)) {k} (e : (V.ask q co).2.card = some k) : ∃ x ∈ acs V G Y, x.Ok S ∧ x.s = w ∧
    k.1 = { x.c with vr := k.1.vr } ∧ k.1.view S.o (sd S w) = x.vr S ∧ k.1.avk S.o S.b0.d (sd S w) = (x.key S).au ∧ pg.1.pages.head? = some (banner S.o S.b0.d (sd S w) k.1) ∧
    ∀ z ∈ zOf (V.ask q co).2, ∀ Q d t, text S.net S.o Q d w.toNat k.1 k.2 (some z) = some t → t = x.tx ∧ x.zk ≠ [] := by
  obtain ⟨r, v, f⟩ := V.dev d; have A := askS sb (x := (w, _)) (mem_flatMap.2 ⟨_, I.rq h.1.1, mem_flatMap.2 ⟨w, Option.mem_toList.2 m, mem_map_of_mem (I.word c)⟩⟩)
  obtain ⟨s1, s2, -⟩ := SingleDevice.card_small v e; obtain ⟨b, mb, t, bn⟩ := SingleDevice.tag_inv v e; rw [(O.same mb).1] at t bn; obtain ⟨l, l1, l2⟩ := f.tags k e s1 s2
  obtain ⟨_, _, _, u, -, -, j⟩ := h.2 _ l1 w m (t.trans (l2 w).symm); obtain ⟨x, n, o, i, z, -⟩ := card_ac (V := V) O I u (.inl (ne_nil_of_mem j)); cases m.symm.trans i; have := small O.pre o
  obtain ⟨k1, k2⟩ := tag_eq g O.pre (fun _ u => A.D (mem_append_left _ (mem_flatMap.2 ⟨k, Option.mem_toList.2 e, u⟩))) (inC (acS sb n)) (by omega) (t.symm.trans (z _ j))
  refine ⟨x, n, o, rfl, k1, k2, by rw [Card.avk, k2, k1]; rfl, bn, fun z u Q d t c => ?_⟩
  have := mem_append_right (a.list.take 0) (mem_append_right _ (A.X (mem_map_of_mem (Option.mem_toList.2 u))) : _ ∈ a.list); have j := f.text z u
  rw [show tOf _ = k.1.t.toNat by revert e; cases (V.ask q co).2 <;> rintro ⟨⟩ <;> rfl] at j; rw [j] at c this; exact text_tie g O.pre (acS sb n) o k1 this c
omit O I g sb in
theorem sigs_inv {occ w A pg ps ls} (h : dv S occ w A = some (pg, .sigs ps ls)) : ∃ k ∈ A.2.card, pg.kind < 2 ∧ (∀ e ∈ ps, ∃ ys q l o, A.2 = .press k.1 k.2 ys q l ∧ ∃ B ∈ S.T.rows, ∃ d, (∃ b ∈ S.T.at? q.hd.branch, b.d = d) ∧
      ChainCircuits.sign S.o B.par byWord (fun _ _ => true) (k.1.avk S.o d (sd S w)) q = some o ∧ q.tau = none ∧ e = (k.1.key, q.msg S.o B.par)) ∧
    ∀ e ∈ ls, ∀ l ∈ A.2.lq, ∃ Q d, ∃ t ∈ text S.net S.o Q d w.toNat k.1 k.2 l.z, e.1.1 = t.keys.getD k.1.place 0 ∧ e.1.2 ∈ (view S.net S.o t (k.1.view S.o (sd S w))).leaves.map (lw S.net) := by
  have r {b k en v m c s} {l : Lq} (h : l.run S.net S.o S.T S.c w.toNat b k en v m c = some s) : ∀ e ∈ s.2, ∃ Q d, ∃ t ∈ text S.net S.o Q d w.toNat k en l.z, e.1.1 = t.keys.getD k.place 0 ∧
      e.1.2 ∈ (view S.net S.o t (k.view S.o (sd S w))).leaves.map (lw S.net) := fun e u => by
    obtain ⟨t, c, d⟩ := Option.bind_eq_some_iff.1 h; replace d := (Option.filter_eq_some_iff.1 d).1; obtain ⟨⟨i, j⟩, -⟩ := (devLane_signs d).2 e u
    refine ⟨b.par, b.d, t, ?_, i, let ⟨_, x, y, _⟩ := j; mem_map.2 ⟨_, x, y.symm⟩⟩; unfold Lq.text at c; split at c; swap; exact c
    rename_i n; simp only [Bool.and_eq_true, List.isEmpty_iff] at n; cases m <;> simp [devLane, n.2, Option.bind_eq_some_iff] at d <;> obtain ⟨-, rfl⟩ := d <;> cases u
  obtain ⟨br, A⟩ := A; obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases A <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, exists_false, SingleDevice.Ans.sigs.injEq] at h
  · obtain ⟨-, -, z, c, t, d, rfl, rfl, rfl⟩ := h; refine ⟨_, rfl, Nat.two_pos, fun e u => ?_, fun e u l m => ?_⟩
    · obtain ⟨-, -, -, -, -, wh, -⟩ := Table.press_inv c; obtain ⟨b, mb, c⟩ := Option.bind_eq_some_iff.1 c; obtain ⟨B, m, c⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 c).1
      replace m := mem_map.1 (mem_of_find?_eq_some m); obtain ⟨B, m, rfl⟩ := m; simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at c; obtain ⟨-, -, y, f, _, -, rfl⟩ := c
      have f := (pressN_inv _ _ _ _ _ B.on (pressL_inv _ _ _ _ _ (B.on _) (pressF_whole B.on f wh)).1).1
      simp only [ChainCircuits.press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at f; obtain ⟨-, -, _, -, -, -, o, s, -, -, f⟩ := f
      refine ⟨_, _, _, o, rfl, B, m, _, ⟨b, mb, rfl⟩, s, ?_⟩; rw [← f] at u; cases (Option.ite_none_right_eq_some.1 s).2; obtain ⟨_, i, rfl⟩ := mem_map.1 u
      split at i; cases mem_singleton.1 i; exact ⟨Option.isNone_iff_eq_none.1 ‹_›, rfl⟩; cases i
    · cases m; simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at d; obtain ⟨_, ⟨_, f, rfl⟩, rfl⟩ := d; exact r f e (by simpa using u)
  · obtain ⟨s, c, rfl, rfl, rfl⟩ := h; exact ⟨_, rfl, Nat.one_lt_two, nofun, fun e u l m => by cases m; exact r (Option.filter_eq_some_iff.1 c).1 e u⟩
theorem law_sig (ties : LaneTies S.c S.net.H) (w : G.wf) {p p' q s y k j vk m X} (h : Drew U G p q s y) (i : (vk, m) ∈ y.2) (u : OwnK V G Y p' k j) (t : At (quoK V G Y k) k j vk) (M : Msg S a k m X) :
    OwnK V G Y p k j ∧ P.about q = X ∧ ∃ z r, s = .pay z r ∧ z.src = k.au := by
  obtain ⟨U', sw, ms, co, pg, c, d, e⟩ := h.1; obtain ⟨r, v, f⟩ := V.dev d; obtain ⟨ps, ls, rfl, ab, i⟩ := f.sigs _ i; obtain ⟨cd, ec, kd, ip, il⟩ := sigs_inv v
  have A := askS sb (x := (sw, _)) (mem_flatMap.2 ⟨_, I.rq U', mem_flatMap.2 ⟨sw, Option.mem_toList.2 ms, mem_map_of_mem (I.word c)⟩⟩)
  obtain ⟨x, mx, ox, rfl, k1, k2, k3', bn, tx⟩ := card_tie O I g sb h ms c d ec; obtain ⟨z, mz, oz, sz, rfl, rfl⟩ := u; rw [quo_ac O g sb mz oz] at t; have t := at_own oz t; have px := acS sb mx; have pz := acS sb mz
  suffices z.s = x.s ∧ (txK S (V.ask q co).2).1 = X ∧ (x.key S).au = (z.key S).au by
    refine ⟨⟨z, mz, oz, this.1 ▸ ms, rfl, rfl⟩, ab.trans this.2.1, ?_⟩; have e := read_inv e
    cases s <;> simp only [Rd] at e; obtain ⟨-, _, _, _, e, -⟩ := e; exact ⟨_, _, rfl, (Page.acct.inj (Pg.pg.inj (Option.some.inj (e.symm.trans bn)))).1.trans (k3'.trans this.2.2)⟩; obtain ⟨_, _, _, -, e⟩ := e; all_goals omega
  rcases i with i | ⟨e, i', l, ml, n, en, ee⟩
  · obtain ⟨ys, q', l, o, ea, B, mb, _, ⟨b, m', rfl⟩, sg, ta, ee⟩ := ip _ i; cases ee; rw [(O.same m').1] at sg; rw [ea] at A ⊢; obtain ⟨T, mt, eb⟩ := O.row B mb; rw [eb] at sg M
    have dc : devC (F.N T).sc _ q' ⊆ a.D := fun _ u => A.D (mem_append_right _ (mem_flatMap.2 ⟨T, mt, u⟩))
    have M := pool_msg g ties.h (Cx.ran ⟨g.nc, O.pre.num, (O.ok.par _ O.b0).1⟩ ⟨g.nc, O.pre.num, F.ok T⟩ sg dc) ta ⟨_, dc (by simp [devC, ta]; exact .inl rfl), by simp [SReq.msg, msgOf, ChainCircuits.u, S.b0.on]; rfl⟩ M
    rw [show cd.1.key = x.c.key by rw [k1], ox.key] at t
    exact ⟨(seed_eq g O.pre px pz (leaf_eq g O.pre px pz (t.resolve_right fun t => leaf_ne g px pz t.2))).1.symm, M.2, k3'.symm.trans M.1⟩
  · cases ee; obtain ⟨Q, D, T, mt, e1, e2⟩ := il e i' l ml; obtain ⟨Z, eZ⟩ := Option.isSome_iff_exists.1 (f.lq l ml); rw [eZ] at mt
    obtain ⟨rfl, nz⟩ := tx Z (by revert ml; cases (V.ask q co).2 <;> rintro ⟨⟩ <;> exact eZ) Q D T mt
    replace e1 : e.1.1 = x.lk S := by rw [e1, k1, getD_eq_getElem?_getD, (ox.z nz).2.2.2]; rfl
    rw [e1] at t; obtain ⟨nz', t⟩ := t.resolve_left fun t => leaf_ne g pz px t.symm; have t := congrArg W4.toNat t; rw [W4.toNat_ofNat (O.pk ..), W4.toNat_ofNat (O.pk ..)] at t
    replace e2 : e.1.2 = x.lam S := by rw [k2] at e2; exact mem_singleton.1 e2
    have B := append_subset.1 fun _ u => A.B (mem_flatMap.2 ⟨l, Option.mem_toList.2 ml, u⟩); have B2 := append_subset.1 B.2; obtain ⟨s1, s2, -⟩ := sec_lim B.1
    have en' : laneMsg (S.c.lim a.B) l.y l.x (txK S (V.ask q co).2).1 (txK S (V.ask q co).2).2 e.1.2 = some n := by
      refine Eq.trans ?_ en; unfold laneMsg; have s3 : Lane.hMu (S.c.lim a.B).P _ = _ := Lane.mu_lim B2.1; dsimp only [Sec.tx] at s1 s2 s3 B2 ⊢; rw [s1, s2, s3]; congr; funext _; congr; funext _
      exact Option.bind_congr fun mu u => Lane.lim_h (B2.2 (mem_flatMap.2 ⟨mu, Option.mem_toList.2 u, mem_map.2 ⟨x, mx, by rw [e2]⟩⟩))
    obtain ⟨a1, T, mt, a2⟩ := lane_msg g ties.h (lim_nc ties g.ncL) ties.up en' M; cases (Option.ite_none_left_eq_some.1 mt).2
    exact ⟨(lk_eq g O.pre px pz ox oz t).1.symm, a1, lam_au g O.pre px pz ox oz t nz nz' e2 (mem_singleton.1 a2)⟩
/-- a screen under a banner is a card's -/
theorem acct_ac {p q s y v n} (h : Drew U G p q s y) (e : s.acct = some (v, n)) : ∃ x ∈ acs V G Y, x.Ok S ∧ G.seeds[p]? = some x.s ∧ v = (x.key S).au ∧ n = (x.c.n == 1, if x.c.n == 1 then x.c.label else v) := by
  obtain ⟨-, w, ms, co, pg, c, d, r⟩ := h.1; obtain ⟨_, z, -⟩ := V.dev d; replace r := read_inv r
  have ⟨k, l, t, j, b, f⟩ : pg.1.kind < 5 ∧ ∃ l t j, pg.1.pages.head? = some (.pg (.acct v l t j)) ∧ n = (j == 1, if j == 1 then l else v) := by
    cases s <;> try cases e
    · obtain ⟨k, _, _, _, b, f⟩ := r; rw [Scr.acct, f] at e; cases e; exact ⟨by omega, _, _, _, b, rfl⟩
    · obtain ⟨_, _, _, f, ⟨k, b, -⟩ | ⟨b, -, k⟩⟩ := r <;> exact ⟨by omega, _, _, _, by rw [b]; rfl, f⟩
  obtain ⟨cd, ec⟩ := SingleDevice.kind_card z k; obtain ⟨x, mx, ox, rfl, k1, -, k3, bn, -⟩ := card_tie O I g sb h ms c d ec; cases bn.symm.trans b
  exact ⟨x, mx, ox, ms, k3, by rw [f, show cd.1.n = x.c.n by rw [k1], show cd.1.label = x.c.label by rw [k1]]⟩
theorem law_lab1 {p q s y v w} {i : Nat} (h : Drew U G p q s y) (e : s.acct = some (v, true, S.o.num i)) (l : i < S.T.cap) (m : G.seeds[p]? = some w) : v = (one S w i).au := by
  obtain ⟨x, -, o, u, rfl, n⟩ := acct_ac O I g sb h e; cases m.symm.trans u; obtain ⟨n, k⟩ := Prod.mk.inj n; rw [← n] at k
  rw [← (okAcct O l).2]; exact one_au o (okAcct O l).1 (beq_iff_eq.1 n.symm) rfl rfl k.symm
theorem law_labN {p q s y v l} (h : Drew U G p q s y) (e : s.acct = some (v, false, l)) : v = l := by
  obtain ⟨x, -, -, -, -, n⟩ := acct_ac O I g sb h e; obtain ⟨n, k⟩ := Prod.mk.inj n; rw [← n] at k; exact k.symm
/-- TieAt -/
theorem law_tie {p q z r y k w co pg} (h : Drew U G p q (.pay z r) y) (hk : Hon U G k) (e : z.src = k.au) (m : G.seeds[p]? = some w) (c : U.word co) (d : P.dev w q co = some (pg, y)) (rd : read S pg = some (.pay z r)) :
    ∀ u ∈ (V.ask q co).2.card, u.1.view S.o (sd S w) = k.vr ∧ ∀ l ∈ (V.ask q co).2.lq, ∀ B, ∀ t ∈ l.text S.net S.o w.toNat B u.1 u.2, t.keys = [] ∨ k.z = some t := fun u ec => by
  obtain ⟨x, mx, ox, rfl, -, k2, k3, bn, tx⟩ := card_tie O I g sb h m c d ec; obtain ⟨v, n, ov, rfl, -⟩ := hon_ac (V := V) O I hk; obtain ⟨-, _, _, _, b, -⟩ := read_inv rd
  rw [← (key_eq g O.pre (acS sb mx) (acS sb n) ox ov (k3.symm.trans ((Page.acct.inj (Pg.pg.inj (Option.some.inj (bn.symm.trans b)))).1.trans e))).1]; refine ⟨k2, fun l ml B t mt => ?_⟩
  unfold Lq.text at mt; split at mt; cases mt; exact .inl rfl
  obtain ⟨_, -, f⟩ := V.dev d; obtain ⟨Z, eZ⟩ := Option.isSome_iff_exists.1 (f.lq l ml); rw [eZ] at mt
  obtain ⟨rfl, nz⟩ := tx Z (by revert ml; cases (V.ask q co).2 <;> rintro ⟨⟩ <;> exact eZ) _ _ t mt; exact .inr (ite_eq_right nz)
omit O I g sb in
theorem calls_wf (t : ∀ t h r, Tg ((F.N t).aC h r)) : (callsK V F G Y).Wf S := .join fun y m => by
  have d {l : List (Safe.Call W4)} (h : Tg l) : ∀ x ∈ l, x.1 < 64 ∨ 128 ≤ x.1 ∧ x.1 < 512 := fun y m => by have := h y m; unfold ledgerTag at this; omega
  have c s k : Tg (cardC S s k) := by unfold cardC; tg
  have r {cs} : ∀ f l, ∀ x ∈ trC S.net f l, x.form S cs := fun f l => by fun_induction trC S.net f l; exact forall_mem_cons.2 ⟨rfl, forall_mem_append.2 ⟨‹_›, ‹_›⟩⟩; nofun
  rcases mem_append.1 m with m | m <;> obtain ⟨x, -, rfl⟩ := mem_map.1 m
  · refine ⟨d (Tg_app.2 ⟨by tg, Tg_app.2 ⟨c _ _, by unfold polQ treeC ndC; tg⟩⟩), nofun, nofun, forall_mem_append.2 ⟨?_, r _ _⟩⟩
    simp [Call.form, ln, Cs.list, Ac.calls, hN, W4.ofNat_toNat]
  · exact ⟨d (Tg_app.2 ⟨Tg_flat fun _ => c _ _, by split; exact Tg_flat fun _ => devC_tg (t _) _ _; exact Tg_nil⟩), nofun,
      fun y m => Nat.lt_trans (Sm_flat (fun _ => Sm_app (sm_sec _) (Sm_app sm_mu (by sm))) y m) (by decide), forall_mem_map.2 fun _ _ => rfl⟩
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.law_sig
#print axioms LedgerRules.HushGames.OnceLinks.law_lab1
#print axioms LedgerRules.HushGames.OnceLinks.law_tie
#print axioms LedgerRules.HushGames.OnceLinks.calls_wf
#print axioms LedgerRules.HushGames.OnceLinks.card_tie
#print axioms LedgerRules.HushGames.OnceLinks.law_own
#print axioms LedgerRules.HushGames.OnceLinks.law_many
#print axioms LedgerRules.HushGames.OnceLinks.hon_ok
