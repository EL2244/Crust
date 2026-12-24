import WalletProgram.LiveShell
import WalletProgram.GameLaws
/-! The streaming host meets Sync, given an engine that follows the longest chain it is shown. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (Net Cfg Shows Chain Univ Cx Heard netIn Sync weight)
variable {E : Env} {N : Net} (L : Link N E) (S : Read (N := N) (E := E)) (U : Univ L.prog)
def idsOf (c : Chain N) : Array E.I := (c.reverse.map (L.dn <| N.id ·)).toArray
def Hrd (C : List (Chain N)) (hs : List N.Hdr) : Prop := ∀ y ∈ hs, ∃ b c, b :: c ∈ C ∧ N.hdr b = y
/-- blocks from chain d up, each mined, heard and readable -/
inductive Feeds (C : List (Chain N)) (hs : List N.Hdr) : Chain N → List (Nat × E.Hx × E.Raw × Bool) → Chain N → Prop
  | nil {d} : Feeds C hs d [] d
  | cons {d b x r l c} : b :: d ∈ C → L.hx x = N.hdr b → L.hx x ∈ hs → (∀ g ch, ch.length = d.length → (L.fn g).read x r ch ≠ none) → Feeds C hs (b :: d) l c → Feeds C hs d ((d.length, x, r, true) :: l) c
def EngU (e : L.Eg) : Prop := ∃ g, ∃ h : Host L g, U.st ⟨g, h⟩ ∧ h.e = e
structure LawSy : Prop where
  (du : ∀ x, L.dn (L.up x) = x) (ud : ∀ x, L.up (L.dn x) = x) (gen : L.up E.gen = N.gen)
  work : ∀ e hs sg pf h, E.work (L.ora e hs sg pf) h = hs.contains (L.hx h)
  hd : ∀ {b c h x}, U.ch (b :: c) → U.raw h x → L.hx h = N.hdr b → E.hd h = (L.dn (N.id b), L.dn (HushGames.tipOf c), S.anc b, N.time b)
  time : ∀ {b c}, U.ch (b :: c) → N.time b ≠ 0
  wt : ∀ {a b}, U.ch a → U.ch b → (weight a ≤ weight b ↔ a.length ≤ b.length)
  par : 2 ≤ L.bound.1 ∧ 0 < L.bound.2 ∧ 0 < N.pace
  hint : ∀ e b, L.hint e b = e
  heard : ∀ {C b} x, Cx U C b → Hrd C (L.serve b x).1 ∧ (L.serve b x).2.1 = []
/-- the engine. At e on c: its files hold chain c; lo c: its request -/
structure LawEg where
  (At : L.Eg → Bool → Chain N → Prop) (lo : Chain N → L.Get) (Fine : Chain N → Prop)      -- Fine: the engine can read the chain
  fn : ∀ {e c d}, At e true c → At e true d → HushGames.tipOf c = HushGames.tipOf d
  adv0 : ∀ n, At (L.boot n L.adv0) false []
  disk : ∀ {e o c} n, At e o c → At (L.boot n (L.disk e)) false c
  off : ∀ {e c} t m, At e false c → L.lane e t m = (e, [], [])
  start : ∀ {C b e c v} t, Cx U C b → c ∈ C → v ∈ C → EngU L U e → At e false c → ∃ y, At (L.start e t (idsOf L v)) true y ∧ y <:+ v ∧ (y.length < v.length ∨ v = []) ∧ ∀ d, d <:+ c → d <:+ v → d.length ≤ y.length + 1
  tick : ∀ {e c} t, At e true c → L.lane e t none = (e, [lo c], [])
  eng : ∀ b u, ∃ m, (L.serve b u).2.2 = .eng m
  msg : ∀ {C b e c hs m} t, Cx U C b → c ∈ C → EngU L U e → At e true c → U.msg (.eng m) → Hrd C hs → let y := L.lane e t (some (hs, m))
    ∃ c', At y.1 true c' ∧ (y = (e, [], []) ∧ c' = c ∨ c.length < c'.length ∧ y.2.1 = [lo c'] ∧ ∃ d, d <:+ c ∧ Feeds L C hs d y.2.2 c') ∧
      ∀ u, L.serve b u = (hs, [], .eng m) → (c' = c ∨ c' <:+ b) ∧ ∀ a, Fine b → U.ch a → a.drop N.fin <:+ b → u = lo a → (c = a ∨ c <:+ b ∧ a.length ≤ c.length) → min b.length (a.length + L.bound.2 + N.life + 1) ≤ c'.length
variable {L S U} {g : Cfg N} {C D : List (Chain N)} {best c d : Chain N} {n : Nat} {h b : Host L g} {co : E.I} {z y : Zs (L.env g)}
variable (L g)
/-- the view's ids and times are those of c -/
def VI (v : View (L.env g).sys) (c : Chain N) : Prop := v.ids = idsOf L c ∧ v.times = (c.reverse.map N.time).toArray ∧ v.chain.length = c.length
def DOk (C : List (Chain N)) (k : E.K) (v : View (L.env g).sys) (top : Nat) : Prop := (∃ c ∈ C, VI L g v c) ∧ v.tag = (L.fn g).tag k ∧ ∃ c ∈ C, top ≤ c.length
def FOk' (C : List (Chain N)) (f : L.File) : Prop := DOk L ⟨f.1.1, f.1.2, 0, 0⟩ C f.2.1 f.2.2.1 f.2.2.2.2
structure VZ (C : List (Chain N)) (n : Nat) (fs : List L.File) (hs : List N.Hdr) (z : Zs (L.env g)) : Prop where
  (seen : z.seen ≤ 1000 * n) (srv : z.srv = "s") (hs : Hrd C hs) (fl : ∀ f ∈ fs, FOk' L C f) (nil : z.kv = none → z.load = L.load g fs)
  kv : ∀ k ∈ z.kv, DOk L g C k.1 k.2.1 z.top ∧ (k.2.2.1 ≠ 0 → k.2.1.chain ≠ [] ∧ (z.synced = true → z.top ≤ k.2.1.ids.size))
def LitZ (z : Zs (L.env g)) (c : Chain N) : Prop := ∃ k ∈ z.kv, VI L g k.2.1 c ∧ k.2.2.1 ≠ 0 ∧ z.synced = true
def WarmZ (z : Zs (L.env g)) (n : Nat) : Prop := z.seen = 1000 * n ∧ ∃ k ∈ z.kv, k.2.2.1 ≠ 0 ∧ clock n z.ok ≤ k.2.2.2 + 900
variable {L g}
theorem ext_rev {α β} (f : α → β) (l : List α) (m) : (l.reverse.map f).toArray.extract 0 m = ((l.drop (l.length - m)).reverse.map f).toArray := by
  simp [reverse_drop, map_take]; omega
theorem VI.size {v} (x : VI L g v c) : v.ids.size = c.length := by simp [x.1, idsOf]
theorem VI.cut {v} (x : VI L g v c) (f) : VI L g (v.cut f) (c.drop (c.length - f)) := ⟨(congrArg (·.extract 0 f) x.1).trans (ext_rev ..), by simp only [View.cut, x.2.1]; exact ext_rev .., by simp [View.cut, x.2.2]⟩
theorem VI.young {v} (x : VI L g v c) : v.young n = HushGames.young c n := by
  simp only [View.young, x.2.1, HushGames.young]; rw [show ∀ a : Array Nat, (a.extract (a.size - 11) a.size).toList = a.toList.drop (a.size - 11) from fun a => by simp [take_of_length_le]]
  simp [← map_drop, drop_reverse, any_map, Function.comp_def]; rw [← map_take, any_map, show take (c.length - (c.length - 11)) c = take 11 c from ?_]; rfl; by_cases 11 ≤ c.length; rw [show c.length - (c.length - 11) = 11 by omega]; rw [take_of_length_le (by omega), take_of_length_le (by omega)]
theorem VI.new {k} : VI L g (.new k) [] := ⟨rfl, rfl, rfl⟩
theorem Hrd.mono {hs} (s : C ⊆ D) (x : Hrd C hs) : Hrd D hs := fun y m => let ⟨a, b, p, q⟩ := x y m; ⟨a, b, s p, q⟩
theorem DOk.mono {k v t} (s : C ⊆ D) : DOk L g C k v t → DOk L g D k v t := fun ⟨⟨c, a, b⟩, p, d, q, r⟩ => ⟨⟨c, s a, b⟩, p, d, s q, r⟩
theorem VZ.sz {fs hs} (v : VZ L g C n fs hs z) : Sz n z y → VZ L g C n fs hs y := by rintro ⟨_, _, rfl, p, -⟩; exact ⟨p, v.srv, v.hs, v.fl, v.nil, v.kv⟩
theorem LitZ.sz (v : LitZ L g z c) : Sz n z y → LitZ L g y c := by rintro ⟨_, _, rfl, -⟩; exact v
theorem WarmZ.sz (v : WarmZ L g z n) : Sz n z y → WarmZ L g y n := by
  rintro ⟨_, _, rfl, -, p⟩; obtain ⟨rfl, rfl | rfl⟩ := p v.1; exact ⟨rfl, v.2⟩; obtain ⟨-, k, a, b, -⟩ := v; exact ⟨rfl, k, a, b, by simp [clock_self]⟩
theorem nil_mem (cx : Cx U C best) : [] ∈ C := cx.sfx _ cx.best _ nil_suffix
theorem boot_ok (cx : Cx U C best) {fs} (a : ∀ f ∈ fs, FOk' L C f) (k) : let d := L.load g fs k; let v := (boot (S := (L.env g).sys) k (d.map (·.1))).v; DOk L g C k v (max v.ids.size ((d.map (·.2.2)).getD 0)) := by
  intro d v; have p : (∀ x ∈ d, ∃ c ∈ C, VI L g x.1 c) ∧ (d.map (·.2.2)).getD 0 ≤ best.length := by
    unfold d Link.load; cases e : find? _ fs; exact ⟨nofun, Nat.zero_le _⟩
    rename_i f; obtain ⟨⟨c, p, q⟩, -, t, r, s⟩ := a f (mem_of_find?_eq_some e); refine ⟨fun x m => ?_, Nat.le_trans s (cx.long t r)⟩
    cases m; obtain ⟨g0, f⟩ := f; dsimp only; split; subst g0; exact ⟨c, p, q⟩; exact ⟨[], nil_mem cx, .new⟩
  have q : (∃ c ∈ C, VI L g v c) ∧ v.tag = (L.fn g).tag k := by
    unfold v; rw [(boot_eq ..).2.1]; cases e : Option.filter _ _; exact ⟨⟨[], nil_mem cx, .new⟩, rfl⟩
    obtain ⟨e, t⟩ := Option.filter_eq_some_iff.1 e; obtain ⟨x, m, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨p.1 x m, of_decide_eq_true t⟩
  obtain ⟨⟨c, r, s⟩, t⟩ := q; exact ⟨⟨c, r, s⟩, t, best, cx.best, Nat.max_le.2 ⟨s.size ▸ cx.long c r, p.2⟩⟩
variable (H : LawSy L S U)
include H
theorem VI.tip {v} (x : VI L g v c) : L.up v.tip = HushGames.tipOf c := by cases c <;> simp [View.tip, x.1, idsOf, HushGames.tipOf, H.gen, H.ud]
theorem VI.uq (cx : Cx U C best) {v} (x : VI L g v c) (y : VI L g v d) (p : c ∈ C) (q : d ∈ C) : c = d := cx.uq _ _ (cx.ch _ p) (cx.ch _ q) ((x.tip H).symm.trans (y.tip H))
theorem hd_eq (cx : Cx U C best) {a x r} (m : a :: c ∈ C) (u : U.raw x r) (e : L.hx x = N.hdr a) : hdOf (E := L.env g) x = ⟨L.dn (N.id a), L.dn (HushGames.tipOf c), S.anc a, N.time a⟩ :=
  congrArg (fun x : E.I × E.I × E.I × Nat => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Hd (L.env g).sys)) (H.hd (cx.ch _ m) u e)
theorem VI.push (cx : Cx U C best) {a x r v k B} (m : a :: c ∈ C) (u : U.raw x r) (e : L.hx x = N.hdr a) (p : VI L g v d) (q : d ∈ C) (t : (hdOf (E := L.env g) x).par = v.tip) :
    c = d ∧ VI L g (v.push k (hdOf x) B) (a :: c) ∧ (hdOf (E := L.env g) x).time ≠ 0 := by
  rw [hd_eq H cx m u e] at t ⊢; have : c = d := cx.uq _ _ (cx.ch _ m).2 (cx.ch _ q) (by rw [← p.tip H, ← t, H.ud]); subst this
  exact ⟨rfl, ⟨by simp [View.push, p.1, idsOf], by simp [View.push, p.2.1], congrArg (· + 1) p.2.2⟩, H.time (cx.ch _ m)⟩
/-- one block from the engine -/
theorem feed_run (st : E.stream = true) (cx : Cx U C best) (v : VZ L g C n h.fs h.hs h.s.z) {f x r l} (u : U.raw x r) : let b := h.run (1000 * n) co (L.ora · h.hs [] []) (.feed f x r l)
    VZ L g C n b.fs b.hs b.s.z ∧ KpH n h b ∧ b.s.z.kv.map (·.1) = h.s.z.kv.map (·.1) ∧ (WarmZ L g h.s.z n → WarmZ L g b.s.z n) ∧ (l = false → b.s.synced = false) ∧
    ∀ k ∈ h.s.z.kv, ∀ a d c, VI L g k.2.1 c → c ∈ C → d <:+ c → f = d.length → a :: d ∈ C → L.hx x = N.hdr a → L.hx x ∈ h.hs → (∀ ch, ch.length = d.length → (L.fn g).read x r ch ≠ none) →
      ∃ j ∈ b.s.z.kv, VI L g j.2.1 (a :: d) ∧ j.2.2.1 ≠ 0 ∧ b.s.top ≤ max h.s.top (d.length + 1) ∧ (l = true → b.s.top ≤ d.length + 1 → b.s.synced = true) := by
  intro b; obtain ⟨t, o, p, q, w, -⟩ := run_kp H.hint (co := co) (a := (L.ora · h.hs [] [])) v.seen (.feed f x r l)
  have cut {d c : Chain N} (s : d <:+ c) : c.drop (c.length - d.length) = d := (suffix_iff_eq_drop.1 s).symm
  rcases feed_mu (E := L.env g) (s := t) st with ⟨m, no⟩ | ⟨k, mk, wk, pr, B, m⟩ <;> obtain ⟨e, kp, -⟩ := w _ m (by rw [p]; try rfl) <;> rw [p] at * <;> rw [kp.fs, kp.hs] <;> change b.s.z = _ at e
  · refine ⟨e ▸ ⟨Nat.le_refl _, v.srv, v.hs, v.fl, v.nil, fun k m => (v.kv k m).imp_right fun y t => ⟨(y t).1, nofun⟩⟩, kp, e ▸ rfl, fun y => e ▸ ⟨rfl, q y.1 ▸ y.2⟩, fun _ => congrArg Zs.synced e, fun k mk a d c vi _ s fe ma ex mx rd => ?_⟩
    have := vi.cut d.length; rw [cut s] at this; subst fe
    exact absurd (no k mk (by simpa [H.work] using mx) (by rw [hd_eq H cx ma u ex, ← this.tip H, H.du])) (rd _ this.2.2)
  · obtain ⟨⟨⟨c, mc, vi⟩, tg, c1, m1, t1⟩, -⟩ := v.kv k mk; obtain ⟨a, d, ma, ex⟩ := v.hs (L.hx x) (by simpa [H.work] using wk)
    obtain ⟨e1, v1, z1⟩ := VI.push H cx (k := k.1) (B := B) ma u ex.symm (vi.cut f) (cx.sfx _ mc _ (drop_suffix ..)) pr
    refine ⟨e ▸ ⟨Nat.le_refl _, v.srv, v.hs, v.fl, nofun, fun j mj => ?_⟩, kp, by rw [e, mk]; rfl, fun ⟨y, j, mj, y1, y2⟩ => e ▸ ⟨rfl, _, rfl, z1, ?_⟩, fun y => (congrArg Zs.synced e).trans (by simp [Zs.fed, y]), fun j mj a' d' c' vi' mc' s fe ma' ex' _ _ => ?_⟩
    · cases mj; exact ⟨⟨⟨_, ma, v1⟩, tg, best, cx.best, Nat.max_le.2 ⟨Nat.le_trans t1 (cx.long _ m1), v1.size ▸ cx.long _ ma⟩⟩, fun _ => ⟨cons_ne_nil _ _, fun y => Nat.max_le.2 ⟨of_decide_eq_true (Bool.and_eq_true_iff.1 y).2, Nat.le_refl _⟩⟩⟩
    · cases mk.symm.trans mj; simp only [Zs.fed, q y]; split; exact y2; unfold clock; split <;> omega
    · cases mk.symm.trans mj; subst fe
      obtain ⟨-, v2, -⟩ := VI.push H cx (k := k.1) (B := B) ma' u ex' (by have := vi'.cut d'.length; rwa [cut s] at this) (cx.sfx _ mc' _ s) pr
      have : b.s.top = max h.s.top _ := congrArg Zs.top e
      rw [v2.size] at this; refine ⟨_, congrArg Zs.kv e, v2, z1, Nat.le_of_eq this, fun y t => (congrArg Zs.synced e).trans ?_⟩
      exact Bool.and_eq_true_iff.2 ⟨y, decide_eq_true (v2.size ▸ Nat.le_trans (this ▸ Nat.le_max_left ..) t)⟩
theorem feeds_run (st : E.stream = true) (cx : Cx U C best) {m} : ∀ (l : List (Nat × E.Hx × E.Raw × Bool)) (i) {h : Host L g}, i + l.length = m → VZ L g C n h.fs h.hs h.s.z → (∀ x ∈ l, U.raw x.2.1 x.2.2.1) →
    let b := (l.zipIdx i).foldl (fun h (x, j) => h.run (1000 * n) co (L.ora · h.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && j + 1 = m))) h
    VZ L g C n b.fs b.hs b.s.z ∧ KpH n h b ∧ b.s.z.kv.map (·.1) = h.s.z.kv.map (·.1) ∧ (WarmZ L g h.s.z n → WarmZ L g b.s.z n) ∧
    ∀ k ∈ h.s.z.kv, ∀ d c e hs, VI L g k.2.1 c → c ∈ C → d <:+ c → hs ⊆ h.hs → Feeds L C hs d l e → l ≠ [] → e ∈ C ∧ d.length < e.length ∧ ∃ j ∈ b.s.z.kv, VI L g j.2.1 e ∧ j.2.2.1 ≠ 0 ∧ b.s.top ≤ max h.s.top e.length ∧ (b.s.top ≤ e.length → b.s.synced = true)
  | [], _, _, _, v, _ => ⟨v, .refl, rfl, id, fun _ _ _ _ _ _ _ _ _ _ _ x => absurd rfl x⟩
  | x :: l, i, h, e, v, u => by
    obtain ⟨v1, k1, e1, w1, s1, f1⟩ := feed_run H (co := co) st cx v (f := x.1) (l := x.2.2.2 && i + 1 = m) (u x mem_cons_self)
    obtain ⟨v2, k2, e2, w2, f2⟩ := feeds_run st cx (m := m) l (i + 1) (by simp at e; omega) v1 fun y p => u y (mem_cons_of_mem _ p)
    refine ⟨v2, k1.trans k2 fun _ y => ?_, e2.trans e1, w2 ∘ w1, fun k mk d c t hs vi mc s sb fd _ => ?_⟩
    · cases l; exact y; obtain ⟨-, ⟨_, -, -, -, -, y, -⟩, -⟩ := y; exact nomatch y.symm.trans (s1 (by simp at e ⊢; omega))
    · rcases fd with _ | ⟨ma, ex, mx, rd, fd⟩; obtain ⟨j, mj, vj, tj, oj, sj⟩ := f1 k mk _ d c vi mc s rfl ma ex (sb mx) (rd g)
      cases l; (cases fd; exact ⟨ma, Nat.lt_succ_self _, j, mj, vj, tj, oj, sj (by simpa using e)⟩)
      obtain ⟨p1, p2, j, p3, p4, p5, p6, p7⟩ := f2 j mj _ _ _ hs vj ma suffix_rfl (by rw [k1.hs]; exact sb) fd nofun; rw [length_cons] at p2
      exact ⟨p1, by omega, j, p3, p4, p5, Nat.le_trans p6 (by omega), p7⟩
omit H
variable (X : LawEg L U) (L g)
/-- n blocks are read: by the engine, or (no keys yet) on both disks -/
def GZ (C : List (Chain N)) (κ : E.K) (e : L.Eg) (fs : List L.File) (z : Zs (L.env g)) (n : Nat) : Prop :=
  (z.kv = none → ∃ c ∈ C, X.At e false c ∧ ∃ v ∈ C, VI L g (boot (S := (L.env g).sys) κ ((L.load g fs κ).map (·.1))).v v ∧ ∃ d, d <:+ c ∧ d <:+ v ∧ n ≤ d.length - 1) ∧
  ∀ k ∈ z.kv, ∃ c ∈ C, X.At e true c ∧ n = c.length ∧ ∃ v ∈ C, VI L g k.2.1 v ∧ (k.2.2.1 = 0 ∧ c <:+ v ∧ (c.length < v.length ∨ v = []) ∨ k.2.2.1 ≠ 0 ∧ v = c ∧ (z.top ≤ c.length → z.synced = true))
variable {L g}
def CurE (e : L.Eg) (u : L.Get) : Prop := ∃ c, U.ch c ∧ X.At e true c ∧ u = X.lo c
def AimE (b : Chain N) (h : Host L g) (u : L.Get) (j : Nat) : Prop := h.s.z.kv ≠ none ∧ ∃ a c, U.ch a ∧ U.ch c ∧ X.At h.e true c ∧ u = X.lo a ∧ a.length = j ∧ a.drop N.fin <:+ b ∧ (c = a ∨ c <:+ b ∧ j ≤ c.length)
def ResS (C : List (Chain N)) (best : Chain N) (n : Nat) (x : HushGames.In N L.prog.Msg L.prog.Req L.prog.Rep) (h b : Host L g) : Prop :=
  VZ L g C n b.fs b.hs b.s.z ∧ (h.s.z.kv ≠ none → b.s.z.kv.map (·.1) = h.s.z.kv.map (·.1)) ∧ (∀ u, Shows (P := L.prog) b.out u → Sh b.s.z n u) ∧ (WarmZ L g h.s.z n → WarmZ L g b.s.z n) ∧
  ∀ κ m, GZ L g X C κ h.e h.fs h.s.z m → (∀ j ∈ b.s.z.kv.map (·.1), j = κ) →
    (∃ m', m ≤ m' ∧ GZ L g X C κ b.e b.fs b.s.z m' ∧ ∀ u j, AimE X best h u j → x = netIn (P := L.prog) (L.serve best u) → X.Fine best → min best.length (j + L.bound.2 + N.life + 1) ≤ m') ∧
    (b.s.z.kv ≠ none → (∃ u, .get 0 u ∈ b.out ∧ CurE X b.e u) ∨ x ≠ .tick ∧ h.s.z.kv ≠ none ∧ b.e = h.e) ∧
    (∀ u j, AimE X best h u j → (x = .net 0 [] [] .tip ∨ ∃ u, x = netIn (P := L.prog) (L.serve best u)) → AimE X best b u j) ∧
    ∀ c, LitZ L g h.s.z c → (∃ d ∈ C, c.length < d.length ∧ LitZ L g b.s.z d) ∨ Sz n h.s.z b.s.z
variable {X}
theorem Sz.kv {z y : Zs E} : Sz n z y → y.kv = z.kv := by rintro ⟨_, _, rfl, -⟩; rfl
theorem Sz.rfl' {z : Zs E} (e : z.seen ≤ 1000 * n) : Sz n z z := ⟨_, _, rfl, e, fun e => ⟨e, .inl rfl⟩⟩
theorem GZ.sz {κ e fs m} (v : GZ L g X C κ e fs z m) : Sz n z y → GZ L g X C κ e fs y m := by rintro ⟨_, _, rfl, -⟩; exact v
theorem ResS.tail {x} {d : Host L g} (r : ResS X C best n x h b) (s : Sf n b d) : ResS X C best n x h d := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := r; have kv := s.1.kv; unfold ResS AimE; rw [s.2.e, s.2.fs, s.2.hs, kv]
  refine ⟨r1.sz s.1, r2, fun u y => (s.2.sh u y).elim (fun y => let ⟨p, q, r⟩ := r3 u y; ⟨(s.1.on p q).1, (s.1.on p q).2, kv ▸ r⟩) id, fun y => (r4 y).sz s.1, fun κ m p q => ?_⟩
  obtain ⟨⟨m', a1, a2, a3⟩, a4, a5, a6⟩ := r5 κ m p q
  exact ⟨⟨m', a1, a2.sz s.1, a3⟩, fun y => (a4 y).imp_left fun ⟨u, p, q⟩ => ⟨u, s.2.out p, q⟩, a5, fun c y => (a6 c y).imp (fun ⟨d, p, q, r⟩ => ⟨d, p, q, r.sz s.1⟩) (·.trans s.1)⟩
theorem ResS.refl {x} (v : VZ L g C n h.fs h.hs h.s.z) (o : h.out = []) (t : x ≠ .tick) (e : ∀ hs pf m, x ≠ .net 0 hs pf (.eng m)) : ResS X C best n x h h :=
  ⟨v, fun _ => rfl, fun _ ⟨_, _, _, _, m⟩ => (nomatch o ▸ m), id, fun _ m p _ => ⟨⟨m, Nat.le_refl _, p, fun u _ _ y => let ⟨m, z⟩ := X.eng best u; absurd (y.trans (congrArg (HushGames.In.net 0 _ _) z)) (e _ _ m)⟩,
    fun y => .inr ⟨t, y, rfl⟩, fun _ _ y _ => y, fun _ _ => .inr (.rfl' v.seen)⟩⟩
include H
theorem res_card (st : E.stream = true) (cx : Cx U C best) (v : VZ L g C n h.fs h.hs h.s.z) (o : h.out = []) (en : EngU L U h.e) {i q r j d a} : ResS X C best n (.rep i q r) h (h.run (1000 * n) co a (.card j d)) := by
  obtain ⟨t, ok, p, q, w, w'⟩ := run_kp H.hint (co := co) (a := a) v.seen (.card j d)
  rcases card_mu (E := L.env g) (s := t) with m | ⟨k, l, tc, tz, to, tl⟩
  · obtain ⟨e, kp, -⟩ := w _ m (by rw [p]); exact ResS.tail (ResS.refl v o (by exact nofun) (by exact nofun)) ⟨⟨_, _, e.trans p, Nat.le_refl _, fun y => ⟨rfl, .inl (q y)⟩⟩, kp⟩
  have hk : h.s.z.kv = none := (congrArg Zs.kv p).symm.trans (by simp [State.z, tc]); have ld : t.load = L.load g h.fs := (congrArg Zs.load p).trans (v.nil hk); have sv : t.srv = "s" := (congrArg Zs.srv p).trans v.srv
  simp only [State.sync, st, ld, sv, Bool.not_true, Bool.false_eq_true, and_false, ite_false] at to
  obtain ⟨y, y1, y2, y3, y4⟩ := w' _ _ _ ((congrArg Zs.seen tz).trans (congrArg Zs.seen p)) to fun o m => let ⟨_, e⟩ := tl o m; e ▸ trivial
  have e := y3.trans (y1.trans tz); rw [p] at e; simp only [Zs.keyed, v.nil hk, st, ite_true] at e; simp only [Host.emit, st, ite_true] at y4; have bo := boot_ok (g := g) cx v.fl k
  have f : _ = h.fs := y4.fs.trans y2.fs; unfold ResS; rw [f, show _ = h.hs from y4.hs.trans y2.hs, e]
  refine ⟨⟨Nat.le_refl _, v.srv, v.hs, v.fl, nofun, fun j m => by cases m; exact ⟨bo, (absurd rfl ·)⟩⟩, (absurd hk ·), fun u z => ?_, fun ⟨_, _, m, _⟩ => (nomatch hk.symm.trans m), fun κ m gz ky => ?_⟩
  · rw [← e]; rcases y4.sh u z with z | z; rotate_left; exact z
    rcases (KpH.put (n := n) (h := { y with e := _ }) (by simp)).sh u z with z | z; rotate_left; exact y3 ▸ z
    rcases y2.sh u z with ⟨_, _, _, _, z⟩ | z; exact nomatch o ▸ z; exact y3 ▸ z
  cases ky k rfl; obtain ⟨c, mc, ac, u, mu, vu, d, dc, du, dm⟩ := gz.1 hk; obtain ⟨a, a1, a2, a3, a4⟩ := X.start (1000 * n) cx mc mu en ac; have ma := cx.sfx _ mu _ a2
  rw [vu.1, y2.e, X.tick _ a1] at y4; have := a4 d dc du; rw [y4.e]
  exact ⟨⟨a.length, by omega, ⟨nofun, fun j m => by cases m; exact ⟨a, ma, a1, rfl, u, mu, vu, .inl ⟨rfl, a2, a3⟩⟩⟩, fun _ _ z => absurd hk z.1⟩,
    fun _ => .inl ⟨_, y4.out (mem_append_right _ mem_cons_self), a, cx.ch _ ma, a1, rfl⟩, fun _ _ z => absurd hk z.1, fun _ ⟨_, m, _⟩ => nomatch hk.symm.trans m⟩
theorem res_lane (st : E.stream = true) (cx : Cx U C best) (v : VZ L g C n h.fs h.hs h.s.z) (o : h.out = []) (en : EngU L U h.e) {x mo}
    (t : x = .tick ∧ mo = none ∨ ∃ s hs pf m, x = .net s hs pf (.eng m) ∧ mo = some (hs, m) ∧ U.msg (.eng m) ∧ Hrd C hs) : ResS X C best n x h (h.lane (1000 * n) co mo) := by
  have um : (∀ y ∈ mo, U.msg (.eng y.2)) ∧ Hrd C ((mo.map Prod.fst).getD [] ++ h.hs) := by
    rcases t with ⟨-, rfl⟩ | ⟨_, _, _, _, -, rfl, p, q⟩; exact ⟨nofun, v.hs⟩; exact ⟨fun _ m => by cases m; exact p, fun y m => (mem_append.1 m).elim (q y) (v.hs y)⟩
  unfold Host.lane; extract_lets y; generalize e0 : Host.put _ _ = h0
  have p : h0.s = h.s ∧ h0.fs = h.fs ∧ h0.e = y.1 ∧ h0.hs = (mo.map Prod.fst).getD [] ++ h.hs ∧ h0.out = y.2.1.map (.get 0) := by subst e0; exact ⟨rfl, rfl, rfl, rfl, by simp only [Host.put, o, show h.s.srv = "s" from v.srv]; rfl⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := p
  obtain ⟨r1, r2, r3, r4, r5⟩ := feeds_run H (co := co) st cx y.2.2 0 (h := h0) (Nat.zero_add _) (by rw [p1, p2, p4]; exact ⟨v.seen, v.srv, um.2, v.fl, v.nil, v.kv⟩) fun z m => let ⟨g', h', u, e⟩ := en; .inr ⟨g', h', u, _, mo, z.1, z.2.2.2, um.1, by rw [e]; exact m⟩
  have nf : y.2.2 = [] → (y.2.2.zipIdx.foldl (fun h (x, j) => h.run (1000 * n) co (L.ora · h.hs [] []) (.feed x.1 x.2.1 x.2.2.1 (x.2.2.2 && j + 1 = y.2.2.length))) h0).s = h.s := fun e => by rw [e]; exact p1
  generalize foldl _ h0 _ = b at *; rw [p1] at r3 r4 r5; have be := r2.e.trans p3; have bo := p5 ▸ r2.out
  refine ⟨r1, fun _ => r3, fun u z => (r2.sh u z).resolve_left fun ⟨_, _, _, _, z⟩ => (let ⟨_, _, e⟩ := mem_map.1 (p5 ▸ z); nomatch e), r4, fun κ m gz _ => ?_⟩
  rw [r2.fs, p2]; unfold AimE
  cases hk : h.s.z.kv with
  | none =>
    obtain ⟨c, -, ac, -⟩ := gz.1 hk; have e : y = _ := X.off _ mo ac; rw [e] at be nf; rw [be, nf rfl]
    exact ⟨⟨m, Nat.le_refl _, gz, fun _ _ z => absurd rfl z.1⟩, (absurd hk ·), fun _ _ z => absurd rfl z.1, fun _ _ => .inr (.rfl' v.seen)⟩
  | some k =>
    obtain ⟨c, mc, ac, rfl, u, mu, vu, uc⟩ := gz.2 k hk
    rcases t with ⟨rfl, rfl⟩ | ⟨s, hs, pf, ms, rfl, rfl, q1, q2⟩
    · have e : y = _ := X.tick _ ac; rw [e] at be nf bo; rw [be, nf rfl]
      exact ⟨⟨_, Nat.le_refl _, gz, nofun⟩, fun _ => .inl ⟨_, bo mem_cons_self, c, cx.ch _ mc, ac, rfl⟩, fun _ _ _ z => (by rcases z with z | ⟨_, z⟩ <;> cases z), fun _ _ => .inr (.rfl' v.seen)⟩
    obtain ⟨c', ac', mv, sv⟩ := X.msg (1000 * n) cx mc en ac q1 q2
    have sv' {u} (z : HushGames.In.net s hs pf (Msg.eng ms) = netIn (P := L.prog) (L.serve best u)) := sv u (by
      have := (H.heard u cx).2; revert this z; generalize L.serve best u = y; obtain ⟨_, _, _⟩ := y; rintro ⟨⟩ ⟨⟩; rfl)
    have gain (u j) (z : some k ≠ none ∧ ∃ a d, U.ch a ∧ U.ch d ∧ X.At h.e true d ∧ u = X.lo a ∧ a.length = j ∧ a.drop N.fin <:+ best ∧ (d = a ∨ d <:+ best ∧ j ≤ d.length)) (w : HushGames.In.net s hs pf (Msg.eng ms) = netIn (P := L.prog) (L.serve best u)) (fi : X.Fine best) : min best.length (j + L.bound.2 + N.life + 1) ≤ c'.length := by
      obtain ⟨-, a, d, ua, ud, ad, rfl, rfl, z1, z2⟩ := z; cases cx.uq _ _ ud (cx.ch _ mc) (X.fn ad ac); exact (sv' w).2 a fi ua z1 rfl z2
    rcases mv with ⟨e, rfl⟩ | ⟨lt, e, d, dc, fd⟩
    · change y = _ at e; rw [e] at be nf; rw [be, nf rfl, hk]
      exact ⟨⟨_, Nat.le_refl _, gz, gain⟩, fun _ => .inr ⟨nofun, nofun, rfl⟩, fun _ _ z _ => z, fun _ _ => .inr (.rfl' v.seen)⟩
    have cu : c <:+ u := uc.elim (·.2.1) fun z => z.2.1 ▸ suffix_rfl
    obtain ⟨mc', -, j, mj, vj, tj, oj, sj⟩ := r5 k hk d u c' hs vu mu (dc.trans cu) (p4 ▸ subset_append_left ..) fd (by rintro z; change Feeds L C hs d y.2.2 c' at fd; rw [z] at fd; cases fd; exact absurd dc.length_le (by omega))
    change X.At y.1 _ _ at ac'; change y.2.1 = _ at e; rw [e] at bo; rw [be]
    refine ⟨⟨_, Nat.le_of_lt lt, ⟨(nomatch mj.symm.trans ·), fun i mi => by cases mj.symm.trans mi; exact ⟨c', mc', ac', rfl, c', mc', vj, .inr ⟨tj, rfl, sj⟩⟩⟩, gain⟩,
      fun _ => .inl ⟨_, bo mem_cons_self, c', cx.ch _ mc', ac', rfl⟩, fun _ _ ⟨_, a, d, ua, ud, ad, z1, z2, z3, z4⟩ z => ?_, fun a ⟨i, mi, va, ta, sa⟩ => .inl ⟨c', mc', ?_⟩⟩
    · cases cx.uq _ _ ud (cx.ch _ mc) (X.fn ad ac); rcases z with z | ⟨_, z⟩; cases z
      exact ⟨(nomatch mj.symm.trans ·), a, c', ua, cx.ch _ mc', ac', z1, z2, z3, .inr ⟨(sv' z).1.resolve_left fun z => by subst z; omega, by rcases z4 with rfl | z4 <;> omega⟩⟩
    · cases hk.symm.trans mi; obtain ⟨-, rfl, -⟩ := uc.resolve_left fun z => ta z.1; have := ((v.kv k hk).2 ta).2 sa; have := vu.size; have := va.size
      exact ⟨by omega, j, mj, vj, tj, sj (Nat.le_trans oj (Nat.max_le.2 ⟨by change h.s.z.top ≤ _; omega, Nat.le_refl _⟩))⟩
theorem res_step (st : E.stream = true) (cx : Cx U C best) (v : VZ L g C n h.fs h.hs h.s.z) (o : h.out = []) (en : EngU L U h.e) {x} (t : Heard U C x) : ResS X C best n x h (h.step (1000 * n) co x) := by
  by_cases l : LoudS (L := L) x
  · rcases l.inv with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | rfl | ⟨l, -⟩
    · exact res_card H st cx v o en
    · exact res_lane H st cx v o en (.inr ⟨_, _, _, _, rfl, rfl, t⟩)
    · have r := res_lane (X := X) (co := co) H st cx v o en (.inl ⟨rfl, rfl⟩); exact r.tail (Sf.run H.hint (.of r.1.seen rfl .refl) rfl)
    cases st.symm.trans l
  · exact ResS.tail (ResS.refl v o (fun e => l (e ▸ trivial)) fun _ _ _ e => l (e ▸ trivial)) ((step_sf H.hint v.seen x).resolve_left l)
theorem look_shows (e : h.s.seen = 1000 * n) (o : h.s.z.on n) : ∃ u, Shows (P := L.prog) (h.step (1000 * n) co .look).out u := by
  obtain ⟨t, ok, p, q, w, -⟩ := run_kp H.hint (co := co) (a := (L.ora · [] [] [])) (Nat.le_of_eq e) (.user .look)
  obtain ⟨k, y⟩ := (on_iff (E := L.env g) (s := t) (c := ⟨1000 * n, 1000 * n, co, L.ora h.e [] [] []⟩)).1 (by rw [p, q e, Nat.mul_div_cancel_left _ (by omega)]; exact o)
  exact (w _ bal_mu (by rw [p])).2.2 _ k.v _ (by simp only [act, user, bal, y]; exact mem_cons_self)
theorem stale_step (v : VZ L g C n h.fs h.hs h.s.z) (l : LitZ L g h.s.z c) (kn : g.upto = 0 ∨ c.length + 1 < g.upto) : let b := h.step (1000 * n) co .stale; b.s.seen = 1000 * n ∧ b.s.z.on n := by
  obtain ⟨_, mk, vi, tk, sy⟩ := l; have ne := ((v.kv _ mk).2 tk).1; obtain ⟨k, o, rfl⟩ := Option.map_eq_some_iff.1 mk
  simp only [Host.step, o, Option.map_some, Option.getD_some]
  obtain ⟨t, ok, p, q, w, -⟩ := run_kp H.hint (co := co) (a := (L.ora · [] [] [])) v.seen (.user (.go .oldTip k.v.tip))
  obtain ⟨j, oj, ej⟩ := Option.map_eq_some_iff.1 ((congrArg Zs.kv p).trans mk); simp only [Prod.mk.injEq] at ej
  have := stale_on (E := L.env g) (c := ⟨1000 * n, 1000 * n, co, L.ora h.e [] [] []⟩) oj (ej.2.2.1 ▸ tk) ((congrArg Zs.synced p).trans sy) (by rw [ej.2.1, vi.2.2]; simpa using kn) (by
    rw [ej.2.1, vi.young]; cases c; exact absurd (length_eq_zero_iff.1 vi.2.2) ne; simp [HushGames.young])
  rw [ej.2.1, Nat.mul_div_cancel_left _ (by omega)] at this
  rcases act_mu (E := L.env g) (s := t) (i := .user (.go .oldTip k.v.tip)) rfl with m | m <;> obtain ⟨e, -⟩ := w _ m (by rw [p]) <;> exact ⟨(congrArg Zs.seen e).trans (congrArg Zs.seen p), e ▸ m.1 ▸ this⟩
theorem boot_sf (fs a r) : ∃ h : Host L g, L.prog.boot g fs a r = (⟨g, h⟩, h.out) ∧ Sf 0 { s := (start (E := L.env g) (L.load g fs) none).1, e := L.boot g.born a, fs } h := by
  refine ⟨_, rfl, ?_⟩; generalize Option.map _ _ = f
  obtain ⟨p, q, -⟩ := emits_kp H.hint (n := 0) (co := E.gen) (a := (L.ora · [] [] [])) (start (E := L.env g) (L.load g fs) f).2 (h := { s := (start (E := L.env g) (L.load g fs) f).1, e := L.boot g.born a, fs }) rfl (by
    simp only [start]; split; exact forall_mem_singleton.2 trivial; exact fun o m => let ⟨_, _, m⟩ := mem_flatMap.1 m; calm_map (by exact fun _ => trivial) o m)
  have : Sf 0 { s := (start (E := L.env g) (L.load g fs) none).1, e := L.boot g.born a, fs } _ := ⟨⟨0, 0, p, Nat.le_refl _, fun _ => ⟨rfl, .inl rfl⟩⟩, ⟨q.e, q.fs, q.hs, q.out, q.sh⟩⟩
  split; exact this.run H.hint rfl; exact this
theorem lit_tip (l : LitZ L g h.s.z c) : L.prog.tip ⟨g, h⟩ = HushGames.tipOf c := by
  obtain ⟨_, mk, vi, -⟩ := l; obtain ⟨k, o, rfl⟩ := Option.map_eq_some_iff.1 mk; simp only [Link.prog, o]; exact vi.tip H
omit H in
theorem sh_lit {fs hs u} (H : LawSy L S U) (v : VZ L g C n fs hs z) (s : Sh z n u) : (z.seen = 1000 * n ∧ z.on n) ∧ WarmZ L g z n ∧ ∃ c ∈ C, LitZ L g z c ∧ u = HushGames.tipOf c := by
  obtain ⟨a, ⟨k, m, p⟩, j, mj, rfl⟩ := s; cases m.symm.trans mj; obtain ⟨⟨⟨c, mc, vi⟩, -⟩, -⟩ := v.kv k m
  exact ⟨⟨a, k, m, p⟩, ⟨a, k, m, p.1, p.2.1⟩, c, mc, ⟨k, m, vi, p.1, p.2.2.2.1⟩, vi.tip H⟩
omit H in
theorem lit_on (l : LitZ L g z c) (w : WarmZ L g z n) (y : HushGames.young c n = true) (kn : g.upto = 0 ∨ c.length + 1 < g.upto) : z.seen = 1000 * n ∧ z.on n := by
  obtain ⟨k, m, vi, tk, sy⟩ := l; obtain ⟨a, j, mj, -, b⟩ := w; cases m.symm.trans mj
  exact ⟨a, k, m, tk, b, young_le (by unfold clock; split <;> omega) (vi.young.trans y), sy, by rw [vi.2.2]; simpa using kn⟩
omit H in
theorem disk_vz (v : VZ L g C n h.fs h.hs h.s.z) : ∀ f ∈ (L.prog.disk ⟨g, h⟩).1, FOk' L C f := by
  simp only [Link.prog, State.disk]; cases o : h.s.core; exact v.fl; exact forall_mem_singleton.2 (v.kv _ (Option.mem_map_of_mem _ o)).1
omit H in
theorem VZ.mono {fs hs u} (s : C ⊆ D) (t : n ≤ u) (v : VZ L g C n fs hs z) : VZ L g D u fs hs z := ⟨by have := v.seen; omega, v.srv, v.hs.mono s, fun f m => (v.fl f m).mono s, v.nil, fun k m => (v.kv k m).imp_left (.mono s)⟩
variable (X)
/-- The streaming host. key: the core's keys; Lit: the view has c's ids, read in this life, synced; On: State.on now -/
def syncS (st : E.stream = true) : Sync (P := L.prog) U where
  K := E.K; key s := s.2.s.z.kv.map (·.1); cfg s := s.1
  V C t s := VZ L s.1 C t s.2.fs s.2.hs s.2.s.z; F := FOk' L; G C k s := GZ L s.1 X C k s.2.e s.2.fs s.2.s.z
  Lit s := LitZ L s.1 s.2.s.z; Warm s := WarmZ L s.1 s.2.s.z; On s t := s.2.s.seen = 1000 * t ∧ s.2.s.z.on t; Cur s := CurE X s.2.e; Aim b s u j := AimE X b s.2 u j ∧ X.Fine b; Fine := X.Fine
  par := H.par; wt := H.wt
  mono s t := ⟨fun _ => .mono s t, fun _ => .mono s, fun _ _ _ y => ⟨fun e => let ⟨c, p, q, v, r, z⟩ := y.1 e; ⟨c, s p, q, v, s r, z⟩, fun k m => let ⟨c, p, q, e, v, r, z⟩ := y.2 k m; ⟨c, s p, q, e, v, s r, z⟩⟩⟩
  disk := disk_vz
  boot g fs a r cx f := by
    obtain ⟨h, e, ⟨_, _, z, p, -⟩, k⟩ := boot_sf H (g := g) fs a r; rw [e]; dsimp only; rw [k.e, k.fs, k.hs, z]
    refine ⟨⟨p, rfl, nofun, f, fun _ => rfl, nofun⟩, rfl, rfl, fun u y => ?_, fun y κ => ?_, fun κ ⟨g', s⟩ n t v gz ky e1 e2 e3 => ?_⟩
    · rcases k.sh u y with ⟨_, _, _, _, y⟩ | ⟨-, -, _, y, -⟩; cases y; rw [z] at y; cases y
    · obtain ⟨⟨v, p, q⟩, -⟩ := boot_ok (g := g) cx f κ; subst y; exact ⟨fun _ => ⟨[], nil_mem cx, X.adv0 _, v, p, q, [], suffix_rfl, nil_suffix, Nat.le_refl _⟩, nofun⟩
    obtain ⟨_, _, _, _⟩ := g; obtain ⟨_, _, _, _⟩ := g'; cases e1; cases e2; simp only [Link.prog, State.disk, Prod.mk.injEq] at e3; obtain ⟨rfl, rfl⟩ := e3
    cases o : s.s.core with
    | none => obtain ⟨c, p, q, y⟩ := gz.1 (by simp [State.z, o]); exact ⟨n, Nat.le_add_right .., fun _ => ⟨c, p, X.disk _ q, y⟩, nofun⟩
    | some j =>
      have m := Option.mem_map_of_mem (fun k => (k.k, k.v, k.time, k.got)) o; cases ky _ (Option.mem_map_of_mem _ m); obtain ⟨c, p, q, rfl, u, mu, vu, y⟩ := gz.2 _ m; have := H.par.2.1
      refine ⟨c.length - 1, by show _ ≤ _ + L.bound.2; omega, fun _ => ⟨c, p, X.disk _ q, u, mu, ?_, c, suffix_rfl, y.elim (·.2.1) fun y => y.2.1 ▸ suffix_rfl, Nat.le_refl _⟩, nofun⟩
      have t := (v.kv _ m).1.2.1; simp only [Link.load, Option.map_some, Option.getD_some, find?_cons, decide_true, dite_true, (boot_eq ..).2.1, Option.filter_some]; rw [if_pos (decide_eq_true t)]; exact vu
  le := fun {C b t s} cx v κ n gz => by
    cases o : s.2.s.z.kv with
    | none => obtain ⟨c, p, -, _, -, -, d, q, -, r⟩ := gz.1 o; have := cx.long c p; have := q.length_le; exact ⟨by omega, fun _ _ => nofun, fun _ ⟨_, m, _⟩ => nomatch o.symm.trans m⟩
    | some k =>
      obtain ⟨c, p, -, rfl, u, mu, vu, y⟩ := gz.2 k o; refine ⟨cx.long c p, fun e ne _ => ?_, fun a ⟨j, m, va, ta, _⟩ => ⟨rfl, ?_⟩⟩
      · rcases y with ⟨-, y, z | rfl⟩ | ⟨y, rfl, z⟩; (have := cx.long u mu; omega); (cases eq_nil_of_suffix_nil y; exact absurd (length_eq_zero_iff.1 e.symm) ne)
        obtain ⟨⟨-, -, d, q, r⟩, -⟩ := v.kv k o; exact ⟨u, mu, rfl, k, o, vu, y, z (by have := cx.long d q; omega)⟩
      · cases o.symm.trans m; obtain ⟨-, rfl, -⟩ := y.resolve_left fun y => ta y.1; exact Nat.le_of_eq (va.size.symm.trans vu.size)
  lit l := ⟨lit_tip H l, fun _ => lit_on l⟩
  heard x cx := ⟨fun y m => (H.heard x cx).1 y (by simpa [Link.prog] using m), (H.heard x cx).2⟩
  step := fun {C b t s} co x cx v u hr => by
    obtain ⟨g, s⟩ := s
    obtain ⟨r1, r2, r3, r4, r5⟩ := res_step (X := X) (h := { s with out := [] }) (co := L.dn co) H st cx v rfl ⟨g, s, u, rfl⟩ hr
    refine ⟨r1, rfl, fun y => r2 fun e => (by simp only [show s.s.z.kv = none from e] at y; cases y), fun κ n gz ky => ?_⟩; obtain ⟨a1, a2, a3, a4⟩ := r5 κ n gz ky
    refine ⟨a1.imp fun _ y => ⟨y.1, y.2.1, fun u j z e => y.2.2 u j z.1 e z.2⟩, fun u y => sh_lit H r1 (r3 u y), r4, fun y => (a2 fun e => by rw [Option.isSome_map] at y; cases e ▸ y).imp_right fun ⟨p, q, r⟩ => ⟨p, by simpa [Option.isSome_iff_ne_none] using q, fun _ y => r.symm ▸ y⟩, fun u j z e => ⟨a3 u j z.1 e, z.2⟩,
      fun c l => (a4 c l).imp_right fun y => ⟨l.sz y, fun o => o.elim (fun o => y.on o.1 o.2) fun ⟨e, kn⟩ => e ▸ stale_step (h := { s with out := [] }) H v l kn⟩, fun o e => e ▸ look_shows (h := { s with out := [] }) H o.1 o.2⟩
  aim := fun {C b t κ s n u} cx v gz ky ⟨a, ua, p, e⟩ fi => by
    obtain ⟨k, o⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ ky); obtain ⟨c, mc, q, rfl, -⟩ := gz.2 k o; cases cx.uq _ _ ua (cx.ch _ mc) (X.fn p q)
    exact ⟨⟨(nomatch o.symm.trans ·), a, a, ua, ua, p, e, rfl, cx.deep _ mc, .inl rfl⟩, fi⟩
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.syncS
