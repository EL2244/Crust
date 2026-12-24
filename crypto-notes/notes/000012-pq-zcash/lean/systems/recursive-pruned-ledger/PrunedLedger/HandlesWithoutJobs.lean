import PrunedLedger.OneSideBox
import PrunedLedger.ReleasedRoots
import PrunedLedger.PairedRelease
import Ledger.HidingInvariant
/-! Without jobs, descriptors and ot stay handles -/
namespace PrunedLedger.One
open Hide M
variable {P : Rows} {U : Nat} {S : Setup} {rs : List Nat} {ω : K Tag Nat → Nat}
local notation "E" => envT (U := U) S rs
local notation "tt" => tm P (envT (U := U) S rs)
abbrev Fs := List (T × T)
structure Sg where (L : List (T × Nat)) (ans : List Nat) (n : T → T) (fs : Fs)
def Sg.Good (ω : K Tag Nat → Nat) (σ : Sg) : Prop := Fix ω σ.L σ.ans σ.n ∧ Keep σ.L σ.n σ.fs
def Sg.safe (ω : K Tag Nat → Nat) (p : Play Tag) (σ : Sg) : Prop := Safe ω p σ.L σ.ans σ.n σ.fs
def Sg.Ext (ω : K Tag Nat → Nat) (Δ : T → Prop) (σ σ' : Sg) : Prop :=
  σ'.Good ω ∧ σ.ans ⊆ σ'.ans ∧ σ.fs ⊆ σ'.fs ∧ ∀ x ∈ σ'.L, x ∈ σ.L ∨ Δ x.1
theorem Sg.Ext.trans {Δ a b c} (h : Sg.Ext ω Δ a b) (g : Sg.Ext ω Δ b c) : Sg.Ext ω Δ a c :=
  ⟨g.1, List.Subset.trans h.2.1 g.2.1, List.Subset.trans h.2.2.1 g.2.2.1, fun x hx => (g.2.2.2 x hx).elim (h.2.2.2 x) .inr⟩
def Rn (ω : K Tag Nat → Nat) (Δ : T → Prop) {α} (m : M α) (Q : α → Fs → List Nat → Prop) : Prop :=
  ∀ σ : Sg, σ.Good ω → ∀ k, (∀ a σ', σ.Ext ω Δ σ' → (∀ fs an, σ'.fs ⊆ fs → σ'.ans ⊆ an → Q a fs an) →
    σ'.safe ω (k a)) → σ.safe ω (m k)
variable {Δ : T → Prop}
theorem Rn.pure {α} {a : α} {Q} (h : ∀ fs an, Q a fs an) : Rn ω Δ (pure a : M α) Q :=
  fun σ g _ k => k a σ ⟨g, fun _ h => h, fun _ h => h, fun _ => .inl⟩ fun _ _ _ _ => h _ _
theorem Rn.bind {α β} {m : M α} {f : α → M β} {Q R} (h : Rn ω Δ m Q)
    (h' : ∀ a, Rn ω Δ (f a) fun b fs an => Q a fs an → R b fs an) : Rn ω Δ (m >>= f) R :=
  fun σ g k c => h σ g _ fun a σ1 e1 q => h' a σ1 e1.1 k fun b σ2 e2 r => c b σ2 (e1.trans e2)
    fun fs an s t => r fs an s t (q fs an (List.Subset.trans e2.2.2.1 s) (List.Subset.trans e2.2.1 t))
theorem Rn.mono {α} {m : M α} {Q R} (h : Rn ω Δ m Q) (i : ∀ a fs an, Q a fs an → R a fs an) : Rn ω Δ m R :=
  fun σ g k c => h σ g k fun a σ' e q => c a σ' e fun fs an s t => i _ _ _ (q fs an s t)
theorem Rn.each {α β} {f : α → M β} {Q : α → β → Fs → List Nat → Prop} : ∀ l : List α, (∀ a ∈ l, Rn ω Δ (f a) (Q a)) →
    Rn ω Δ (each f l) fun bs fs an => List.Forall₂ (fun a b => Q a b fs an) l bs
  | [], _ => .pure fun _ _ => .nil
  | a :: l, h => (h a (by simp)).bind fun _ => (Rn.each l fun a m => h a (by simp [m])).bind fun _ =>
      .pure fun _ _ q p => .cons p q
theorem Rn.dec {x} (m : Δ x) : Rn ω Δ (dec x) fun v fs _ => (x, .w v) ∈ fs := fun σ g _ c =>
  ⟨fun v kp => c v { σ with fs := (x, .w v) :: σ.fs } ⟨⟨g.1, kp⟩, fun _ h => h, fun _ h => .tail _ h, fun _ => .inl⟩ fun _ _ s _ => s (.head _),
    fun _ v n' f kp => c v ⟨_, _, n', _⟩ ⟨⟨f, kp⟩, fun _ h => h, fun _ h => .tail _ h,
      fun y hy => (List.mem_cons.1 hy).elim (fun e => .inr (e ▸ m)) .inl⟩ fun _ _ s _ => s (.head _)⟩
theorem Rn.shw {x} (m : Δ x) : Rn ω Δ (shw x) fun v fs _ => (x, .w v) ∈ fs := Rn.dec m
open Classical in
theorem Rn.eqT (x y) : Rn ω Δ (eqT x y) fun r fs _ => r = true → (x, y) ∈ fs := fun σ g _ c kp =>
  c _ { σ with fs := if σ.n x = σ.n y then (x, y) :: σ.fs else σ.fs } ⟨⟨g.1, kp⟩, fun _ h => h, fun _ h => by dsimp only; split; exacts [.tail _ h, h], fun _ => .inl⟩
    fun _ _ s _ r => s (by dsimp only; rw [if_pos (@of_decide_eq_true (σ.n x = σ.n y) (_) r)]; exact .head _)
theorem Rn.ask (c : Call) : Rn ω Δ (Play.ask c.1 c.2 : M Nat) fun v _ an => v ∈ an := fun σ g _ k v f _ =>
  k v { σ with ans := v :: σ.ans } ⟨⟨f, g.2⟩, fun _ h => .tail _ h, fun _ h => h, fun _ => .inl⟩ fun _ _ _ t => t (.head _)
abbrev Tt {α} : α → Fs → List Nat → Prop := fun _ _ _ => True
theorem Rn.memT (x l) : Rn ω Δ (memT x l) Tt := (Rn.each l fun y _ => .eqT x y).bind fun _ => .pure (by intros; trivial)
theorem Rn.nodupT : ∀ l, Rn ω Δ (nodupT l) Tt
  | [] => .pure (by intros; trivial)
  | x :: l => (Rn.memT x l).bind fun _ => (Rn.nodupT l).bind fun _ => .pure (by intros; trivial)
theorem Rn.acceptT (K ch k N) : Rn ω Δ (acceptT P K ch k N) Tt :=
  (Rn.eqT _ _).bind fun _ => (Rn.memT _ _).bind fun _ => (Rn.each _ fun _ _ => .eqT _ _).bind fun _ => .pure (by intros; trivial)
theorem Rn.evidT (ch N) : Rn ω Δ (evidT P ch N) Tt :=
  (Rn.each _ fun _ _ => .memT _ _).bind fun _ => (Rn.each _ fun _ _ => .memT _ _).bind fun _ => .pure (by intros; trivial)
theorem Rn.proveT (E' : Env U T) (e ch ℓ fee) : Rn ω Δ (proveT P E' e ch ℓ fee) Tt :=
  (Rn.each _ fun _ _ => .acceptT _ _ _ _).bind fun _ => (Rn.each _ fun _ _ => Rn.each _ fun _ _ => .evidT _ _).bind fun _ =>
    .pure (by intros; trivial)
theorem f2_left {α β} {R : α → β → Prop} {a} : ∀ {l l'}, List.Forall₂ R l l' → a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, m => by simp at m
  | _, _, .cons h t, m => (List.mem_cons.1 m).elim (fun e => ⟨_, .head _, e ▸ h⟩)
      fun m => have ⟨b, c, d⟩ := f2_left t m; ⟨b, .tail _ c, d⟩
theorem f2_uniq {α β} {R : α → β → Prop} (u : ∀ a b b', R a b → R a b' → b = b') :
    ∀ {l a b}, List.Forall₂ R l a → List.Forall₂ R l b → a = b
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [u _ _ _ h h', f2_uniq u t t']
theorem Rn.okT (K q) : Rn ω Δ (okT P K q) fun r fs _ => r = true → (1 ≤ q.n ∧ q.n ≤ (P.of q.ext).nmax ∧ q.vb.natAbs ≤ P.M) ∧
    ∀ x ∈ q.ins, (x.2.pk, (K.full .h x.1 x.2).pk .h) ∈ fs :=
  (Rn.nodupT _).bind fun _ => (Rn.each _ fun _ _ => .eqT _ _).bind fun _ => .pure fun _ _ h _ r => by
    have r := of_decide_eq_true r
    refine ⟨⟨r.1, r.2.1, r.2.2.1⟩, fun x m => ?_⟩
    obtain ⟨b, mb, g⟩ := f2_left h m
    exact g (List.all_eq_true.1 r.2.2.2.2.2.2.2.2.1 b mb)

def Dr : T → Prop
  | .w _ => True | .atom i => i % 2 = 0
  | .h t a => t ∉ [Tag.rng, .rk, .spr] ∧ (t = .co → ∃ l k, a = l ++ [.w k] ∧ k % 8 ≠ 6 ∧ (k % 8 = 7 → k < 24))
theorem dr_h {t a} (h : t ∉ [Tag.rng, .rk, .spr, .co] := by decide) : Dr (.h t a) := by simp_all [Dr]
theorem dr_co (K q z r i) (h : r < 6 ∨ r = 7 ∧ i < 3) : Dr (coin .h K q z r i) := ⟨by decide, fun _ => ⟨_, _, rfl, by omega⟩⟩
theorem dr_pay (y : Payee U) : Dr (y.get E) := by cases y; exacts [dr_h, trivial]
abbrev Has (fs : Fs) (x : T) (v : Nat) : Prop := (x, .w v) ∈ fs
def Rc (P : Rows) (E' : Env U T) (fs : Fs) (e : Entry U T) (Y : Form) : Prop :=
  Y.eff = ⟨e.q.n, e.q.vb, e.q.id, e.q.ext, Y.eff.memo, Y.eff.A⟩ ∧ List.Forall₂ (Has fs) (e.eff P E').A Y.eff.A ∧
  List.Forall₂ (fun x v => Has fs x.1 v.1 ∧ Has fs x.2 v.2) (e.pairs P E' Y.e) Y.pairs
structure J (P : Rows) (E' : Env U T) (ω : K Tag Nat → Nat) (σ : Sg) (ps : List (Entry U T)) (t : Bx) (u : List Nat) : Prop where
  good : σ.Good ω
  dr : ∀ x ∈ σ.L, Dr x.1
  ent : ∀ e ∈ ps, (∃ i ∈ u, e.z = .atom (2 * i + 1)) ∧ (1 ≤ e.q.n ∧ e.q.n ≤ (P.of e.q.ext).nmax ∧ e.q.vb.natAbs ≤ P.M) ∧
    Dr e.q.pks ∧ ∀ y ∈ e.q.outs, Dr y.1
  nd : (ps.map (·.z)).Nodup
  rel : ∀ ρ ∈ t.rel, ∃ e, ps[ρ.1]? = some e ∧ Rc P E' σ.fs e ρ.2.1
  ots : ∀ v ∈ t.ots, ∃ e ∈ ps, ∃ i, Has σ.fs (.h .ot (e.slot E' i)) v
variable {σ σ' : Sg} {ps : List (Entry U T)} {t : Bx} {u : List Nat} {e e' : Entry U T}
theorem J.ext (j : J P E ω σ ps t u) (x : σ.Ext ω Dr σ') (l) : J P E ω σ' ps t (l ++ u) :=
  have s := x.2.2.1
  ⟨x.1, fun y m => (x.2.2.2 y m).elim (j.dr y) id, fun e m => (j.ent e m).imp_left fun ⟨i, a, b⟩ => ⟨i, List.mem_append_right _ a, b⟩,
    j.nd, fun ρ m => let ⟨e, a, b, c, d⟩ := j.rel ρ m; ⟨e, a, b, c.imp fun _ _ g => s g, d.imp fun _ _ g => ⟨s g.1, s g.2⟩⟩,
    fun v m => let ⟨e, a, i, b⟩ := j.ots v m; ⟨e, a, i, s b⟩⟩
section
variable (j : J P (envT S rs) ω σ ps t u)
include j
theorem J.val {x v} (m : Has σ.fs x v) : σ.n x = .w v := (j.good.2 _ m).1.trans (j.good.1.w v)
theorem J.z (m : e ∈ ps) : σ.n e.z = e.z ∧ ¬ e.z.IsW := by
  obtain ⟨i, -, q⟩ := (j.ent e m).1; rw [q]
  refine ⟨j.good.1.atom _ fun y m s => ?_, id⟩
  have := j.dr y m; generalize y.1 = x at *; cases x <;> simp only [Same, Dr] at s this; omega
theorem J.up {c x l} (h : c ∈ [Tag.rng, .rk, .spr]) (s : Sec σ.n x) : Sec σ.n (.h c (x :: l)) :=
  j.good.1.sec' (fun y m g => by
    have := j.dr y m; generalize y.1 = x at *; cases x <;> simp only [Same] at g
    exact this.1 (g.1 ▸ h)) (fun o => s (o _ (.head _))) id
theorem J.co (m : e ∈ ps) {r i} (h : r = 6 ∨ r = 7 ∧ 3 ≤ i) : Sec σ.n (e.co E r i) :=
  j.good.1.sec' (fun y my g => by
    have := j.dr y my; generalize y.1 = x at *; cases x <;> try exact g
    obtain ⟨l, k, rfl, a⟩ := this.2 g.1.symm
    have := g.2; rw [coinArgs, List.map_append, List.map_append] at this
    have := (List.append_inj' this rfl).2
    simp only [List.map_cons, cast_w, j.good.1.w, List.cons.injEq, Tm.w.injEq] at this; omega)
    (fun o => (j.z m).2 ((j.z m).1 ▸ o _ (.tail _ (.head _)))) id
theorem J.zt (m : e ∈ ps) (i) : Sec σ.n (zeta .h ((E).K e.a) e.q e.z i) := by
  rcases Ctx.zt_form (S := S) (rs := rs) e i with q | ⟨l, q⟩ <;> rw [q]
  exacts [j.co m (.inl rfl), j.up (by simp) (j.co m (.inl rfl))]
theorem J.shut (m : e ∈ ps) (i) : ¬ Opened σ.n (tt (.A e i)) := fun o =>
  j.up (by simp) (j.up (by simp) (j.zt m i)) (o _ (.head _))
theorem J.inj (m : e ∈ ps) (m' : e' ∈ ps) {i i'} (q : σ.n (tt (.A e i)) = σ.n (tt (.A e' i'))) : e.z = e'.z ∧ i = i' := by
  have F := j.good.1
  have a := F.same_closed (j.shut m i) id (j.shut m' i') id q
  have a := F.same_sec (j.up (by simp) (j.up (by simp) (j.zt m i))) (List.cons.inj a.2).1
  have a := F.same_sec (j.up (by simp) (j.zt m i)) (List.cons.inj a.2).1
  have s : Same σ.n _ (zeta .h ((E).K e'.a) e'.q e'.z i') := F.same_sec (j.zt m i) (List.cons.inj a.2).1
  have s : Same σ.n (e.co E 6 i) (e'.co E 6 i') := by
    rcases Ctx.zt_form (S := S) (rs := rs) e i with q | ⟨l, q⟩ <;>
      rcases Ctx.zt_form (S := S) (rs := rs) e' i' with q' | ⟨l', q'⟩ <;> rw [q, q'] at s
    exacts [s, Tag.noConfusion s.1, Tag.noConfusion s.1, F.same_sec (j.co m (.inl rfl)) (List.cons.inj s.2).1]
  have := s.2; rw [coinArgs, coinArgs, List.map_append, List.map_append] at this
  have := List.append_inj' this rfl
  simp only [List.map_cons, cast_w, F.w, List.cons.injEq, Tm.w.injEq, (j.z m).1, (j.z m').1] at this
  exact ⟨this.1.2.1, by omega⟩
theorem J.hid {x v} (m : Has σ.fs x v) (o : ¬ Opened σ.n x) (w : ¬ x.IsW) : v ∉ 0 :: σ.ans := by
  obtain ⟨y, a, s⟩ := j.good.1.entry (j.val m) o w
  rw [List.mem_cons, not_or]
  exact ⟨fun e => (List.nodup_cons.1 j.good.1.nodup).1 (List.mem_map.2 ⟨_, a, e⟩), fun h => o (s.symm'.opened (j.good.1.ans _ a h))⟩
omit j in
theorem Rc.c {fs Y} (r : Rc P E fs e Y) : Y.eff.c = e.q.c (P.of e.q.ext) := by
  simpa [Entry.eff, Entry.plan, PrunedLedger.plan, Eff.c] using r.2.1.length_eq.symm
omit j in
theorem Rc.a {fs Y i} (r : Rc P E fs e Y) (hj : i < Y.eff.c) : Has fs (tt (.A e i)) (Y.eff.a i) := by
  have l : i < (e.eff P E).A.length := lt_of_lt_of_eq hj r.2.1.length_eq.symm
  have := r.2.1.get (i := i) l hj
  rw [← eff_a e (r.c ▸ hj)]
  simpa [Eff.a, List.getD, show i < Y.eff.A.length from hj, show i < (e.eff P E).A.length from l] using this
theorem J.lose (hP : P.Ok) {Tb : M.Table} (hT : Tb.Ok) {S' dc H b} (an : ∀ c ∈ b.L, c.val H ∈ σ.ans) : ¬ Won P Tb S' dc t H b := by
  rintro ⟨s1, s2, C, re, c, ch, d, x, m, ⟨w, mw, g⟩, no⟩
  have a : ∀ w, w ∉ 0 :: σ.ans → ¬ Ans H b w := fun w n q => n (List.cons_subset_cons 0 (List.forall_mem_map.2 an) q)
  have hd : ∀ ρ ∈ t.rel, ∀ i < ρ.2.1.eff.c, ¬ Ans H b (ρ.2.1.eff.a i) := fun ρ m i hi =>
    let ⟨e, q, r⟩ := j.rel ρ m; a _ (j.hid (r.a hi) (j.shut (List.mem_of_getElem? q) i) id)
  have uq : ∀ x v v', Has σ.fs x v → Has σ.fs x v' → v = v' := fun x v v' a b => Tm.w.inj ((j.val a).symm.trans (j.val b))
  refine no (held hP hT (re.good C) (clean_ag (on_ag _) C) d (Hd := (¬ Ans H b ·)) ⟨fun ρ m => ?_,
    fun ρ m ρ' m' i hi i' hi' q => ?_, fun ρ m ρ' m' q => ?_, fun ρ m => hd ρ (s1 m), nofun⟩
    (fun w q n => n (q.mono (on_ag' _) fun _ => id)) m (fun v m => ?_) ⟨w, mw, g.elim (fun g => ?_) id⟩)
  · obtain ⟨e, q, r⟩ := j.rel ρ (s1 m); have n := (j.ent e (List.mem_of_getElem? q)).2.1
    have c := r.c; have l := r.2.2.length_eq; rw [pairs_eq hP e _ 0] at l
    rw [N1, r.1]; exact ⟨n.1, n.2.1, by simpa using l.symm, c, n.2.2⟩
  · obtain ⟨e, g, r⟩ := j.rel ρ (s1 m); obtain ⟨e', g', r'⟩ := j.rel ρ' (s1 m')
    have := j.inj (List.mem_of_getElem? g) (List.mem_of_getElem? g') ((j.val (r.a hi)).trans (q ▸ (j.val (r'.a hi')).symm))
    exact ⟨(List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 g).1) j.nd).1 (by simp [g, g', this.1]), this.2⟩
  · obtain ⟨e, g, r⟩ := j.rel ρ (s1 m); obtain ⟨e', g', r'⟩ := j.rel ρ' (s1 m')
    cases g.symm.trans (q ▸ g')
    exact ⟨r.1.trans (by rw [f2_uniq uq r.2.1 r'.2.1, r'.1]), fun q => f2_uniq
      (fun x v v' a b => Prod.ext (uq _ _ _ a.1 b.1) (uq _ _ _ a.2 b.2)) r.2.2 (q ▸ r'.2.2)⟩
  · obtain ⟨e, q, i, f⟩ := j.ots v (s2 m)
    exact a _ (j.hid f (fun o => j.co q (by omega) (o _ (.head _))) id)
  · obtain ⟨ρ, m, g⟩ := List.mem_flatMap.1 g; obtain ⟨i, hi, rfl⟩ := Eff.mem_A.1 g; exact hd ρ m i hi
end
theorem dr_A (e : Entry U T) : ∀ x ∈ (e.eff P E).A, Dr x := List.forall_mem_map.2 fun _ _ => dr_h
theorem move (hP : P.Ok) {h : Hon U T} (j : J P E ω σ h.plans t u) {m : Move U} (ok : Plain u m) {B k}
    (nx : ∀ r σ', J P E ω σ' r.2.1.plans (t.note m r.1) (zOf m ++ u) → σ'.safe ω (k r)) : σ.safe ω (moveT P S rs h B m k) := by
  have sh : ∀ l {K}, (∀ x ∈ l, Dr x) → (∀ vs σ', J P E ω σ' h.plans t u → σ'.safe ω (K vs)) → σ.safe ω (each shw l K) :=
    fun l _ d g => Rn.each l (fun x m => .shw (d x m)) σ j.good _ fun vs σ' x _ => g vs σ' (j.ext x [])
  cases m with
  | job | jobS | press | steal => cases ok
  | address a i => exact sh _ (by simpa using dr_pay (.addr a i)) fun _ _ => nx (_, _, _) _
  | list => exact sh _ (List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 dr_h⟩) fun _ _ => nx (_, _, _) _
  | cache => exact sh _ (List.forall_mem_singleton.2 dr_h) fun _ _ => nx (_, _, _) _
  | view a =>
    refine sh _ ?_ fun _ _ => nx (_, _, _) _
    simp only [envT, Setup.env, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons]
    exact ⟨⟨fun _ _ => ⟨dr_h, dr_h, nofun⟩, trivial, dr_h, nofun⟩, dr_h, by cases S.acct a <;> exact dr_h, nofun⟩
  | corrupt a =>
    simp only [moveT, Move.shows]
    by_cases c : a ∈ h.chosen
    · rw [if_pos c]; exact nx (_, _, _) _ j
    rw [if_neg c]
    refine sh _ ?_ fun _ _ => nx (_, { h with corrupt := a :: h.corrupt }, _) _
    simp only [envT, Setup.env, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨⟨fun _ _ => ⟨dr_h, dr_h, nofun⟩, trivial, dr_h, nofun⟩, fun _ _ => Nat.mul_mod_right ..⟩
  | opn x =>
    suffices d : let N := x.get P E h; Dr N.pk ∧ Dr N.ψ ∧ Dr N.rcm from
      sh _ (by simp only [List.forall_mem_cons]; exact ⟨d.1, trivial, d.2.1, d.2.2, nofun⟩) fun _ _ => by
        cases x <;> exact nx (_, _, _) _
    cases x with
    | plain => exact ⟨trivial, trivial, trivial⟩
    | change p fee =>
      simp only [NoteName.get]; cases q : h.plans[p]? with
      | none => exact ⟨trivial, trivial, trivial⟩
      | some e =>
        refine ⟨(j.ent e (List.mem_of_getElem? q)).2.2.1, ?_, dr_co _ _ _ _ _ (by simp)⟩
        simp only [Option.map_some, Option.getD_some, Entry.change, Eff.a, List.getD]
        cases g : (e.eff P E).A[e.q.c (P.of e.q.ext) - 1]?; exacts [trivial, dr_A e _ (List.mem_of_getElem? g)]
    | out p i =>
      simp only [NoteName.get]; cases q : h.plans[p]? with
      | none => exact ⟨trivial, trivial, trivial⟩
      | some e =>
        simp only [Option.bind_some, Entry.out]; cases g : e.q.outs[i]? with
        | none => exact ⟨trivial, trivial, trivial⟩
        | some y => exact ⟨(j.ent e (List.mem_of_getElem? q)).2.2.2 y (List.mem_of_getElem? g), dr_h, dr_co _ _ _ _ _ (by simp)⟩
  | credit => exact Rn.acceptT _ _ _ _ σ j.good _ fun b σ' x _ => nx (_, _, _) _ (j.ext x [])
  | plan a q z =>
    obtain ⟨i, ni, rfl⟩ := ok
    refine Rn.okT (Δ := Dr) _ _ σ j.good _ fun b σ1 x1 q1 => ?_
    dsimp only
    split
    case isFalse => exact nx (_, _, _) _ (j.ext x1 [i])
    rename_i c
    refine Rn.dec (dr_co _ _ _ _ _ (by simp)) σ1 x1.1 _ fun mask σ2 x2 _ => ?_
    refine Rn.each _ (fun i m => .dec (dr_co _ _ _ _ _ (by simp))) σ2 x2.1 _ fun ord σ3 x3 _ => ?_
    refine Rn.each (Δ := Dr) _ (fun x m => .shw (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact dr_h)) σ3 x3.1 _ fun os σ4 x4 q4 => ?_
    refine Rn.each (Δ := Dr) _ (fun c m => .ask c) σ4 x4.1 _ fun cs σ5 x5 _ => nx (_, _, _) _ ?_
    have g := j.ext (x1.trans (x2.trans (x3.trans (x4.trans x5)))) [i]
    refine ⟨g.1, g.2, List.forall_mem_append.2 ⟨g.3, List.forall_mem_singleton.2 ⟨⟨i, .head _, rfl⟩,
      (q1 _ _ (fun _ => id) (fun _ => id) c.2).1, dr_pay _, List.forall_mem_map.2 fun _ _ => dr_pay _⟩⟩, ?_,
      fun ρ m => (g.5 ρ m).imp fun e a => ⟨(List.getElem?_append_left (List.getElem?_eq_some_iff.1 a.1).1).trans a.1, a.2⟩,
      List.forall_mem_append.2 ⟨fun v m => ?_, fun v m => (g.6 v m).imp fun e a => ⟨List.mem_append_left _ a.1, a.2⟩⟩⟩
    · simp only [Hon.add, List.map_append]
      refine List.nodup_append.2 ⟨j.nd, by simp, List.forall_mem_map.2 fun e m => List.forall_mem_singleton.2 fun g => ?_⟩
      obtain ⟨i', a, b⟩ := (j.ent e m).1
      have := Tm.atom.inj (b.symm.trans g); exact ni ((show i' = i by omega) ▸ a)
    · obtain ⟨y, my, f⟩ := f2_left (q4 _ _ x5.2.2.1 x5.2.1).flip m
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 my
      exact ⟨_, List.mem_append_right _ (.head _), l, f⟩
  | release p ch ℓ fee =>
    simp only [moveT]
    cases q : h.plans[p]? with
    | none => exact nx (_, _, _) _ j
    | some e =>
      refine Rn.proveT (Δ := Dr) _ _ _ _ _ σ j.good _ fun b σ1 x1 _ => ?_
      dsimp only
      split
      case isFalse => exact nx (_, _, _) _ (j.ext x1 [])
      have dp : ∀ x ∈ e.pairs P E (ep P ℓ), Dr x.1 ∧ Dr x.2 := List.forall_mem_flatMap.2 fun c _ =>
        List.forall_mem_map.2 fun a _ => by cases a <;> exact ⟨dr_h, dr_h⟩
      refine Rn.bind (Δ := Dr) (R := fun r fs _ => ∃ Y an B', r = (.form Y an, h, B') ∧ Rc P E fs e Y)
        (Rn.each _ fun x m => .shw (dr_A e x m)) (fun A => Rn.bind (Rn.each
          (Q := fun x (v : Nat × Nat) fs _ => Has fs x.1 v.1 ∧ Has fs x.2 v.2) _ fun x m =>
            (Rn.shw (dp x m).1).bind fun _ => (Rn.shw (dp x m).2).bind fun _ => .pure fun _ _ a b => ⟨b, a⟩) fun ps =>
          (Rn.shw dr_h).bind fun _ => (Rn.shw dr_h).bind fun _ => (Rn.shw dr_h).bind fun _ => .pure fun _ _ a b c d f =>
            ⟨_, _, _, rfl, rfl, f, d⟩) σ1 x1.1 k fun r σ2 x2 g => ?_
      obtain ⟨Y, an, t, rfl, rc⟩ := g _ _ (fun _ h => h) (fun _ h => h)
      have g := j.ext (x1.trans x2) []
      exact nx _ _ ⟨g.1, g.2, g.3, g.4, List.forall_mem_cons.2 ⟨⟨e, q, rc⟩, g.5⟩, g.6⟩
theorem asks {h B} : ∀ (D : List Call) {k : Hash Nat → Adv U} {σ : Sg}, σ.Good ω → (∀ H σ', σ.Ext ω Dr σ' →
    (∀ c ∈ D, c.val H ∈ σ'.ans) → σ'.safe ω (gameT P S rs (k H) h B)) → σ.safe ω (gameT P S rs (askA D k) h B)
  | [], _, σ, g, c => c _ σ ⟨g, fun _ => id, fun _ => id, fun _ => .inl⟩ nofun
  | d :: D, _, σ, g, c => Rn.ask d σ g _ fun v σ1 x q => asks D x.1 fun H σ2 y a => c _ σ2 (x.trans y) fun e m => by
    simp only [Call.val]; split
    exacts [q _ _ y.2.2.1 y.2.1, a e ((List.mem_cons.1 m).resolve_left ‹_›)]
theorem safe (hP : P.Ok) {Tb : M.Table} (hT : Tb.Ok) {S' dc} (A : Adv1 U) (f : A.Free []) (ω n) (F : Fix ω [] [] n) :
    Safe ω (play P S (A.run P Tb S' dc .init)) [] [] n [] := by
  have g : ∀ rs σ h B t u, J P (envT S rs) ω σ h.plans t u → A.Free u → σ.safe ω (gameT P S rs (A.run P Tb S' dc t) h B) := by
    clear f; intro rs
    induction A with
    | out b => exact fun σ h B t u j _ => asks _ j.good fun H σ' x a => @decide_eq_false _ (_) ((j.ext x []).lose hP hT a)
    | ask c k ih => exact fun σ h B t u j f => Rn.ask c σ j.good _ fun v σ' x _ => ih v _ _ _ _ _ (j.ext x []) (f v)
    | move m k ih => exact fun σ h B t u j f => move hP j f.1 fun r σ' j' => ih _ _ _ _ _ _ j' (f.2 _)
  exact Rn.each (Δ := Dr) _ (fun a m => .dec dr_h) ⟨[], [], n, []⟩ ⟨F, nofun⟩ _ fun rs σ x _ => g rs σ _ _ _ _
    ⟨x.1, fun y m => (x.2.2.2 y m).resolve_left nofun, nofun, .nil, nofun, nofun⟩ f
end PrunedLedger.One
