import WalletProgram.AdapterStepLemmas
import WalletProgram.QuietPairClauses
/-! QUIET, shape clause, for the wallet program. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HostCore List
open LedgerRules.HushGames (Em Ln Nt3 tips)
variable {N : HushGames.Net} {E : Env} {L : Link N E} (Φ : LawF E) (τ : N.I → Array E.I × List Nat)      -- τ: ids and units of the chain that a tip names
/-- v is the chain of tip t, as a host born at n keeps it -/
def TV (n : Nat) (t : N.I) (v : Vw E) : Prop := v.1 = (τ t).1 ∧ v.2.1 = (τ t).1.size ∧ n ≤ v.2.1 ∧ ∀ m, n ≤ m → v.2.2.take (v.2.1 - m) = (τ t).2.take (v.2.1 - m)
inductive TVs (n : Nat) : List N.I → List (Vw E) → Prop | nil : TVs n [] [] | cons {t v a b} : TV τ n t v → TVs n a b → TVs n (t :: a) (v :: b)
abbrev tx (p : Id E) : N.I := L.up (E.txid p.2.2)
variable (S : L.prog.St → List (Nat × N.I) → Prop) (A : Nat → HushGames.Act N.I → Prop) (K : Nat → N.I → Prop)
/-- what the other invariants give of unmixed snapshots (state, know), acts and requests -/
structure Pm : Prop where
  view : ∀ {s kn}, S s kn → ∀ k ∈ s.2.s.core, k.v.chain.length = (τ (L.up k.v.tip)).1.size ∧ (k.v.held ≠ [] → TV τ s.1.born (L.up k.v.tip) (vw (E := L.env s.1) k.v))
  kno : ∀ {s kn}, S s kn → ∀ p ∈ s.2.ef, (∃ i, (i, tx (L := L) p) ∈ kn) ∧ E.ins p.2.2 ≠ []
  uq : ∀ {s kn s' kn'}, S s kn → S s' kn' → ∀ p ∈ s.2.ef, ¬Φ.rigid p.2.2 → ∀ i j, (i, tx (L := L) p) ∈ kn' → (j, tx (L := L) p) ∈ kn' → i = j
  nw : ∀ {s kn s' kn'}, S s kn → S s' kn' → ∀ p ∈ s'.2.ef, ¬Φ.rigid p.2.2 → ∀ k ∈ s.2.s.core, Frs s.2 k p → ∀ i, (i, tx (L := L) p) ∉ kn
  solo : ∀ {s kn i y ln lg v fee an w}, S s kn → ∀ p ∈ s.2.ef, K i (tx (L := L) p) → A i (.pay y ln lg v) → Pv (L := L) p.2.2 fee an w → (ln && N.pub (N.tx (L.form w)) == 0) = false → ¬Φ.rigid p.2.2 ∧ p.2.1 = L.aid i
  act : ∀ {i j a b}, A i a → A j b → L.aid i = L.aid j → a = b
def Rel (n : Nat) (a : Nt3 N) (γ : E.I → List (Vw E)) (p : Id E) : Prop := (∃ i, (i, tx (L := L) p) ∈ a.1) ∧ (¬Φ.rigid p.2.2 → ∃ ts t, tips a.2.1 (tx (L := L) p) = ts ++ [t] ∧ TVs τ n ts (γ (E.txid p.2.2)) ∧ Org (L := L) Φ A (τ t).1.size p)
def Cm (n : Nat) (c : List (Nat × N.I) × List N.I × N.Form) : Prop := ∃ (p : Id E) (w fee an : _), c.2.2 = L.form w ∧ Pv (L := L) p.2.2 fee an w ∧ (∃ s kn, S s kn ∧ p ∈ s.2.ef) ∧
  (¬Φ.rigid p.2.2 → ∃ vs ts t z, c.2.1 = ts ++ [t] ∧ TVs τ n ts vs ∧ rep Φ p.2.2 vs = some (fee, an, z) ∧ Org (L := L) Φ A (τ t).1.size p)
def Dm (a : Nt3 N) (γ : E.I → List (Vw E)) : Prop := (∀ x, γ x ≠ [] → ∃ i, (i, L.up x) ∈ a.1) ∧ ∀ y ∈ a.2.1, ∃ i, (i, y.1) ∈ a.1
def Nst (n : Nat) (l : List (Id E)) (a : Nt3 N) (γ : E.I → List (Vw E)) : Prop := (∀ p ∈ l, Rel (L := L) Φ τ A n a γ p) ∧ Dm (L := L) a γ ∧ ∀ c ∈ a.2.2, Cm Φ τ S A n c
variable {Φ τ S A K} (B : LawB L) (Z : LawZ L Φ) (M : Pm Φ τ S A K) {n : Nat}
theorem tips_cons {sh : List (N.I × N.I)} {x y t} : tips ((y, t) :: sh) x = if y = x then t :: tips sh x else tips sh x := by unfold tips; rw [filter_cons]; split <;> simp_all
theorem rep_same {n' p ts vs vs'} (a : TVs τ n ts vs) (b : TVs τ n' ts vs') : rep Φ p vs = rep Φ p vs' ∧ ∀ z ∈ rep Φ p vs, n ≤ z.2.2.2 ∧ n' ≤ z.2.2.2 := by
  induction a generalizing vs' with | nil => cases b; exact ⟨rfl, nofun⟩ | cons x _ i => ?_
  cases b with | cons y b => ?_
  obtain ⟨e, z⟩ := i b; have l := x.2.1.trans y.2.1.symm; refine ⟨?_, fun _ m => by cases m; exact ⟨x.2.2.1, Nat.le_trans y.2.2.1 (Nat.le_of_eq l.symm)⟩⟩
  rw [rep, rep, ← e]; cases o : rep Φ p _ <;> simp only [nxt, Option.elim, x.1, y.1, l]
  rw [y.2.2.2 _ (z _ o).2, ← l, x.2.2.2 _ (z _ o).1]
include Z in
theorem em_fall {g vf t os a b s kn} (e : Em (P := L.prog) t os a b) (h : S s kn) (u : ∀ p ∈ s.2.ef, ¬Φ.rigid p.2.2 → ∀ i j, (i, tx (L := L) p) ∈ b.1 → (j, tx (L := L) p) ∈ b.1 → i = j) :
    ∀ {pk γ}, sends os = pk.map (L.form ·.1) → Outs (Φ.at (L := L) g) vf s.2.ef γ pk → (pk ≠ [] → TV τ n t (vw (E := L.env g) vf)) → Nst Φ τ S A n s.2.ef a γ → Nst Φ τ S A n s.2.ef b (aft (E := L.env g) γ vf pk) := by
  induction e with
  | nil => intro pk _ e _ _ w; cases pk; exact w; cases e
  | @skip o _ _ _ k _ i => exact fun e => i u (.trans (by cases o <;> first | rfl | exact absurd rfl (k _ _)) e)
  | ask k e i =>
    refine fun z o v w => i u z o v ⟨fun p m => ?_, ⟨fun x y => (w.2.1.1 x y).imp fun _ => mem_cons_of_mem _, fun y m => (mem_cons.1 m).elim (fun e => by rw [e]; exact ⟨_, mem_cons_self⟩) fun m => (w.2.1.2 y m).imp fun _ => mem_cons_of_mem _⟩, w.2.2⟩
    obtain ⟨⟨j, r⟩, q⟩ := w.1 p m; refine ⟨⟨j, mem_cons_of_mem _ r⟩, fun nr => ?_⟩; rw [tips_cons, if_neg fun c => k ?_]; exact q nr
    have u := u p m nr; rw [← c] at r u; rw [u _ j (e.sub.2 mem_cons_self) (e.sub.2 (mem_cons_of_mem _ r))]; exact r
  | send e i =>
    intro pk γ z o v w; cases pk; cases z
    rename_i y pk; obtain ⟨rfl, z'⟩ := cons.inj z; obtain ⟨⟨m, -, fee, an, _, _, _, _, _, p1, p2, p3⟩, o⟩ := o; have pv : Pv (L := L) y.2.plan fee an y.1 := ⟨_, _, _, _, _, _, p1, p2⟩
    have v := v nofun; rw [Z.form pv] at i; obtain ⟨r, q⟩ := w.1 _ m
    refine i u (pk := pk) (γ := put1 (E := L.env g) γ vf (E.txid y.2.plan)) z' o (fun _ => v) ⟨fun p m => ?_, ⟨fun x c => ?_, fun x m => (mem_cons.1 m).elim (fun e => by rw [e]; exact r) (w.2.1.2 x)⟩, fun c k => (mem_cons.1 k).elim (fun c => ?_) (w.2.2 c)⟩
    · refine ⟨(w.1 p m).1, fun nr => ?_⟩; obtain ⟨ts, t1, q1, q2, q3⟩ := (w.1 p m).2 nr; rw [tips_cons, put1]; by_cases c : E.txid p.2.2 = E.txid y.2.plan
      · rw [if_pos (congrArg _ c.symm), if_pos (by exact c)]; exact ⟨_ :: ts, t1, congrArg _ q1, .cons v q2, q3⟩
      · rw [if_neg fun d => c (by rw [← Z.du (E.txid _), ← show _ = L.up _ from d, Z.du]), if_neg (by exact c)]; exact ⟨ts, t1, q1, q2, q3⟩
    · unfold put1 at c; split at c; (rename_i d; cases d; exact r); exact w.2.1.1 x c
    · rw [c]; exact ⟨idOf y.2, y.1, fee, an, rfl, pv, ⟨s, kn, h, m⟩, fun nr => let ⟨ts, t0, q1, q2, q3⟩ := q nr; let ⟨z, p3⟩ := p3.resolve_left nr; ⟨_, _ :: ts, t0, z, congrArg _ q1, .cons v q2, rep_at Φ _ ▸ p3, q3⟩⟩
theorem em_new {t os a b x} (e : Em (P := L.prog) t os a b) (u : ∀ i j, (i, x) ∈ b.1 → (j, x) ∈ b.1 → i = j) (z : sends os = []) :
    ((∃ i, (i, x) ∈ a.1) → tips b.2.1 x = tips a.2.1 x) ∧ ((∀ i, (i, x) ∉ a.1) → (∃ i, (i, x) ∈ b.1) → tips b.2.1 x = t :: tips a.2.1 x) := by
  induction e with
  | nil => exact ⟨fun _ => rfl, fun n ⟨i, m⟩ => absurd m (n i)⟩
  | @skip o _ _ _ k _ i => exact i u (.trans (by cases o <;> first | rfl | exact absurd rfl (k _ _)) z)
  | send => cases z
  | @ask _ j q _ _ _ k e i =>
    have i := i u z; rw [tips_cons] at i; split at i <;> rename_i c
    · subst c; exact ⟨fun ⟨y, m⟩ => absurd (u _ _ (e.sub.2 (mem_cons_of_mem _ m)) (e.sub.2 mem_cons_self) ▸ m) k, fun _ _ => i.1 ⟨_, mem_cons_self⟩⟩
    · exact ⟨fun m => i.1 (m.imp fun _ => mem_cons_of_mem _), fun n => i.2 fun y m => (mem_cons.1 m).elim (fun d => c (Prod.mk.inj d).2.symm) (n y)⟩
include B in
theorem boot_hi {g fs v r γ u} (c : ∀ f ∈ fs, Inj (E := E) (f.2.2.2.1.map idOf) ∧ ∀ q ∈ f.2.2.2.1, Fil Φ γ q) : let y := L.prog.boot g fs v r
    HI Φ γ y.1.2 u ∧ sends y.2 = [] ∧ y.1.2.ef = fs.flatMap (·.2.2.2.1.map idOf) := by
  have wk {h : Host L g} (k : HI Φ γ h 0) : HI Φ γ h u := ⟨⟨Nat.le_trans k.1.1 (Nat.zero_le _), k.1.2⟩, k.2, k.3⟩
  simp only [Link.prog]; generalize Option.map _ (Option.filter _ r) = ro; generalize hx : foldl _ _ _ = x
  have ns : syncs (start (E := L.env g) (L.load g fs) ro).2 = [] ∧ packs (start (E := L.env g) (L.load g fs) ro).2 = [] := by
    simp only [start]; split; exact ⟨rfl, rfl⟩; cases ro; exact ⟨rfl, rfl⟩; exact ⟨(sa ..).trans (append_eq_nil_iff.2 ⟨no_sync fun _ => rfl, rfl⟩), (pa ..).trans (append_eq_nil_iff.2 ⟨no_pack fun _ => rfl, rfl⟩)⟩
  have k := emits_keep B (co := E.gen) (a := (L.ora · [] [] [])) (h := { s := (start (E := L.env g) (L.load g fs) ro).1, e := L.boot g.born v, fs }) ⟨Nat.le_refl 0, rfl, fun _ => rfl⟩ ns.1
  have m := emit_sd (now := 0) (co := E.gen) (a := (L.ora · [] [] [])) B (start (E := L.env g) (L.load g fs) ro).2 (h := { s := (start (E := L.env g) (L.load g fs) ro).1, e := L.boot g.born v, fs }) rfl
  rw [hx] at k m; rw [ns.2] at m; have e := m.2.1 rfl; have o : x.s.core = none := congrArg State.core e
  have i : HI Φ γ x 0 := ⟨k.1, e ▸ ⟨nofun, nofun, nofun⟩, fun _ => ⟨congrArg State.pend e, congrArg State.held e, k.2.2 ▸ c⟩⟩
  have f : x.ef = fs.flatMap (·.2.2.2.1.map idOf) := by simp only [Host.ef, o, k.2.2]; rfl
  split; rotate_left; exact ⟨wk i, m.1, f⟩
  have z := run_cold B (co := E.gen) (a := (L.ora · [] [] [])) i o (i := .user .found) trivial; exact ⟨wk z.1.hi, z.1.1.trans m.1, (z.2 nofun).2.trans f⟩
include B Z M
theorem line {s a u} (h : Ln S A False n s a u) : S s a.1 ∧ s.1.born = n ∧ ∃ γ, HI Φ γ s.2 (1000 * u) ∧ Nst Φ τ S A n s.2.ef a γ := by
  have v0 (g) : View (L.env g).sys := ⟨E.gen, #[], #[], [], [], [], [], #[]⟩
  have still {t os a b s kn γ s'} (e : Em (P := L.prog) t os a b) (y : S s' b.1) (x : S s kn) (z : sends os = []) (w : Nst Φ τ S A n s.2.ef a γ) : Nst Φ τ S A n s.2.ef b γ :=
    em_fall Z (g := s.1) (vf := v0 _) (pk := []) e x (M.uq x y) z trivial (absurd rfl) w
  induction h with
  | wait _ l i => exact ⟨i.1, i.2.1, i.2.2.imp fun _ k => ⟨⟨⟨Nat.le_trans k.1.1.1 (by omega), k.1.1.2⟩, k.1.2, k.1.3⟩, k.2⟩⟩
  | @new g v r _ _ _ u b y e x => subst y; have z := boot_hi (g := g) (v := v) (r := r) (u := 1000 * u) (Φ := Φ) (fs := []) (γ := fun _ => []) B nofun; exact ⟨x, b, _, z.1, still e x x z.2.1 ⟨z.2.2 ▸ nofun, ⟨fun _ => absurd rfl, nofun⟩, nofun⟩⟩
  | @load s _ g v r _ _ _ u _ b y e x i =>
    subst y; obtain ⟨p, -, γ, k, w⟩ := i
    have d : (∀ f ∈ (L.prog.disk s).1, Inj (E := E) (f.2.2.2.1.map idOf) ∧ ∀ q ∈ f.2.2.2.1, Fil Φ γ q) ∧ (L.prog.disk s).1.flatMap (·.2.2.2.1.map idOf) = s.2.ef := by
      simp only [Link.prog, State.disk, Host.ef]; cases o : s.2.s.core; exact ⟨(k.cold o).2.2, rfl⟩
      exact ⟨fun f m => by cases mem_singleton.1 m; exact ⟨k.iv.1, fun q m => (fil_at (g := s.1) Φ).1 (k.iv.2 q m)⟩, append_nil _⟩
    have z := boot_hi (g := g) (v := v) (r := r) (u := 1000 * u) B d.1; exact ⟨x, b, γ, z.1, (z.2.2.trans d.2).symm ▸ still e x p z.2.1 w⟩
  | @step s a u co x _ t b _ y hA ht e z i =>
    subst y; obtain ⟨p, bn, γ, k, w⟩ := i; cases ht.resolve_right id; refine ⟨z, bn, ?_⟩
    obtain G | F := step_two B Z (co := L.dn co) (h := { s.2 with out := [] }) ⟨k.1, k.2, k.3⟩ hA
    · have w' := still e z p G.1 w
      have n0 : ∀ q ∈ (L.prog.step s u co x).1.2.ef, q ∉ s.2.ef → ¬Φ.rigid q.2.2 → ∀ i, (i, tx (L := L) q) ∉ a.1 := fun q m c nr => let ⟨j, o, f, _⟩ := (G.2.2.1 q m).resolve_left c; M.nw p z q m nr j o f
      have g0 (q : Id E) (m c nr) : γ (E.txid q.2.2) = [] := Classical.byContradiction fun d => let ⟨i, d⟩ := w.2.1.1 _ d; n0 q m c nr i d
      refine ⟨γ, G.2.2.2 fun q m c => Classical.or_iff_not_imp_left.2 (g0 q m c), fun q m => Classical.byCases (w'.1 q) fun c => ?_, w'.2⟩
      obtain ⟨j, o, -, og⟩ := (G.2.2.1 q m).resolve_left c; have kq := M.kno z q m; refine ⟨kq.1, fun nr => ⟨[], _, ?_, g0 q m c nr ▸ .nil, (M.view p j o).1 ▸ og⟩⟩
      rw [(em_new e (M.uq z z q m nr) G.1).2 (n0 q m c nr) kq.1, tips, filter_eq_nil_iff.2 fun y t d => let ⟨i, t⟩ := w.2.1.2 y t; n0 q m c nr i ((beq_iff_eq.1 d : y.1 = tx (L := L) q) ▸ t)]
      have := congrArg (fun v => L.up ((v.1.1.map (·.tip)).getD E.gen)) (G.2.1 j o).1; simp only [State.vs, Option.map_map, show s.2.s.core = _ from o] at this; exact congrArg (· :: []) this
    · obtain ⟨pk, f1, f2, f3, f4⟩ := F ((L.prog.step s u co x).1.2.s.vs.1.getD ⟨E.gen, #[], #[], [], [], [], [], #[]⟩) fun _ t _ => by erw [t]; rfl
      refine ⟨_, f3, And.imp_left (fun y q m => y q (f2 m)) (em_fall Z e p (M.uq p z) f1 f4 (fun c => ?_) w)⟩
      cases pk; exact absurd rfl c
      have d := f4.1.2.1; obtain ⟨i, _, t⟩ := exists_cons_of_ne_nil (M.kno p _ f4.1.1).2; simp only [View.due, View.has, Bool.and_eq_true] at d; erw [t] at d; have d := (Bool.and_eq_true_iff.1 d.1).1
      simp only [State.vs] at d ⊢; have vw := M.view z; revert d vw; simp only [Link.prog]; cases Host.s _ |>.core; nofun
      exact fun d vw => bn ▸ (vw _ rfl).2 fun t => by obtain ⟨_, m, -⟩ := any_eq_true.1 d; exact not_mem_nil (t ▸ m :)
omit M
/-- The shape clause of QUIET, wherever LW holds (play_lw), the show alarm is not raised and the invariants Pm hold -/
theorem shapes {w : HushGames.World L.prog} (t : HushGames.LW w) (d : .show ∉ w.alarm) (M : Pm Φ τ (HushGames.Snap w) (w.acts[·]? = some ·) fun i x => (true, i, x) ∈ w.rk) : HushGames.Shape w := fun a m b m' z e => by
  have one {a} (m : a ∈ w.forms) {k} (o : a.1 = some k) : ∃ n p y ln lg i wi vs ts t fee an z, a.2 = L.form wi ∧ k = ((ts ++ [t]).map (true, ·), HushGames.nums y ln lg (L.form wi)) ∧ TVs τ n ts vs ∧ Pv (L := L) p fee an wi ∧
      rep Φ p vs = some (fee, an, z) ∧ ¬Φ.rigid p ∧ Bt L i y ln lg (τ t).1.size p := by
    obtain ⟨n, s, x, u, l, c, c1, c2, i, y, ln, lg, v, k1, k2, k3, k4⟩ := t.fm a m k o
    obtain ⟨-, -, _, -, -, -, q⟩ := line B Z M (l.mono (fun _ _ => id) (fun _ _ => id) d); obtain ⟨p, wi, fee, an, q1, q4, ⟨s, kn, q7, q8⟩, q⟩ := q c c1
    rw [q1] at k2 k3 k4; rw [Z.form q4] at k2; obtain ⟨r, ai⟩ := M.solo q7 p q8 k2 k1 q4 k3; obtain ⟨vs, ts, t, z, q2, q3, q5, q6⟩ := q r; obtain ⟨j, _, _, _, _, o1, o2, o3⟩ := q6.resolve_left r
    cases M.act k1 o1 (ai.symm.trans o2); exact ⟨n, _, y, ln, lg, j, wi, vs, ts, t, fee, an, z, c2.symm.trans q1, q2 ▸ k4, q3, q4, q5, r, o3⟩
  obtain ⟨k, o⟩ := Option.ne_none_iff_exists'.1 z
  obtain ⟨_, p, _, _, _, _, _, vs, ts, t, _, _, _, a1, a2, a3, a4, a5, a6, a7⟩ := one m o; obtain ⟨_, q, _, _, _, _, _, us, _, _, _, _, _, b1, b2, b3, b4, b5, b6, b7⟩ := one m' (e ▸ o)
  obtain ⟨x, y⟩ := Prod.mk.inj (a2.symm.trans b2); obtain ⟨rfl, x'⟩ := append_inj' ((map_inj_right fun _ _ h => (Prod.mk.inj h).2).1 x) rfl; cases x'
  obtain ⟨c, f⟩ := Z.cls a7 b7 a6 b6 a4 b4 y; have r : ∀ l, rep Φ p l = rep Φ q l := fun l => by induction l with | nil => rfl | cons _ _ i => rw [rep, rep, i, c]
  have := a5.symm.trans ((rep_same a3 b3).1.trans ((r us).trans b5)); simp only [Option.some.injEq, Prod.mk.injEq] at this; rw [a1, b1]; exact f this.1 this.2.1
omit Z
theorem twins {G} {w : HushGames.World L.prog} (p : HushGames.TW G w) (c : ∀ o, One (HushGames.Clean w o)) : HushGames.Twins w := (servers B p c).1
end LedgerRules.ConsentProgram
#print axioms LedgerRules.ConsentProgram.shapes
