import Join.SheafBounds
import Join.SealTop
/-! The bound on sheaves, and stage 1: no node type, one stub a sheaf. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys TapeTheorems.CompiledLine.Main TapeTheorems.Space
namespace Flat
variable {S : Sys} {B : Bind S} {M : Main S} {U : Flat B M} (ok : S.OK)
theorem Dev.mono {H tp tp'} (p : ∀ s, tp s <+: tp' s) : U.Dev H tp → U.Dev H tp' := by
  rintro ⟨s, π, V, a, b, c⟩
  obtain ⟨x, e⟩ := p s
  exact ⟨s, π, V, a, e ▸ filt_fail_append _ _ _ _ _ _ _ b, c⟩
include ok
/-- The bound on sheaves with the product lemma. -/
theorem bound {Q T : ℕ} {Wd Ws m : ℝ} (h : U.Hyp Q T Wd Ws) (m0 : 0 ≤ m)
    (hm : ∀ id, U.ty id → ∀ i ≤ S.last id, (1 / 2) ^ S.b id i * charge T Wd Ws id i ≤ m) :
    M.law.P U.Win ≤ M.law.P U.Short + M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) +
      (1.5 * Q * T / Fintype.card S.Link + T / Wd + 2 * (T / Ws)) + m * M.law.E fun H => M.t.nq H := by
  have cd := fun n => mean_along (U := U) n fun s => (costs ok n s).1
  have cx := fun n => mean_along (U := U) n fun s => (costs ok n s).2
  have w1 := (sp M).of_work (f := fun H tp => ind (U.Dev H tp)) (g := fun H tp => 1 + along H tp U.dv) (fun _ _ => ind_nonneg _)
    (fun _ _ => add_nonneg zero_le_one (along_ge U.ge0.1).1) (fun H tp tp' p => ind_mono (Dev.mono p))
    (div_nonneg T.cast_nonneg h.Wd0.le) h.dev (cd · 1)
  have w2 := (sp M).of_work (f := fun H tp => ind (U.Solved H tp)) (g := fun H tp => 2 + along H tp U.ex) (fun _ _ => ind_nonneg _) (fun _ _ => add_nonneg zero_le_two (along_ge U.ge0.2).1)
    (fun H tp tp' p => ind_mono (Solved.mono ok p)) (div_nonneg T.cast_nonneg h.Ws0.le) h.wide (cx · 2)
  have bu : ∑ s, M.reach s * _ ≤ m * M.law.E _ := M.t.budget' S.oracle m (U.wt (charge T Wd Ws)) fun s => by
    by_cases e : ∃ H π, U.At s H π
    · obtain ⟨H, π, e⟩ := e
      have := hm _ (U.out_ok _ _ e.2.1).2.1 _ e.2.2.1
      rw [e.wt, e.2.2.2]; revert this; cases M.rnd s <;> exact id
    · rw [Flat.wt, pick, dif_neg fun ⟨_, _, _, x, _⟩ => e ⟨_, _, x⟩]; exact (mul_zero _).trans_le m0
  have b : ∀ n, (sp M).Mean n (fun H tp => ind (∃ e ∈ M.t.log H, U.BadAt tp e.1 e.2)) ≤ ∑ s, M.reach s * U.wt eps s := fun n =>
    (Law.E_comm _ _ _).trans_le (Law.E_le _ fun v => (M.t.union S.oracle (U.BadAt (un v))).trans (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (bad_small ok s) (Tree.reach_nonneg _ _ s)))
  rw [show ∑ s, M.reach s * U.wt (charge T Wd Ws) s = ∑ s, M.reach s * U.wt eps s + T / Wd * ∑ s, M.reach s * U.wt (fun _ _ => 1) s +
      T / Ws * ∑ s, M.reach s * U.wt (fun id i => ind (i = 0) * (S.ℓ id + 1)) s by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold wt charge; cases pick _ <;> simp only [Option.elim] <;> ring] at bu
  generalize ∑ s, M.reach s * U.wt eps s = N0, ∑ s, M.reach s * U.wt (fun _ _ => 1) s = N1,
    ∑ s, M.reach s * U.wt (fun id i => ind (i = 0) * (S.ℓ id + 1)) s = N2 at *
  have cl := M.clash_prob Q T h.hQ h.hT h.QT
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((0 + N1 + (0 + N2)) / δ)
  have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have k := (sp M).Mean_mono (n + 1) fun H tp len => point (U := U) (H := H) ok n0 len
  rw [Mean_add, Mean_add, Mean_add, Mean_add, Mean_add, Mean_add, Mean_div, Mean_add, Mean_run, Mean_run, Mean_run, Mean_run] at k
  have := k.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl cl) (b _)) (w1 _)) (w2 _))
    ((div_le_div_of_nonneg_right (add_le_add (cd _ 0) (cx _ 0)) n0.le).trans ((div_le_iff₀' n0).mpr
    ((div_le_iff₀ δ0).mp (hn.le.trans (Nat.cast_le.mpr n.le_succ))))))
  refine le_trans this ?_
  change M.law.P U.Short + M.law.P _ + _ + _ + _ + _ + _ ≤ _
  linarith
end Flat
open WitnessLedger WitnessLedger.Par Prog
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash}
/-- The groups that a header names. -/
noncomputable def Reads.gs (Z : Reads (F.heads is) P) (id : S.Ty) (hd : S.Hd) : Finset S.Sl :=
  {c ∈ S.slots id | Z.no hd (some c) < groups (Z.stm hd).f.sd.n}
/-- One stub a sheaf: with a full item the block holds all groups of its header, on the same stub. -/
def Reads.Whole (Z : Reads (F.heads is) P) (l : List (Shown S)) : Prop := ∀ z a, .inl (z, a) ∈ l → ∀ c ∈ Z.gs z.rc.id z.rc.hd,
  ∃ z' a' nv, .inl (z', a') ∈ l ∧ z'.rc = {z.rc with nv := nv} ∧ S.pick z.rc.id nv = c
noncomputable def Reads.whole (Z : Reads (F.heads is) P) (o : Out F P) : Out F P :=
  {o with moves := o.moves.map (Option.map fun b => {b with more := b.more && decide (Z.Whole (b.ents.map Ent.bare))})}
def Reads.Wholes (Z : Reads (F.heads is) P) (o : Out F P) : Prop := ∀ b ∈ o.sealed, Z.Whole (b.ents.map Ent.bare)
theorem sealed_map {o o' : Out F P} {f : Blk F P → Blk F P} (e : o'.moves = o.moves.map (Option.map f)) {b} (h : b ∈ o'.sealed) :
    ∃ b' ∈ o.moves.reduceOption, b = f b' ∧ b.more := by
  obtain ⟨m, t⟩ := List.mem_filter.mp h
  rw [e, List.reduceOption_map] at m
  obtain ⟨b', m', rfl⟩ := List.mem_map.mp m
  exact ⟨b', m', rfl, t⟩
namespace Game
variable (Γ : Game is P) (H : Γ.M.Run)
def Ok (π : Shf S) : Prop := (∃ b l, Γ.typed π.rc.id b l) ∧ S.Chain (Γ.M.L H) π.rc ∧ S.Fresh (Γ.M.L H) π.rc ∧ ∀ c ∈ Γ.gs π.rc.id π.rc.hd,
  S.pick π.rc.id (π.nv c) = c ∧ ∃ b ∈ (Γ.out H).sealed, ∃ o a, .full (o, π.bd c) a ∈ b.ents ∧ o.rc = π.r c
def Sel (π : Shf S) : Prop := Γ.M.Open H ∧ π ∈ LoggedLedger.pick fun π' => Γ.Ok H π' ∧ π'.rc.q 0 = π.rc.q 0
def Has (x : P.Mined) (g : ℕ) (u : Shf S × S.Sl) : Prop := Γ.Sel H u.1 ∧ u.2 ∈ Γ.gs u.1.rc.id u.1.rc.hd ∧
  (x, Γ.stm u.1.rc.hd) ∈ (Γ.chain H).2.1 ∧ Γ.typed u.1.rc.id x.f.sd.br x.f.l ∧ Γ.no u.1.rc.hd (some u.2) = g
noncomputable def port1 (x : P.Mined) (g : ℕ) : S.Port := (LoggedLedger.pick (Γ.Has H x g)).elim default fun u => (u.1.bd u.2).y
/-- The view with the ports of the chosen sheaves. -/
noncomputable def view1 : View P := {Γ.view H with items := (Γ.chain H).2.1.map fun z => (z.1, fun g => Γ.port (F.pt (Γ.port1 H z.1 g)).1)}
noncomputable def rings1 (w : Shf S → S.Sl → S.Wit) : List (View.Ring P) := (Γ.view1 H).items.map fun x g =>
  (Γ.pc (Γ.port1 H x.1 g), Γ.wit ((LoggedLedger.pick (Γ.Has H x.1 g)).elim Γ.w0 fun u => w u.1 u.2))
/-- The one-run finder for names and ids. -/
def ShortCol : Prop := Found (fun a => P.bits (S.h a)) ((Γ.G.only (Γ.view1 H).short).map Γ.enc)
/-- Stage 1: no node type; groups in one width class; sealed blocks have one stub a sheaf. -/
structure Stage1 (k : F.Kd) : Prop where
  leaf : ∀ id, S.leaf id
  cls : ∀ id b l, Γ.typed id b l → F.cls id = k
  whole : ∀ H, Γ.Wholes (Γ.out H)
variable {Γ H} {k} (s : Γ.Stage1 k)
include s
theorem Sel.pass {π c} (h : Γ.Sel H π) (g : c ∈ Γ.gs π.rc.id π.rc.hd) : S.pick π.rc.id (π.nv c) = c ∧ grp (π.r c) = some c ∧
    S.Check (π.r c) (π.bd c) ∧ Tie (Γ.stm π.rc.hd).f (Γ.no π.rc.hd (some c)) (Γ.port (F.pt (π.bd c).y).1) := by
  obtain ⟨p, b, m, o, a, e, r⟩ := (pick_mem h.2).1.2.2.2 c g
  have x : grp (π.r c) = some c := (if_pos (s.leaf _)).trans (congrArg _ p)
  obtain ⟨c1, c2, -⟩ := h.1.2.2 b m _ e
  rw [Reads.Ties, r, x] at c2
  exact ⟨p, x, r ▸ c1, c2⟩
theorem found1 (op : Γ.M.Open H) {z} (hz : z ∈ (Γ.chain H).2.1) {g} (hg : g < groups z.1.f.sd.n) : ∃ u, Γ.Has H z.1 g u := by
  obtain ⟨_, _, _, xs, m, ev, hx⟩ := trail_ev _ _ z hz
  obtain ⟨_ | b, hb, e⟩ := List.mem_map.mp m <;> cases e
  obtain ⟨mo, ac, cv⟩ := of_decide_eq_true ev
  have sb : b ∈ (Γ.out H).sealed := List.mem_filter.mpr ⟨List.reduceOption_mem_iff.mpr hb, mo⟩
  have ef : z.2.f = {z.1.f with parts := []} := congrArg (·.f) ((trail_ok _ _).2 z hz)
  obtain ⟨y, a, me, d1, d2, -, d4, -⟩ := (cv _ hx g (ef ▸ hg)).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, n, _⟩ => n (s.leaf _)
  have sh : y ∈ b.shown := List.mem_flatMap.mpr ⟨_, me, .head _⟩
  have pl : Placed (Γ.M.tops H) y.1 (.inl y.2) :=
    .top (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨b, sb, sh⟩, decide_eq_true (ac y sh)⟩)
  have w : ∀ c, ∃ (nv : _) (β : S.Body), c ∈ Γ.gs y.1.rc.id y.1.rc.hd → S.pick y.1.rc.id nv = c ∧ ∃ b ∈ (Γ.out H).sealed, ∃ o a,
      .full (o, β) a ∈ b.ents ∧ o.rc = {y.1.rc with nv := nv} := fun c => by
    by_cases x : c ∈ Γ.gs y.1.rc.id y.1.rc.hd
    · obtain ⟨o, _, nv, m, r, p⟩ := s.whole H b sb _ _ (List.mem_map_of_mem me) c x
      obtain ⟨⟨⟨_, β⟩, a'⟩ | _ | _, m', e⟩ := List.mem_map.mp m <;> cases e
      exact ⟨nv, β, fun _ => ⟨p, b, sb, _, _, m', r⟩⟩
    · exact ⟨y.1.rc.nv, y.2, (absurd · x)⟩
  choose nv β w using w
  have o : ∃ π, Γ.Ok H π ∧ π.rc.q 0 = y.1.rc.q 0 := ⟨⟨_, nv, β⟩, ⟨⟨_, _, d2⟩, (Γ.M.accepted H _ _ pl).1, Γ.run.fresh pl
    (Γ.asks.mono fun q h i x d cl e => h _ i x d cl e (Γ.apart _ _ _ d2)), w⟩, rfl⟩
  have q := o.choose_spec.2
  have e1 := (Rec.of_q q).1
  have e2 : o.choose.rc.hd = y.1.rc.hd := Sum.inl.inj (Qry.step.inj q).2.2.1
  rw [show grp y.1.rc = some (S.pick y.1.rc.id y.1.rc.nv) from if_pos (s.leaf _)] at d4
  refine ⟨(o.choose, S.pick y.1.rc.id y.1.rc.nv), ⟨op, by rw [q]; exact dif_pos o⟩, ?_⟩
  rw [e1, e2, d1]
  exact ⟨mem_filter.mpr ⟨((Γ.M.accepted H _ _ pl).2.2.2 _ _ ((Γ.M.accepted H _ _ pl).2.2.1 (s.leaf _)).1).1, by rw [d4, d1, ef]; exact hg⟩, hz, by rw [ef] at d2; exact d2, d4⟩
noncomputable def Stage1.flat : Flat (F.heads is).toBind Γ.M where
  gs := Γ.gs
  gs_sub _ _ := filter_subset _ _
  ty id := ∃ b l, Γ.typed id b l
  k := k
  ty_ok id := fun ⟨_, _, x⟩ => ⟨s.leaf id, s.cls _ _ _ x⟩
  Out := Γ.Sel
  out_ok H π h := let o := (pick_mem h.2).1; ⟨h.1.1, o.1, o.2.1, o.2.2.1, fun _ g => ⟨(h.pass s g).1, (h.pass s g).2.2.1⟩⟩
  one H π π' h h' e := Option.some.inj (h.2.symm.trans (e ▸ h'.2))
  Cut := P.Cm
  cut := P.cut
  Win H := Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H
  Short := Γ.ShortCol
  brk H w := (Γ.G.only ((Γ.view1 H).all (Γ.rings1 H w))).map Γ.enc
  witnessed H op := fun ⟨⟨tr, rg⟩, th⟩ s1 w hw nc => by
    have ch : (Γ.view1 H).ch = (Γ.chain H).2.1.map (·.1) := List.map_map
    have c0 : (Γ.view H).ch = (Γ.view1 H).ch := List.map_map.trans ch.symm
    have va : Valid (Γ.view1 H).len (Γ.view1 H).ch (Γ.view1 H).ms := ch ▸ (trail_ok _ _).1
    have k : ∀ z ∈ (Γ.chain H).2.1, ∀ g < groups z.1.f.sd.n, ∃ u, LoggedLedger.pick (Γ.Has H z.1 g) = some u ∧ Γ.Has H z.1 g u ∧
        Γ.stm u.1.rc.hd = stmt (Γ.view1 H).ch (Γ.view1 H).ms z.1.f := fun z m g l =>
      have f := found1 s op m l
      ⟨_, dif_pos f, f.choose_spec, ch ▸ (trail_ok _ _).2 _ f.choose_spec.2.2.1⟩
    obtain ⟨x1, x2, x3, -⟩ := Fm.four (V := Γ.view1 H) (ws := Γ.rings1 H w) ⟨va, c0 ▸ tr, List.forall_mem_map.mpr fun z m g l => by
        obtain ⟨u, e, h, y⟩ := k z m g l
        have := (h.1.pass s h.2.1).2.2.2
        rw [y, h.2.2.2.2] at this
        simp only [port1, e]
        exact ⟨this.n0, this.n1, this.a, this.a', this.z1⟩, (Γ.sim H).2.1⟩ ⟨c0 ▸ rg.forms, rg.log, rg.named, rg.files⟩
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr (List.forall_mem_map.mpr fun z m g l => by
        obtain ⟨u, e, h, y⟩ := k z m g l
        obtain ⟨-, a, b, -⟩ := h.1.pass s h.2.1
        have := Γ.rows _ _ _ _ _ _ _ _ z.1 (va.each _ (ch ▸ List.mem_map_of_mem m)) h.2.2.2.1 y (a ▸ is _ _ b 0 (Nat.zero_le _)) (hw _ h.1 _ h.2.1)
        rw [y, h.2.2.2.2] at this
        simp only [port1, e]
        exact this))) (Γ.back P.cut nc) (Γ.back P.bits (not_not.mp fun n => s1 (found_iff.mpr n))) (List.Subset.refl _) (List.Subset.refl _)
    have x1 := x1 _ (List.subset_append_left _ _)
    simp only [LedgerGame.Three, Game.ledgerGame, View.Sup, View.Dbl, View.Dev, c0] at th x1 x2 x3
    exact th.elim x1 fun t => t.elim x2 x3
end Game
noncomputable def Bare.whole (X : Bare is P) : Bare is P :=
  {X with p := X.p.track (fun _ => X.toReads.whole) fun _ => none, costs := Wp.costs_track _ _ _ _ _ X.costs}
theorem Calls.out2 {X : Calls S} {O O1 O2 O3 : Type} (fin : X.Tab → O2 → O3) (g : X.Tab → O1 → O2) (f : X.Tab → O → O1) (p : Wp X.W X.A O) :
    ∀ t1 t2 tr tm tb L o', (X.lift fin ((p.track f t1).track g t2) tr tm).Runs tb L o' → ∃ a b c o, o' = fin a (g b (f c o)) := by
  induction p with
  | done o => exact fun _ _ _ _ _ _ _ h => ⟨_, _, _, _, h.2⟩
  | coin n μ nx ih => exact fun _ _ _ _ _ _ _ ⟨i, hh⟩ => ih i _ _ _ _ _ _ _ hh
  | ask w nx ih =>
    intro t1 t2 tr tm tb L o'
    rw [Wp.track, Wp.track, Calls.lift]
    cases tr w with
    | some a => exact ih _ _ _ _ _ _ _ _
    | none =>
      simp only [Option.elim_none]
      split_ifs
      exacts [fun ⟨_, _, _, ⟨_, hh⟩, _⟩ => ih _ _ _ _ _ _ _ _ hh, fun ⟨_, hh⟩ => ih _ _ _ _ _ _ _ _ hh]
theorem Bare.stage1 (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε) (em) {k} (leaf : ∀ id, S.leaf id)
    (cls : ∀ id b l, X.typed id b l → F.cls id = k) : (X.whole.reading Λ em).game.Stage1 k := ⟨leaf, cls, fun H b m => by
  obtain ⟨_, _, _, o, e⟩ := Calls.out2 _ _ _ X.p _ _ _ _ _ _ _ (runs (X.whole.reading Λ em).game.fl (X.whole.reading Λ em).game.p _ H)
  obtain ⟨b1, m1, rfl, t1⟩ := sealed_map (congrArg Out.moves e) m
  obtain ⟨b2, m2, rfl, t2⟩ := sealed_map rfl (List.mem_filter.mpr ⟨m1, (Bool.and_eq_true_iff.mp t1).1⟩)
  obtain ⟨b3, -, rfl, t3⟩ := sealed_map rfl (List.mem_filter.mpr ⟨m2, (Bool.and_eq_true_iff.mp t2).1⟩)
  have := of_decide_eq_true (Bool.and_eq_true_iff.mp t3).2
  exact (congrArg X.toReads.Whole (List.map_map.trans (List.map_congr_left (f := Ent.bare ∘ Λ.read _) fun e _ => Λ.read_bare _ e))).mpr this⟩
end
/-- Work factors capped at that of cap bytes, divided by ch; room for c (T + 1)^2 2^-256. -/
structure CRow where
  (ch cap bits : ℕ)
  (T1 m c level : ℝ)
namespace CRow
variable (r : CRow)
noncomputable def W (n : ℕ) : ℝ := wf (min n r.cap) / r.ch
def Holds : Prop := 0 < r.ch ∧ 0 ≤ r.T1 ∧ 2 ^ r.bits ≤ r.T1 ^ 10 ∧ 1 / 2 ^ 133 ≤ r.m ∧ 0 ≤ r.c ∧ (∀ i ≤ 6, (1 / 2) ^ bL i *
  ((if i < 6 then 8 else 1) * εL i + r.T1 / r.W 60 + r.T1 / r.W 62 * if i = 0 then 65537 else 0) ≤ r.m) ∧
  r.ch * r.T1 / 2 ^ 127 + r.T1 * r.m + r.T1 / r.W 60 + 2 * (r.T1 / r.W 62) + (3.5 + r.c) * (r.T1 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ r.level
end CRow
noncomputable def crows : List CRow := [⟨1, 60, 1202, 1.1487 * 2 ^ 120, 0.41 / 2 ^ 120, 9, 1 / 2⟩, ⟨1, 60, 1068, 1.7412 * 2 ^ 106, 0.66 / 2 ^ 130, 9, 1 / 2 ^ 20⟩,
  ⟨1, 64, 1239, 1.8661 * 2 ^ 123, 0.34 / 2 ^ 124, 9, 1 / 2⟩, ⟨1, 64, 1068, 1.7412 * 2 ^ 106, 0.66 / 2 ^ 130, 9, 1 / 2 ^ 20⟩,
  ⟨4, 60, 1192, 1.1487 * 2 ^ 119, 0.41 / 2 ^ 119, 9, 1 / 2⟩, ⟨4, 60, 1049, 1.8661 * 2 ^ 104, 0.66 / 2 ^ 130, 9, 1 / 2 ^ 20⟩,
  ⟨4, 64, 1228, 1.7412 * 2 ^ 122, 0.31 / 2 ^ 123, 9, 1 / 2⟩, ⟨4, 64, 1049, 1.8661 * 2 ^ 104, 0.66 / 2 ^ 130, 9, 1 / 2 ^ 20⟩]
noncomputable def c124 : CRow := ⟨1, 64, 1240, 2 ^ 124, 0.356 / 2 ^ 124, 0, 1 / 2⟩
set_option exponentiation.threshold 2000 in
theorem crows_hold : c124.Holds ∧ ∀ r ∈ crows, r.Holds ∧ r.c = 9 := by
  simp only [crows, c124, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, CRow.Holds, CRow.W, wf,
    Nat.forall_lt_succ_right, ← Nat.lt_succ_iff, Nat.not_lt_zero, bL, εL]
  norm_num
variable {C : Car} {B K4 K1 Cp : Type} [Field B] [Algebra NodeRounds.F2 B] [Algebra NodeRounds.F2 C.K] [Algebra B C.K] [IsScalarTower NodeRounds.F2 B C.K]
  [Fintype B] [Field K4] [Algebra B K4] [Algebra K4 C.K] [IsScalarTower B K4 C.K] [Fintype K4] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] [Fintype Cp] {Z : Sponge B C.K Cp}
  {R R0 : Kit C} {F : Fmt R.sys} {is : F.Is} {P : Par R.sys.Hash} {Y : Bytes R0.sys Z}
/-- Stage 1's supply by the sheaf proof, the seal inside; r only names the kit's sizes. -/
theorem stage1_block (Γ : Game is P) {k} (s : Γ.Stage1 k) {A : Type} [Fintype A] (Λ : Seals Γ.toReads A (1 / 2 ^ 133))
    (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} (kit : r.Holds) {π ap} (built : R.Built K4 K1 Y r π ap)
    (pay : ∀ id b l, Γ.typed id b l → ¬ ap id) {c : CRow} (row : c.Holds) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits)
    (lazy : Λ.V.Lazy Λ.Done Γ.p (fun _ => none) T) (work : s.flat.Hyp Γ.Q T (c.W 60) (c.W 62))
    (names : Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127) :
    Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) + c.c * (T + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ c.level := by
  obtain ⟨-, t0, t1, m1, c0, mx, tot⟩ := row
  have ok := (built.ok kit).sys
  have le : (T : ℝ) ≤ c.T1 := le_of_pow_le_pow_left₀ (by norm_num) t0 (hT.trans t1)
  have m0 : 0 ≤ c.m := le_trans (by positivity) m1
  have w1 := work.Wd0
  have w2 := work.Ws0
  have a : Γ.M.law.P (fun H => Γ.ledgerGame.Acc H ∧ Γ.ledgerGame.Three H) ≤ Γ.M.law.P Γ.ShortCol + _ + _ + _ := Flat.bound ok work m0 fun id ⟨_, _, ty⟩ i l => by
    obtain ⟨-, -, z⟩ := (built.sized kit).leaves id (s.leaf id)
    rw [if_neg (pay _ _ _ ty)] at z
    obtain ⟨-, z1 : _ = 6, z2 : _ ≤ 8, z3 : _ ≤ 65536, z⟩ := z
    obtain ⟨z4 : _ ≤ εL i, z5 : bL i ≤ _⟩ := z i (l.trans z1.le)
    have e0 := ok.ε0 id i
    have := ind_nonneg (i = 0)
    refine le_trans (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) z5) (add_le_add (add_le_add ?_ ?_) ?_)
      (by unfold Flat.charge Flat.eps; positivity) (by positivity)) (mx i (l.trans z1.le))
    · rw [Flat.eps, z1]
      refine mul_le_mul ?_ z4 e0 (by positivity)
      split_ifs; exacts [by exact_mod_cast z2, Nat.cast_one.le]
    · rw [mul_one]; gcongr
    · refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
      unfold ind; split_ifs; exacts [by rw [one_mul]; exact_mod_cast Nat.succ_le_succ z3, (zero_mul _).le]
  have a2 := Law.P_mono Γ.M.law (A := fun H => ¬ Γ.M.Clash H ∧ ¬ Γ.M.Read H) fun _ h => Γ.misread h.2
  have a3 := Γ.kappa Λ (by positivity) m0 lazy
  have l1 : (2 : ℝ) ^ 256 ≤ Fintype.card Λ.V.Lab := by exact_mod_cast lab
  have l2 : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have q : (Γ.Q : ℝ) ≤ c.T1 + 1 := (Nat.cast_le.mpr work.QT).trans (by linarith)
  have b1 : 2 * (T + 1 : ℝ) ^ 2 / Fintype.card Λ.V.Lab ≤ 2 * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  have b2 : 1.5 * (Γ.Q : ℝ) * T / Fintype.card C.Link ≤ 1.5 * (c.T1 + 1) * (c.T1 + 1) / 2 ^ 256 := by gcongr; linarith
  have b3 : c.ch * (T : ℝ) / 2 ^ 127 + T * c.m + T / c.W 60 + 2 * (T / c.W 62) + c.c * (T + 1) ^ 2 / 2 ^ 256 ≤
    c.ch * c.T1 / 2 ^ 127 + c.T1 * c.m + c.T1 / c.W 60 + 2 * (c.T1 / c.W 62) + c.c * (c.T1 + 1) ^ 2 / 2 ^ 256 := by gcongr
  rw [max_eq_left m1] at a3
  linarith
/-- The same on calls; the test 'whole' is part of V. -/
theorem stage1_calls (X : Bare is P) (Λ : Seals X.toReads X.X.A (1 / 2 ^ 133)) {em} (beside : X.X.Beside Λ.V em)
    (lab : 2 ^ 256 ≤ Fintype.card Λ.V.Lab) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap} (built : R.Built K4 K1 Y r π ap)
    (pay : ∀ id b l, X.typed id b l → ¬ ap id) {k} (cls : ∀ id b l, X.typed id b l → F.cls id = k) {c : CRow} (row : c ∈ crows) {T : ℕ}
    (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits) (fields : X.Fd ≤ 8 * T) : let Γ := (X.whole.reading Λ em).game
    (X.stage1 Λ em (no_node (built.sized kit) K0) cls).flat.Hyp X.Q T (c.W 60) (c.W 62) → Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 →
    X.p.val X.X.μ (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) id (X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤ c.level := by
  intro Γ work names
  have a := stage1_block Γ _ Λ lab kit built pay (crows_hold.2 c row).1 hT ((X.whole.lazy Λ em beside).mono work.QT) work names
  have b : X.p.val _ (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em)) (X.toReads.whole o)))) _ ≤ _ +
      (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) := (Wp.val_track X.X.μ (fun _ => X.toReads.whole)
      (fun tr o => ind (X.Broken tr (Λ.v9 (tr ∘ em) (Λ.read (tr ∘ em)) o))) X.p _).ge.trans
    ((Wp.val_track X.X.μ _ (fun tr o => ind (X.Broken tr o)) X.whole.p _).ge.trans (X.whole.reading Λ em).real)
  simp only [X.broken_read] at b
  have := work.QT
  have q : (X.Q : ℝ) ≤ T + 1 := by exact_mod_cast (by omega : X.Q ≤ T + 1)
  have f : ((X.Fd + X.Q : ℕ) : ℝ) ≤ 9 * (T + 1) := by exact_mod_cast (by omega : X.Fd + X.Q ≤ 9 * (T + 1))
  have lk : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast built.lk
  have c : (X.Q : ℝ) * ((X.Fd + X.Q : ℕ) / Fintype.card C.Link) ≤ (T + 1) * (9 * (T + 1) / 2 ^ 256) := by gcongr
  rw [(crows_hold.2 _ row).2] at a
  linarith [show (T + 1 : ℝ) * (9 * (T + 1) / 2 ^ 256) = 9 * (T + 1) ^ 2 / 2 ^ 256 by ring]
open WitnessLedger.Real LoggedLedger.Frame in
/-- On bytes and the specified calls, with the seal on those calls. -/
theorem stage1_spec {Bs Ks K' Yy J L : Type} [Field Ks] [Fintype Ks] [Algebra Seal.F2 Ks] [Field Bs] [Fintype Bs] [Algebra Bs Ks] [Field K']
    [Fintype K'] [Algebra Seal.F2 K'] [CharP K' 2] [Fintype Yy] [DecidableEq Yy] [Fintype J] [Field L] (R : Kit (bytes C)) (V : Side L)
    {R0 : Kit (bytes C)} {Y : Bytes R0.sys Z} {fill gap lM mid cgap lO lI lC lS dep plc nx g}
    {G} (X : Told (framed_is R (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g)) V.par G)
    {Bk} (Θ : Closer Bs Ks K' Yy J X.toReads G Bk) {r : NRow} (kit : r.Holds) (K0 : r.K = 0) {π ap}
    (built : (framed R (Wire.std C (fun _ => false) fill gap lM mid cgap lO lI lC lS dep plc nx g)).Built K4 K1 Y r π ap)
    (pay : ∀ id b l, X.typed id b l → ¬ ap id) {c : CRow} (row : c ∈ crows) {T : ℕ} (hT : (T : ℝ) ^ 10 ≤ 2 ^ c.bits)
    (fields : X.Fd ≤ 8 * T) : let Γ := (X.bare.whole.reading Θ.seals Θ.call).game
    (X.bare.stage1 Θ.seals Θ.call (k := false) (no_node (built.sized kit) K0) fun _ _ _ _ => rfl).flat.Hyp X.Q T (c.W 60) (c.W 62) →
    Γ.M.law.P Γ.ShortCol ≤ c.ch * T / 2 ^ 127 → X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr
      (Θ.seals.v9 (tr ∘ Θ.call) id (X.toReads.whole o)))) (fun _ => none) + 1 / 2 ^ 69 ≤ c.level :=
  stage1_calls X.bare Θ.seals Θ.beside built.lk kit K0 built pay (fun _ _ _ _ => rfl) row hT fields
theorem crows_values : crows.map (fun r => (r.ch, r.cap, r.bits)) = [(1, 60, 1202), (1, 60, 1068), (1, 64, 1239), (1, 64, 1068),
    (4, 60, 1192), (4, 60, 1049), (4, 64, 1228), (4, 64, 1049)] ∧
    crows.map (·.level) = [1 / 2, 1 / 2 ^ 20, 1 / 2, 1 / 2 ^ 20, 1 / 2, 1 / 2 ^ 20, 1 / 2, 1 / 2 ^ 20] := ⟨rfl, rfl⟩
end LoggedLedger
