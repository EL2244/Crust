import PaidCells.CellLeaves
import PaidCells.CloserTable
import MergedToy.MergedParties
/-! The finders never win when the program mines only what the reader of its own table returns; V accepts. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace PaidCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open MergedToy (Eqs pin Cg gap gap_zero unif_map acc_pin)
open GroupKit (zs zs_len rd_zero k0 w64 Dev)
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy (Led)
open GroupKit (mv mv_v9 mv_vet mv_sealed mv_ops one one' tie0 fwd brk_fwd Ends ends past_len)
open MergedToy (sent sent_past hsh_zero)
section
variable {S : CompiledLine.Sys} {Bd : Bind S} {M : Main S} (U : Flat Bd M) {b : S.Body}
  (h : ∀ H π, U.Out H π → ∀ c ∈ U.gs π.rc.id π.rc.hd, Agree (π.r c) (π.bd c) b)
include h
theorem no_dev (H tp) : ¬ U.Dev H tp := by
  rintro ⟨s, π, V, a, f, -⟩
  refine filt_one (fun H' v m => ?_) _ f
  obtain ⟨π', a', rfl⟩ := Flat.of_val m
  obtain ⟨x, y, -⟩ := a'.cand a
  exact (Flat.vl_eq x y).2 fun c g => ((h _ _ a'.2.1 c g).2.2.1 _ a'.2.2.1).trans ((h _ _ a.2.1 c (x ▸ y ▸ g)).2.2.1 _ a.2.2.1).symm
theorem no_col (H tp) : ¬ U.Col H tp := by
  rintro ⟨π, s, π', c, i, f, t, g, z⟩
  obtain ⟨_, a', -, m⟩ := Flat.table_src t
  obtain ⟨x, y, -⟩ := f.1.cand a'
  obtain ⟨u, v⟩ := (h _ _ a'.2.1 c (x ▸ y ▸ g.1)).2.2.2 i m
  obtain ⟨u', v'⟩ := (h _ _ f.1.2.1 c g.1).2.2.2 i g.2
  rw [u, v, u', v', clash_same] at z
  exact z.1 rfl
end
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (r : NRow) (D : Led V) {ek} (dv : Dev T V ek) (hH : ∀ s, V.H s = hB T.sy T.P.p (31, s))
  (hp : V.par.pb D.f.l = false)
variable (T) in
noncomputable def hd0 : Hd V := ⟨V.par.tid D.x.f.sd, D.x, 0, (MergedToy.hd0 T D).outer, (MergedToy.hd0 T D).rk⟩
include hp in
theorem pays : Pays T V D.w (hd0 T D) := MergedToy.pays D hp
variable (T) in
noncomputable abbrev S := sys T D.w r
variable (T) in
noncomputable abbrev F := fm (kit T V D.w r) (std T V).w
noncomputable abbrev Z := reads D.w r dv hH
variable (T) in
noncomputable abbrev bd := bg T D.w r (hd0 T D)
variable (T) in
noncomputable def spec : Spec (S T r D) := @Spec.std _ (inferInstanceAs (Fintype Mt)) (.plain _) Unit none
noncomputable irreducible_def ba := (plays_app T D.w r dv (hd0 T D) D.k D.z).choose
variable (T) in
noncomputable def lg : Lp (spec T r D) := ⟨.grp, hd0 T D, 0, fun l => (std T V).w.D (hB T.sy T.P.p) .grp ((bd T r D).τ l.length),
  fun l => good T l.length, rfl, ⟨(by decide : 6 ≤ 7), (by decide : 2 ≤ 8), fun i _ => (by unfold bL; split <;> decide : bL i ≤ 32)⟩,
  ⟨trivial, rfl, rfl⟩, fun l _ => good_half T _⟩
noncomputable def la : Lp (spec T r D) := ⟨.app, hd0 T D, 0, fun l => (std T V).w.D (hB T.sy T.P.p) .app (sent (C := bytes (car T V)) (ba r D dv) l), fun _ _ => ¬ False,
  rfl, ⟨(by decide : 2 ≤ 7), (by decide : 2 ≤ 8), fun _ _ => Nat.zero_le _⟩, ⟨trivial, rfl, rfl⟩, fun l _ => by rw [Law.P_not, Law.P_false]; norm_num⟩
include hp in
/-- The two provers' records have bodies in format that pass Check; the group's record also passes Tie, and both are on one inner port. -/
theorem fine {g a} (u : (lg T r D).Gives g) (v : (la r D dv).Gives a) : Fine (C := car T V) (lays T D.w r) g (bd T r D) ∧
    (Z r D dv hH).Ties g ((F T r D).hd g.id (bd T r D).y (bd T r D).rt) ∧ ∃ b, Fine (C := car T V) (lays T D.w r) a b ∧ (bd T r D).y.2.1 = b.y.2.1 := by
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, _⟩ := a
  obtain ⟨⟨rfl, rfl, rfl⟩, -, u⟩ := u
  obtain ⟨⟨rfl, rfl, rfl⟩, -, v⟩ := v
  obtain ⟨s1, -, s3, s4⟩ := (plays_app T D.w r dv (hd0 T D) D.k D.z).choose_spec
  rw [← ba_def r D dv] at s1 s3 s4
  exact ⟨fine_grp T D.w r (pays D hp) (fun i l => (u i l).1.trans (congrArg (fun n => (std T V).w.D _ Mt.grp ((bd T r D).τ n)) (past_len _ i)))
    (u 0 (Nat.zero_le _)).2, (MergedToy.same0 D hp).tie (tie0 D), _, s4 sa _ fun i l => (v i l).1.trans
      (congrArg ((std T V).w.D (hB T.sy T.P.p) .app) (sent_past (C := bytes (car T V)) s1 ⟨.app, hd0 T D, sa, 0⟩ i)), (s3 _).symm⟩
variable (T) in
noncomputable def ent (g a : (S T r D).Rec) : Ent (F T r D) := .full (leafOcc g, b0 T V) (some (leafOcc a, b0 T V))
variable (T) in
noncomputable def out (mo : Bool) (g a : (S T r D).Rec) : Out (F T r D) V.par :=
  ⟨mv 100 D.mint D.f (ent T r D g a) mo, D.lg, D.named, D.claims, [],
    ⟨(ok_exists V).choose, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩, fun _ => False, [], False⟩
variable (T) in
noncomputable def g0 : (S T r D).Rec := ⟨.grp, hd0 T D, fun _ => ⟨default, 0, default, default⟩, 0⟩
variable (T) in
/-- The first body agrees with the group's wherever Check reads. -/
def Gd (l : List (S T r D).Rec) (β : Data (F T r D)) : Prop := ∀ g ∈ l.head?, Agree g β.1 (bd T r D)
variable {G : Spec (S T r D)} (p : Wp G.W G.A (Out (F T r D) V.par)) {Q Fd : ℕ} (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
noncomputable def told : Told (framed_is (kit T V D.w r) (std T V).w) V.par G :=
  {toReads := Z r D dv hH, p := p, Q := Q, Fd := Fd, δ := D.δ, d0 := (g0 T r D, (blank _ _).2.2), apart := fun _ _ _ a b => (nomatch a.symm.trans b), costs := cs}
variable (Θ : Closer K' K K ι (Fin 128) (Z r D dv hH) G K)
  (sh : p.OutsT (fun tb o => ∃ mo g a, o = out T r D mo g a ∧ (mo = true → g.hd = hd0 T D ∧ ∀ e : Ent (F T r D), Θ.seals.V9 (tb ∘ Θ.call) e.bare →
    ∃ β, Gd T r D (recs e.bare) β ∧ Θ.seals.read (tb ∘ Θ.call) e = e.bare.fill β)) fun _ => none)
noncomputable abbrev gm := ((told r D dv hH p cs).bare.whole.reading Θ.seals Θ.call).game
section
include sh
theorem gm_out (H) : let o := (gm r D dv hH p cs Θ).out H; (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧
    ∃ e mo, o.moves = mv 100 D.mint D.f e mo ∧ (mo = true → ∃ z a, e = .full z a ∧ z.1.rc.hd = hd0 T D ∧ Agree z.1.rc z.2 (bd T r D)) := by
  obtain ⟨ta, tb, _, ⟨mo, g, a, rfl, k⟩, e⟩ := (told r D dv hH p cs).bare.outs' Θ.seals Θ.call sh H
  intro o
  rw [show o = _ from e]
  obtain ⟨t, x⟩ := mv_vet (told r D dv hH p cs).bare (mv_v9 (told r D dv hH p cs).bare Θ.seals (o := out T r D mo g a) rfl (tb ∘ Θ.call) (Θ.seals.read (tb ∘ Θ.call))) ta
  refine ⟨⟨List.filter_eq_self.2 fun y u => decide_eq_true (D.logok y u), rfl, rfl, rfl⟩, _, _, x, fun m => ?_⟩
  obtain ⟨m, v⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp m).1
  obtain ⟨g1, k⟩ := k (Bool.and_eq_true_iff.mp m).1
  obtain ⟨β, b, y⟩ := k _ (of_decide_eq_true v)
  exact ⟨(leafOcc g, β.1), _, y, g1, b g rfl⟩
theorem gm_sel {H π} (h : (gm r D dv hH p cs Θ).Sel H π) : π.rc.id = .grp ∧ ∀ c ∈ (Z r D dv hH).gs π.rc.id π.rc.hd,
    π.rc.hd = hd0 T D ∧ Agree (π.r c) (π.bd c) (bd T r D) := by
  obtain ⟨⟨_, _, ty : π.rc.id = .grp⟩, -, -, ok⟩ := (pick_mem h.2).1
  refine ⟨ty, fun c m => ?_⟩
  obtain ⟨-, b, sb, o, a, me, rc⟩ := ok c m
  obtain ⟨-, e, mo, x, y⟩ := gm_out r D dv hH p cs Θ sh H
  obtain ⟨t, rfl⟩ := mv_sealed x sb me
  obtain ⟨z, _, u, v, w⟩ := y t
  obtain rfl := (Ent.full.inj u).1
  exact ⟨(congrArg (·.hd) rc).symm.trans v, rc ▸ w⟩
theorem gm_view (H) : let Γ := gm r D dv hH p cs Θ
    Γ.view1 H = ⟨101, [], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ ∨ (Γ.chain H).2.1 = [(⟨101, D.f⟩, D.x)] ∧ ∃ qs,
    Γ.view1 H = ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ ∧ (qs 0 = port4 T.sy (hd0 T D).outer.1 ∨ qs 0 = port4 T.sy []) := by
  intro Γ
  obtain ⟨⟨a1, a2, a3, a4⟩, e, mo, x, -⟩ := gm_out r D dv hH p cs Θ sh H
  let C := fun b xs => decide (Γ.toReads.Covers (Γ.run.tab H) b xs)
  have t := D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [e], mo⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩)
  rw [← mv_ops x C] at t
  change ((Γ.chain H).1.len, (Γ.chain H).2) = _ at t
  have pt : ∀ y g, Γ.port (Γ.port1 H y g).1 = port4 T.sy (hd0 T D).outer.1 ∨ Γ.port (Γ.port1 H y g).1 = port4 T.sy [] := fun y g => by
    rw [Game.port1]
    cases u : LoggedLedger.pick (Γ.Has H y g) with
    | none => exact .inr rfl
    | some z =>
      obtain ⟨s, c, -⟩ := pick_mem u
      exact .inl (congrArg (fun y : (S T r D).Port => port4 T.sy y.1) ((gm_sel r D dv hH p cs Θ sh s).2 _ c).2.1)
  have v : Γ.view1 H = ⟨(Γ.chain H).1.len, (Γ.chain H).2.1.map fun z => (z.1, fun g => Γ.port (Γ.port1 H z.1 g).1), (Γ.chain H).2.2, D.lg, D.claims ++ D.named, []⟩ := by
    rw [← a1, ← a2, ← a3, ← a4]; rfl
  split_ifs at t <;> rw [v, (Prod.mk.inj t).1, (Prod.mk.inj t).2]
  exacts [.inr ⟨rfl, _, rfl, pt _ 0⟩, .inl rfl]
variable (hs : ∀ qs : ℕ → Ports (Wd 64), (∀ u ∈ [(qs 0).B, (qs 0).B', (qs 0).y0 0, (qs 0).y0 1, (qs 0).y1 0, (qs 0).y1 1], u ∈ [D.q.B, D.q.B', D.q.y0 0, D.q.y0 1, z64]) →
  NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩)))
include hs hp in
theorem no_shortCol (H) : ¬ (gm r D dv hH p cs Θ).ShortCol H := by
  rw [Game.ShortCol]
  rcases gm_view r D dv hH p cs Θ sh H with e | ⟨-, qs, e, q⟩ <;> rw [e]
  · exact fwd (Z r D dv hH) V.par.bits D.short0
  refine fwd (Z r D dv hH) V.par.bits (hs qs ?_)
  rcases q with q | q <;> rw [q]
  · obtain ⟨a, b, c⟩ : GroupKit.Same D.q (port4 T.sy (hd0 T D).outer.1) := MergedToy.same0 D hp
    rw [b, c, (a 0 two_pos).1, (a 1 one_lt_two).1, (a 0 two_pos).2, (a 1 one_lt_two).2, D.tie.z1 hp 0 two_pos, D.tie.z1 hp 1 one_lt_two]
    exact fun u m => by simp only [List.mem_cons] at m ⊢; tauto
  · have z : (hshB T.sy).symm 0 = z64 := hsh_zero T
    intro u m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inr (.inr (.inr (.inr z)))
theorem no_brk (H) {k} (s : (gm r D dv hH p cs Θ).Stage1 k) (tp) (op : (gm r D dv hH p cs Θ).M.Open H) :
    ¬ Found (fun a => s.flat.cut ((S T r D).h a)) (s.flat.brk H (s.flat.wit H tp)) := by
  let Γ := gm r D dv hH p cs Θ
  refine brk_fwd (Γ := Γ) s H _ ?_
  rcases gm_view r D dv hH p cs Θ sh H with e | ⟨c, qs, e, -⟩
  · simp only [Game.rings1]
    rw [show Γ.view1 H = _ from e]
    exact D.wide0
  have w : Γ.wit ((LoggedLedger.pick (Γ.Has H ⟨101, D.f⟩ 0)).elim Γ.w0 fun u => s.flat.wit H tp u.1 u.2) = D.w := by
    have f := Game.found1 s op (z := (⟨101, D.f⟩, D.x)) (g := 0) (c ▸ .head _) (one_pos.trans_eq (one' D).symm)
    rw [LoggedLedger.pick, dif_pos f]
    have i := (gm_sel r D dv hH p cs Θ sh f.choose_spec.1).1
    generalize f.choose = z at i
    obtain ⟨⟨⟨_, _, _, _⟩, _, _⟩, _⟩ := z
    cases i; rfl
  have k : ∀ x : View.Ring V.par, (x 0).2 = D.w → View.all ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ [x] =
      View.all ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ [fun _ => (0, D.w)] := fun x y => by
    simp only [View.all, View.ch, List.map_singleton, List.zip_cons_cons, List.zip_nil_right, List.flatMap_singleton, one' D, List.range_one, y]
    rfl
  simp only [Game.rings1]
  rw [show Γ.view1 H = _ from e, List.map_singleton, k _ w]
  exact D.wide1
/-- Both finders of stage 1 never win. -/
theorem hyp (lf cls) {n : ℕ} (hn : 2 * Q ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((told r D dv hH p cs).bare.stage1 Θ.seals Θ.call (k := false) lf cls).flat.Hyp Q n a b := by
  have u := fun H π x c m => ((gm_sel r D dv hH p cs Θ sh (H := H) (π := π) x).2 c m).2
  obtain ⟨x, y⟩ := (told r D dv hH p cs).budgets lf Θ.seals Θ.call
  exact ⟨x, by omega, fun s => (y s).trans hn, ha, hb, never _ (no_dev _ u) _, never _ (fun H tp ⟨_, z⟩ => z.elim (no_col _ u H tp) fun z =>
    no_brk r D dv hH p cs Θ sh H _ tp z.1.1.1 z.2) _⟩
end
/-- V ends on the chain with the payment. -/
theorem accepts {tb g a} (g1 : g.id = .grp ∧ g.hd = hd0 T D ∧ g.nv = 0) (a1 : a.id = .app ∧ a.hd = hd0 T D) (ag : G.Asked tb g) (aa : G.Asked tb a)
    (v : Θ.seals.V9 (tb ∘ Θ.call) (ent T r D g a).bare) : let X := told r D dv hH p cs
    Ends X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tb (Θ.seals.v9 (tb ∘ Θ.call) id (X.toReads.whole (out T r D true g a))) := by
  intro X
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, na⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := g1
  obtain ⟨rfl, rfl⟩ := a1
  refine ends X.bare (mv_v9 X.bare Θ.seals rfl _ id) fun a b => (D.trail _ _ _ a b).trans (if_pos (decide_eq_true
    ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, decide_eq_true v⟩, List.forall_mem_cons.2 ⟨ag.v7 rfl (mem_singleton_self _) trivial,
      List.forall_mem_singleton.2 (aa.v7 rfl (mem_singleton_self _) trivial)⟩, List.forall_mem_singleton.2 fun i l =>
      .inl ⟨_, _, .head _, rfl, rfl, rfl, ?_, fun _ => ⟨_, rfl, rfl, rfl⟩⟩⟩))
  · intro z y u c k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (List.mem_singleton.1 u))
    exact ⟨_, _, 0, u, rfl, Subsingleton.elim (α := Fin 1) _ _⟩
  · rw [GroupKit.one] at l
    show 0 = i
    omega
end PaidCells
