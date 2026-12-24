import PaidTheft.TheftGame
/-! No finder wins, names and first digests do not collide, and V accepts the payment. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace PaidTheft
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit (un w6 port port_w6 k0 w64 Dev zs zs_len rd_zero six Same same good good_half acc_zero one one' tie0 fwd past_len)
open PayingToy (Led)
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
open PayingToy (Ask)
open GroupKit (mv mv_sealed mv_ops q')
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} {N : Env Hd V} (r : NRow) {D : Led V} {ek} (dv : Dev T V ek) (A : Ask D) (ft : Fits T N D)
  {rd : Wd 48 ≃ (Fin 3 → K)} (hrd : V.rd = rd)
section
variable {G : Spec (sys T N r)} (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wp G.W G.A (Out (F T N r) V.par)) {n m : ℕ}
  (cs : ∀ Ys, (Pw.thenPress (P := (X r dv A ft hrd).Pv Ys) p ⟨(), trivial⟩).Costs n m)
  (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc N r D dv y) {M} (off : p.Within (G.Off (0 : ℕ)) M)
  (sh : p.Outs fun o => ∃ g a mo, (mo = true → (lp T N r D).Gives g ∧ (la N r D dv).Gives a) ∧ o = out T N r A g a mo)
include hdec off sh
theorem gm_view (H) : let Γ := gm r dv A ft hrd Θ p cs; let lg := (Γ.out H).lg
    (Γ.view H = ⟨0, [], [], lg, [], []⟩ ∧ (Γ.out H).claims = []) ∨ (Γ.out H).claims = D.claims ∧ (Γ.view H = ⟨101, [], minted 0 D.mint, lg, D.claims ++ D.named, []⟩ ∨
    (Γ.chain H).2.1 = [(⟨101, D.f⟩, D.x)] ∧ Γ.view H = ⟨102, [(⟨101, D.f⟩, fun _ => q' D)], minted 0 D.mint, lg, D.claims ++ D.named, []⟩) := by
  intro Γ lg
  obtain ⟨⟨a4, -⟩, ⟨x, a2, a3⟩ | ⟨⟨a2, a3⟩, e, mo, x, -⟩⟩ := gm_out r dv A ft hrd Θ p cs hdec off sh H
  · refine .inl ⟨?_, a2⟩
    rw [Game.view, Game.chain, Game.ops, Reads.ops, x, a2, a3, a4]; rfl
  let C := fun b xs => decide (Γ.toReads.Covers (Γ.run.tab H) b xs)
  have t := D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [e], mo⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩)
  rw [← mv_ops x C] at t
  change ((Γ.chain H).1.len, (Γ.chain H).2) = _ at t
  have v : Γ.view H = ⟨(Γ.chain H).1.len, (Γ.chain H).2.1.map fun z => (z.1, fun _ => q' D), (Γ.chain H).2.2, lg, D.claims ++ D.named, []⟩ := by
    rw [← a2, ← a3, ← a4]
    exact congrArg (View.mk _ · _ _ _ _) (List.map_congr_left fun z _ => congrArg _ (funext fun g => by
      rw [(gm_pick r dv A ft hrd Θ p cs hdec off sh H z.1 g).2]; exact port0 r ft))
  refine .inr ⟨a2, ?_⟩
  split_ifs at t <;> rw [v, (Prod.mk.inj t).1, (Prod.mk.inj t).2]
  exacts [.inr ⟨rfl, rfl⟩, .inl rfl]
theorem no_short (H) : ¬ (gm r dv A ft hrd Θ p cs).ledgerGame.ShortCol H := by
  obtain ⟨a, b, c⟩ := same D.rel (tie0 D)
  have l := (gm_out r dv A ft hrd Θ p cs hdec off sh H).1.2.1
  rw [LedgerGame.ShortCol]
  rcases gm_view r dv A ft hrd Θ p cs hdec off sh H with ⟨e, -⟩ | ⟨-, e | ⟨-, e⟩⟩ <;> rw [show (gm r dv A ft hrd Θ p cs).ledgerGame.view H = _ from e]
  · refine fwd (Z r dv ft) V.par.bits (nc_sub (A.short0 _ l) fun c u => V.fm.mem_only.2 ((V.fm.mem_only.1 u).imp_left fun u => ?_))
    simp only [View.short, List.flatMap_nil, List.map_nil, List.nil_append, List.append_nil, List.mem_append] at u ⊢
    exact .inl (.inr u)
  · exact fwd (Z r dv ft) V.par.bits (A.short0 _ l)
  · refine fwd (Z r dv ft) V.par.bits (Eq.subst (motive := fun l => NoColl _ (V.fm.only l)) ?_ (A.short1 _ l))
    simp only [View.short, List.flatMap_singleton, tieCalls, b, c, (a 0 two_pos).1, (a 0 two_pos).2, (a 1 one_lt_two).1, (a 1 one_lt_two).2]
theorem no_win (H) : ¬ (gm r dv A ft hrd Θ p cs).ledgerGame.use.Win H := by
  rintro ⟨⟨tr, rg⟩, -, w⟩
  obtain ⟨va, st⟩ := trail_ok (gm r dv A ft hrd Θ p cs).δ ((gm r dv A ft hrd Θ p cs).ops H)
  have va : Valid ((gm r dv A ft hrd Θ p cs).view H).len ((gm r dv A ft hrd Θ p cs).view H).ch ((gm r dv A ft hrd Θ p cs).view H).ms := by
    rw [show ((gm r dv A ft hrd Θ p cs).view H).ch = _ from List.map_map]
    exact va
  have l := (gm_out r dv A ft hrd Θ p cs hdec off sh H).1.2.1
  have lo : ∀ z ∈ ((gm r dv A ft hrd Θ p cs).out H).lg, z.2.Ok := fun z u => l z u ▸ A.ok
  have ms : ((gm r dv A ft hrd Θ p cs).chain H).2.2 = ((gm r dv A ft hrd Θ p cs).view H).ms := rfl
  simp only [LedgerGame.Three, LedgerGame.Thf, Game.ledgerGame] at w
  rcases gm_view r dv A ft hrd Θ p cs hdec off sh H with ⟨e, cl⟩ | ⟨cl, e | ⟨c, e⟩⟩ <;> rw [e, cl] at w <;> rw [e] at va tr rg ms
  · simp [View.Sup, View.Dbl, Par.Dbl, View.Dev, View.Thf, View.ch, pool] at w
  · obtain ⟨x1, x2, x3, -⟩ := Fm.four (ws := []) ⟨va, tr, nofun, lo⟩ rg .nil (A.wide0 _ l) (A.short0 _ l) (List.Subset.refl _) (List.Subset.refl _)
    rcases w with (w | w | w) | ⟨⟨_, m, -⟩, -⟩
    exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, nomatch m]
  have sx := st (⟨101, D.f⟩, D.x) (by rw [show (trail _ _).2.1 = _ from c]; exact .head _)
  rw [show (trail _ _).2.1 = _ from c, show (trail _ _).2.2 = _ from ms] at sx
  obtain ⟨x1, x2, x3, -⟩ := Fm.four (V := ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, ((gm r dv A ft hrd Θ p cs).out H).lg, D.claims ++ D.named, []⟩)
    (ws := [fun _ => (V.par.Lk D.k (V.Fk D.z), D.w)]) ⟨va, tr, List.forall_mem_singleton.2 fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact D.tie, lo⟩ ⟨rg.forms, rg.log, rg.named, rg.files⟩ (.cons (fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact ⟨(show D.x = _ from sx) ▸ D.rel, D.rng⟩) .nil) (A.wide1 _ l) (A.short1 _ l) (List.Subset.refl _) (List.Subset.refl _)
  rcases w with (w | w | w) | ⟨⟨_, m, -⟩, -⟩
  exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, nomatch m]
theorem no_split {leaf wh} (H) : ¬ ((gm r dv A ft hrd Θ p cs).low false leaf wh).Split H := fun f => by
  obtain ⟨key, pc, tp, l, hl⟩ := (gm_out r dv A ft hrd Θ p cs hdec off sh H).1.2.2
  have gc := grp_calls N r ft.h (hd := hd0 N D) (y0 r ft) rfl
  obtain ⟨lv, s3⟩ := (ba_spec N r D dv).2.2.1
  have nc : NoColl (fun s => (N.h s).1.take 60) _ := ft.h.symm ▸ hash_apart V.H (pc0 T D).1 (w6 (six V D.x 0 D.w)).1 (V.par.tid D.x.f.sd).1
    (key := key) (pc' := pc) (tp := tp) (R := (N.h (sR pc tp)).1) ⟨l.1, wd_len _, l.2⟩
  refine found_iff.1 f (nc_sub nc fun s u => ?_)
  rcases List.mem_append.1 u with u | u <;> obtain ⟨z, u, v⟩ := List.mem_flatMap.1 u
  · rcases List.mem_append.1 u with u | u
    · have e := gm_bod r dv A ft hrd Θ p cs hdec off sh u
      obtain ⟨⟨_ | _, _, st, _⟩, b⟩ := z <;> dsimp only at e <;> subst e <;> refine List.mem_append_left _ ?_
      · refine own_calls N r ft.h (hd0 N D) (pc0 T D) rfl rfl lv ?_
        rw [← (s3 fun i => (st i).ρ).1, ← (s3 fun i => (st i).ρ).2]
        exact v
      · exact gc v
    · obtain ⟨i, e⟩ := hl z u
      have v : s ∈ (F T N r).calls z.1.id (z.2.τ 0) := v
      rw [i, e, app_calls] at v
      exact List.mem_append_right _ v
  · rcases List.mem_append.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 u
    swap; · cases v
    obtain ⟨x, y⟩ := gm_pick r dv A ft hrd Θ p cs hdec off sh H i.1.1 i.2
    have v : s ∈ (F T N r).hcalls ((gm r dv A ft hrd Θ p cs).pick H i.1.1 i.2).1.1.id ((gm r dv A ft hrd Θ p cs).pick H i.1.1 i.2).1.2 :=
      (List.flatMap_singleton _ _ ▸ v :)
    rw [x, y] at v
    exact List.mem_append_left _ (gc (List.mem_append_left _ v))
theorem no_excess {leaf wh} {t a b : ℝ} (t0 : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) : ((gm r dv A ft hrd Θ p cs).low false leaf wh).flat.excess t a b ≤ 0 := by
  obtain ⟨s1, s2, -⟩ := ba_spec N r D dv
  refine Flat.calm _ (Flat.plays (S := sys T N r) _ (play N r D dv) (by rintro (_ | _); exacts [s1, fun _ _ _ _ => rfl])
    (by rintro (_ | _); exacts [s2, fun _ _ => ⟨rfl, rfl, rfl⟩]) fun H π o c g => ?_)
    (no_win r dv A ft hrd Θ p cs hdec off sh) t0 ha hb
  exact gm_bod r dv A ft hrd Θ p cs hdec off sh ((pick_mem o.2).1.2.2 c g).2
end
/-- V holds the mint and the payment; the log is one entry, r under an honest word. -/
def Paid {L : Type} [Field L] {V : Side L} (D : Led V) (r : V.par.Req) (U : View V.par) (Hon : Wd 48 → Prop) (_ : Job V.par) : Prop :=
  (U.len = 102 ∧ U.ch = [⟨101, D.f⟩] ∧ U.ms = minted 0 D.mint) ∧ U.named = D.claims ++ D.named ∧ ∃ Y, Hon Y ∧ U.lg = [(Y, r)]
theorem accepts {G : Spec (sys T N r)} (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wp G.W G.A (Out (F T N r) V.par)) {n m : ℕ}
    (cs : ∀ Ys, (Pw.thenPress (P := (X r dv A ft hrd).Pv Ys) p ⟨(), trivial⟩).Costs n m) {tb g a} (g1 : g.id = true ∧ g.hd = hd0 N D) (a1 : a.id = false ∧ a.hd = hd0 N D)
    (ag : G.Asked tb g) (aa : G.Asked tb a) (v : Θ.seals.V9 (tb ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)).bare) (Ys rt) :
    let o := (X r dv A ft hrd).fin Ys (some (out T N r A g a true)) [(⟨(), trivial⟩, rt)]
    Paid D A.r ((Y r dv A ft hrd Θ p cs).view tb o) o.Hon o.job := by
  intro o
  obtain ⟨_, _, st, ng⟩ := g
  obtain ⟨_, _, sa, na⟩ := a
  obtain ⟨rfl, rfl⟩ := g1
  obtain ⟨rfl, rfl⟩ := a1
  refine ⟨?_, rfl, _, ⟨(), rfl⟩, rfl⟩
  have x : (Θ.seals.v9 (tb ∘ Θ.call) id o).moves = mv 100 D.mint D.f (ent T N r ⟨true, hd0 N D, st, ng⟩ ⟨false, hd0 N D, sa, na⟩ (b1 T Hd) (b1 T Hd)) true := by
    simp [Seals.v9, o, World.fin, out, mv, v]
  let C := fun (b : Blk (F T N r) V.par) xs => decide (b.more = true ∧ (Z r dv ft).Cov (G.V7 tb) b.ents xs)
  have t := (D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [ent T N r ⟨true, hd0 N D, st, ng⟩ ⟨false, hd0 N D, sa, na⟩ (b1 T Hd) (b1 T Hd)], true⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)).trans (if_pos (decide_eq_true ⟨rfl, List.forall_mem_cons.2 ⟨ag.v7 rfl (mem_singleton_self _) trivial,
      List.forall_mem_singleton.2 (aa.v7 rfl (mem_singleton_self _) trivial)⟩, List.forall_mem_singleton.2 fun i l =>
      .inl ⟨_, _, .head _, ft.x, rfl, rfl, by rw [GroupKit.one] at l; exact (Nat.lt_one_iff.1 l).symm, fun _ => ⟨_, rfl, rfl, rfl⟩⟩⟩))
  rw [← mv_ops x C] at t
  obtain ⟨t1, t2⟩ := Prod.mk.inj t
  exact ⟨t1, List.map_map.trans (congrArg (·.1.map (·.1)) t2), congrArg (·.2) t2⟩
/-- The closer and the program p, for one value of the constants. -/
theorem met : ∃ (G : Spec (sys T N r)) (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wp G.W G.A (Out (F T N r) V.par))
    (cs : ∀ Ys, (Pw.thenPress (P := (X r dv A ft hrd).Pv Ys) p ⟨(), trivial⟩).Costs (2 ^ 101 + 8) (2 ^ 102 + 4)),
    (∀ τ y v, Θ.dec τ (Θ.key y) v = dc N r D dv y) ∧ p.Within (G.Off (0 : ℕ)) (2 ^ 101) ∧
    (p.Outs fun o => ∃ g a mo, (mo = true → (lp T N r D).Gives g ∧ (la N r D dv).Gives a) ∧ o = out T N r A g a mo) ∧
    (∀ x, G.full x ∧ G.need x = []) ∧ 1 - 1 / 2 ^ 8 ≤ (Y r dv A ft hrd Θ p cs).Pr (Paid D A.r) := by
  obtain ⟨Θ, ⟨hon, ⟨ex⟩⟩, cv, hdec, cl⟩ := native_types (B := K') (Z r dv ft) T.P.kp (dc N r D dv) (b1 T Hd, b1 T Hd, eta T N r D) T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  have : Nonempty Θ.Sh := ⟨(⟨[], nofun, by simp⟩, ex)⟩
  choose! sh h1 h2 using fun g a u v => cl _ (passes r dv ft (g := g) (a := a) u v (b1 T Hd) (b1 T Hd))
  obtain ⟨n, p, cs, off, ou, wn⟩ := Θ.mine0 (b1 T Hd, b1 T Hd, eta T N r D) hon (lp T N r D) (la N r D dv) (.refl _) sh
    (fun g a x y => ⟨h1 g a x y, by rw [GroupPlan.bits_nil _ cv]; exact Nat.zero_le _⟩) (fun g a => out T N r A g a true) (out T N r A (g0 T N r D) (g0 T N r D) false)
  have cs' : ∀ Ys, (Pw.thenPress (P := (X r dv A ft hrd).Pv Ys) p ⟨(), trivial⟩).Costs (2 ^ 101 + 8) (2 ^ 102 + 4) := fun Ys =>
    Pw.lift_costs (fun o n m a b => by exact ⟨_, _, 0, 0, Spec.ready_costs _, a, b, fun _ => trivial⟩) _ _ _ cs
  refine ⟨_, Θ.closer' _ _ n, p, cs', hdec, off, ou.imp fun o h => h.elim (fun e => ⟨_, _, false, nofun, e⟩) fun ⟨g, a, x, y, e⟩ => ⟨g, a, _, fun _ => ⟨x, y⟩, e⟩,
    fun _ => ⟨trivial, rfl⟩, Raid.late_real _ (fun _ _ => rfl) rfl off (fun _ => ⟨trivial, rfl⟩) _ (wn _ fun tb g a x y ag aa v Ys tb' rt e => ?_)⟩
  refine accepts r dv A ft hrd _ p cs' ⟨x.1.1, x.1.2.1⟩ ⟨y.1.1, y.1.2.1⟩ (ag.grow e) (aa.grow e) ?_ Ys rt
  exact Eq.subst (motive := fun ts => (Θ.closer' _ _ n).seals.V9 ts _) (funext fun w => (e.2 _ fun n => n _ rfl).symm) ((h2 g a x y).elim (v _))
theorem whole1 {g a mo} : (Z r dv ft).Whole1 (out T N r A g a mo) := fun b _ x u c _ => ⟨x.nv, u, Subsingleton.elim (α := Fin 1) _ _⟩
end PaidTheft
