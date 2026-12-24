import PaidTheft.UsedGame
/-! With the device's approval in the block: no finder wins, no split or short collision occurs, the gaps are 0 and the excess is at most 0. -/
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
theorem costs_mono {S : CompiledLine.Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {G : Spec S} {P : Prover S} {O : Type} (a : LoggedLedger.Pw G P O) :
    ∀ {n m n' m'}, n ≤ n' → m ≤ m' → a.Costs n m → a.Costs n' m' := by
  induction a with
  | done => exact fun _ _ _ => trivial
  | coin _ _ _ ih => exact fun x y c i => ih i x y (c i)
  | ask _ _ ih => exact fun x y c => ⟨c.1.trans_le x, c.2.1.trans y, fun a => ih a (by omega) (by omega) (c.2.2 a)⟩
  | press => exact fun x y ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f.trans x, g.trans y, h⟩
namespace Used
open PayingToy (Victim)
open GroupKit (mv mv_sealed mv_ops q')
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} {N : Env Hd V} (r : NRow) {D : Led V} {ek} (dv : Dev T V ek) {A : Victim D} {hy : Wd 48 → Hd}
  (ft : Fits N A hy) {rd : Wd 48 ≃ (Fin 3 → K)} (hrd : V.rd = rd)
section
variable {G : Spec (sys T N r)} (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wd 48 → Wp G.W G.A (sys T N r).Rec)
  (q : (sys T N r).Rec → (sys T N r).Rec → Wp G.W G.A Unit)
/-- Prove the group for the device's word, ask the device, seal group and approval; mark the block only if both pass. -/
noncomputable def prog (Ys : Unit → Wd 48) : LoggedLedger.Pw G ((X r dv ft hrd).Pv Ys) (Out (F T N r) V.par) :=
  .use (p (Ys ())) ⟨(), trivial⟩ 0 q (fun g a => out T N r A (Ys ()) g a (decide (Ok T N r D hy (Ys ()) g a))) (out T N r A (Ys ()) (g0 T N r D) (g0 T N r D) false)
variable {n m : ℕ} (cs : ∀ Ys, (prog r dv ft hrd p q Ys).Costs n m)
noncomputable abbrev Y : Raid (X r dv ft hrd) G := Closer.raid (X := X r dv ft hrd) Θ (prog r dv ft hrd p q) cs rfl
noncomputable abbrev gm := (Y r dv ft hrd Θ p q cs).world.game
theorem vet_mv (tr w g a mo) : ∃ t, ((Y r dv ft hrd Θ p q cs).vet tr (out T N r A w g a mo)).moves = mv 100 D.mint D.f (Θ.seals.read (tr ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)))
    (mo && decide (Θ.seals.V9 (tr ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)).bare) && t) :=
  ⟨_, by simp [Raid.vet, Seals.v9, out, mv, Blk.shown]; exact ⟨rfl, rfl⟩⟩
theorem shape0 (Ys tr g a) : Shape r A (Ys ()) ((X r dv ft hrd).fin Ys (some ((Y r dv ft hrd Θ p q cs).vet tr (out T N r A (Ys ()) g a false))) []) :=
  ⟨⟨nofun, by rintro _ ⟨_, rfl⟩; rfl⟩, .inr ⟨⟨rfl, rfl, rfl⟩, _, _, (vet_mv r dv ft hrd Θ p q cs tr (Ys ()) g a false).choose_spec, nofun⟩⟩
theorem shape1 (Ys tr g a mo rt) : Shape r A (Ys ()) ((X r dv ft hrd).fin Ys (some ((Y r dv ft hrd Θ p q cs).vet tr (out T N r A (Ys ()) g a mo))) [(⟨(), trivial⟩, rt)]) :=
  ⟨⟨List.forall_mem_singleton.2 rfl, by rintro _ ⟨_, rfl⟩; rfl⟩, .inr ⟨⟨rfl, rfl, rfl⟩, _, _, (vet_mv r dv ft hrd Θ p q cs tr (Ys ()) g a mo).choose_spec, fun _ => .head _⟩⟩
theorem not_stolen {w tb o} (s : Shape r A w o) : ¬ (Y r dv ft hrd Θ p q cs).world.Stolen tb o := fun ⟨⟨a, b⟩, c⟩ => by
  have e : (Y r dv ft hrd Θ p q cs).world.view tb o = vw r dv ft tb o := 
    congrArg (View.mk _ · _ _ _ _) (List.map_congr_left fun z _ => congrArg _ (funext fun _ => port_w6 N.q0 _))
  rw [e] at a b c
  exact vw_safe r dv ft tb s a b (.inr c)
variable (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc T N r D y) {M} (off : ∀ w, (p w).Within (G.Off (0 : ℕ)) M)
include off in
theorem gaps : (Y r dv ft hrd Θ p q cs).world.salts ≤ 0 ∧ (Y r dv ft hrd Θ p q cs).world.words ≤ 0 ∧ ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf,
    (Y r dv ft hrd Θ p q cs).world.Hit (fun Ys => ((Y r dv ft hrd Θ p q cs).world.Pv Ys).kl) (fun Ys => ((Y r dv ft hrd Θ p q cs).world.Pv Ys).first) ≤ (Y r dv ft hrd Θ p q cs).world.Hit (α := α) ν qf :=
  (Y r dv ft hrd Θ p q cs).use_gaps (fun _ => rfl) (fun _ _ => rfl) rfl (fun Ys => off (Ys ())) (fun Ys _ tr => not_stolen r dv ft hrd Θ p q cs (shape0 r dv ft hrd Θ p q cs Ys tr _ _))
    fun Ys _ tr g a rt => not_stolen r dv ft hrd Θ p q cs (shape1 r dv ft hrd Θ p q cs Ys tr g a _ rt)
include off in
theorem fix (U : Flat ((F T N r).heads (framed_is _ _)).toBind (gm r dv ft hrd Θ p q cs).M) {t} (l : 2 * n ≤ t) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : U.Fix n t a b :=
  (Y r dv ft hrd Θ p q cs).use_fix (fun _ => rfl) rfl (fun Ys => off (Ys ())) U l ha hb
include hdec off
theorem gm_out (H) : ∃ w, let o := (gm r dv ft hrd Θ p q cs).out H; Shape r A w o ∧
    (∀ z ∈ o.held, z.1.id = false ∧ ∃ κ : Wd 32, z.2.τ 0 = .first ([], (pcY T D w).1, some (0 : Fin 1)) ((κ.1 ++ (nx D).1, 0, 0), tops, 0, [])) ∧
    ∀ b ∈ o.sealed, ∀ e ∈ b.ents, ∃ g a, Ok T N r D hy w g a ∧ e = ent T N r g a (bd T N r (hy w, nx D)) (pickB T N r D (pcY T D w).1 a) ∧
      ∀ x : (sys T N r).Rec, x.q 0 = a.q 0 → ¬ (sys T N r).Fresh ((gm r dv ft hrd Θ p q cs).M.L H) x := by
  obtain ⟨Ys, ⟨tr, u⟩ | ⟨κ, lv, u⟩⟩ := (Y r dv ft hrd Θ p q cs).use_out (fun _ => rfl) rfl (fun Ys => off (Ys ())) H <;> refine ⟨Ys (), ?_⟩ <;> intro o
  · rw [show o = _ from u]
    exact ⟨shape0 r dv ft hrd Θ p q cs Ys tr _ _, nofun, fun b c e v => nomatch (mv_sealed (vet_mv r dv ft hrd Θ p q cs tr (Ys ()) (g0 T N r D) (g0 T N r D) false).choose_spec c v).1⟩
  have hl : ∀ x, ∀ z ∈ ((X r dv ft hrd).fin Ys x [(⟨(), trivial⟩, ((X r dv ft hrd).Pv Ys).root ⟨(), trivial⟩ κ lv)]).held, z.1.id = false ∧
      ∃ κ : Wd 32, z.2.τ 0 = .first ([], (pcY T D (Ys ())).1, some (0 : Fin 1)) ((κ.1 ++ (nx D).1, 0, 0), tops, 0, []) := fun x z c => by
    obtain rfl := List.mem_singleton.1 (List.mem_filter.1 c).1
    exact ⟨rfl, κ, congrArg (fun f => Tau.first _ ((_, 0, 0), (w64 f).1, 0, [])) (funext fun j => tree_top2 N r ft.h _ 3 _ _ (by omega))⟩
  rcases u with u | ⟨tr, g, a, u, nf⟩ <;> rw [show o = _ from u]
  · exact ⟨⟨⟨List.forall_mem_singleton.2 rfl, by rintro _ ⟨_, rfl⟩; rfl⟩, .inl ⟨rfl, rfl, rfl, rfl⟩⟩, hl _, nofun⟩
  refine ⟨shape1 r dv ft hrd Θ p q cs Ys tr _ _ _ _, hl _, fun b c e v => ?_⟩
  obtain ⟨t, rfl⟩ := mv_sealed (vet_mv r dv ft hrd Θ p q cs tr (Ys ()) g a _).choose_spec c v
  obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1
  have ok := of_decide_eq_true c1
  refine ⟨g, a, ok, (Θ.read_eq hdec (of_decide_eq_true c2)).trans ?_, nf⟩
  show ent T N r g a (bd T N r g.hd) (pickB T N r D (bd T N r g.hd).y.2.1 a) = _
  rw [show g.hd = (hy (Ys ()), nx D) from ok.1.1.2.1, yY r ft]
theorem gm_pick (H y g) : ((gm r dv ft hrd Θ p q cs).pick H y g).1.1.id = true ∧ ((gm r dv ft hrd Θ p q cs).pick H y g).1.2 = eta T N r D := by
  rw [Game.pick]; split_ifs with u
  swap; · exact ⟨rfl, rfl⟩
  obtain ⟨w, -, -, k⟩ := gm_out r dv ft hrd Θ p q cs hdec off H
  obtain ⟨b, c, s | ⟨z, a, s, e1, e2⟩⟩ := u.choose_spec.2 <;> obtain ⟨g, _, i, e, -⟩ := k b c _ s
  · cases e
  cases (Ent.full.inj e).1
  have : u.choose.1.1.id = true := e1 ▸ i.1.1.1
  refine ⟨this, e2.trans ?_⟩
  rw [this]
  exact (hd_eq N r ft.h _).trans (by rw [yY r ft]; rfl)
theorem gm_view (H) : (gm r dv ft hrd Θ p q cs).view H = vw r dv ft ((gm r dv ft hrd Θ p q cs).run.tab H) ((gm r dv ft hrd Θ p q cs).out H) :=
  congrArg (View.mk _ · _ _ _ _) (List.map_congr_left fun z _ => congrArg _ (funext fun g => by
    rw [(gm_pick r dv ft hrd Θ p q cs hdec off H z.1 g).2]; exact port_w6 N.q0 _))
theorem no_short (H) : ¬ (gm r dv ft hrd Θ p q cs).ledgerGame.ShortCol H := by
  obtain ⟨w, s, -⟩ := gm_out r dv ft hrd Θ p q cs hdec off H
  rw [LedgerGame.ShortCol, show (gm r dv ft hrd Θ p q cs).ledgerGame.view H = _ from gm_view r dv ft hrd Θ p q cs hdec off H]
  exact fwd (Z r dv ft) V.par.bits (vw_short r dv ft _ s)
theorem no_win (H) : ¬ (gm r dv ft hrd Θ p q cs).ledgerGame.use.Win H := by
  rintro ⟨⟨tr, rg⟩, -, x⟩
  obtain ⟨w, s, -⟩ := gm_out r dv ft hrd Θ p q cs hdec off H
  simp only [LedgerGame.Three, LedgerGame.Thf, Game.ledgerGame] at x
  rw [gm_view r dv ft hrd Θ p q cs hdec off H] at x tr rg
  exact vw_safe r dv ft _ s tr rg (x.imp_right And.left)
theorem no_split {leaf wh} (H) : ¬ ((gm r dv ft hrd Θ p q cs).low false leaf wh).Split H := fun f => by
  obtain ⟨w, -, hl, k⟩ := gm_out r dv ft hrd Θ p q cs hdec off H
  have key : ∀ s ∈ ((gm r dv ft hrd Θ p q cs).low false leaf wh).strs H, Lst (pcY T D w).1 (outs D) (nx D) s := fun s u => by
    rcases List.mem_append.1 u with u | u <;> obtain ⟨z, u, v⟩ := List.mem_flatMap.1 u
    · rcases List.mem_append.1 u with u | u
      · obtain ⟨y, c1, rfl⟩ := List.mem_map.1 u
        obtain ⟨b, c2, u1⟩ := List.mem_flatMap.1 c1
        obtain ⟨e, u2, v2⟩ := List.mem_flatMap.1 u1
        obtain ⟨g, a, ok, rfl, -⟩ := k b c2 e u2
        rcases List.mem_pair.1 v2 with rfl | rfl
        · have v : s ∈ (F T N r).calls g.id ((bd T N r (hy w, nx D)).τ 0) := v
          rw [show g.id = true from ok.1.1.1] at v
          have := grp_calls2 N r ft.h _ s v
          rwa [yY r ft] at this
        · obtain ⟨-, y1, κ, y2⟩ := fine_pick r ok.2.2
          have v : s ∈ (F T N r).calls a.id (.first (pickB T N r D (pcY T D w).1 a).y (pickB T N r D (pcY T D w).1 a).rt) := v
          rw [ok.2.1.1, y1, y2] at v
          exact app_calls2 N r ft.h _ _ _ _ s v
      · obtain ⟨i, κ, e⟩ := hl z u
        have v : s ∈ (F T N r).calls z.1.id (z.2.τ 0) := v
        rw [i, e] at v
        exact app_calls2 N r ft.h _ _ _ _ s v
    · rcases List.mem_append.1 u with u | u <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 u
      swap; · cases v
      obtain ⟨x, y⟩ := gm_pick r dv ft hrd Θ p q cs hdec off H i.1.1 i.2
      have v : s ∈ (F T N r).hcalls ((gm r dv ft hrd Θ p q cs).pick H i.1.1 i.2).1.1.id ((gm r dv ft hrd Θ p q cs).pick H i.1.1 i.2).1.2 := (List.flatMap_singleton _ _ ▸ v :)
      rw [x, y] at v
      exact head_calls N r ft.h (wd_len _) _ _ s v
  exact found_iff.1 f fun a x b y e => hash2_apart V.H (wd_len _) (key a x) (key b y) (ft.h ▸ e)
theorem no_excess {leaf wh} {t a b : ℝ} (t0 : 0 ≤ t) (ha : 0 < a) (hb : 0 < b) : ((gm r dv ft hrd Θ p q cs).low false leaf wh).flat.excess t a b ≤ 0 := by
  refine Flat.calm _ (Flat.plays' (S := sys T N r) _ (bd T N r) fun H π o c g => ?_) (no_win r dv ft hrd Θ p q cs hdec off) t0 ha hb
  obtain ⟨w, -, -, k⟩ := gm_out r dv ft hrd Θ p q cs hdec off H
  obtain ⟨-, fr, x⟩ := (pick_mem o.2).1
  obtain ⟨y, c1, e1⟩ := List.mem_map.1 (x c g).2
  obtain ⟨b, c2, u1⟩ := List.mem_flatMap.1 c1
  obtain ⟨e, u2, v2⟩ := List.mem_flatMap.1 u1
  obtain ⟨g, a, ok, rfl, nf⟩ := k b c2 e u2
  rcases List.mem_pair.1 v2 with rfl | rfl <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e1
  · rw [← e2, show π.rc.hd = (hy w, nx D) from (congrArg (·.hd) e1).symm.trans ok.1.1.2.1]
  · exact absurd fr (nf _ (congrArg (Rec.q · 0) e1).symm)
omit hdec off
theorem whole1 {w g a mo} : (Z r dv ft).Whole1 (out T N r A w g a mo) := fun b _ x u c _ => ⟨x.nv, u, Subsingleton.elim (α := Fin 1) _ _⟩
end
end Used
end PaidTheft
