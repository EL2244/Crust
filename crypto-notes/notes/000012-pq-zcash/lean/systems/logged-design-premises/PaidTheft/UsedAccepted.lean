import PaidTheft.UsedPremises
/-! The real device's answer gives a passing approval; the parties' program; V accepts. -/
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
/-- V holds the mint and the payment; the note and the policy are named; the log is one entry, the request under the policy's honest key. -/
def Spent {L : Type} [Field L] {V : Side L} (D : Led V) (r : V.par.Req) (note : V.par.Opening) (file : Wd 48 → V.par.File) (U : View V.par) (Hon : Wd 48 → Prop) (_ : Job V.par) : Prop :=
  (U.len = 102 ∧ U.ch = [⟨101, D.f⟩] ∧ U.ms = minted 0 D.mint) ∧ U.named = D.claims ++ [note] ∧ ∃ Y, Hon Y ∧ U.lg = [(Y, r)] ∧ U.files = [file Y]
namespace Used
open PayingToy (Victim)
open GroupKit (mv mv_sealed mv_ops q')
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} {N : Env Hd V} (r : NRow) {D : Led V} {ek} (dv : Dev T V ek) {A : Victim D} {hy : Wd 48 → Hd}
  (ft : Fits N A hy) {rd : Wd 48 ≃ (Fin 3 → K)} (hrd : V.rd = rd)
theorem fine_real (z : Unit → Wd 32) (ρ κ) (s : Fin 1024 → Wd 32) (ρ0 ρ1 a) : let P := (X r dv ft hrd).Pv (V.Fk ∘ z); let e : P.Req := ⟨(), trivial⟩
    let c : P.Rc := (e, ((setup r dv ft hrd).opens z e).choose, ρ)
    P.From e 0 (.next (.next (.first (P.y e) (P.root e κ fun p => (sys T N r).h (P.col (s p) (P.f c p)))) (P.msg c [ρ0])) (P.msg c [ρ1, ρ0])) a →
    (a.st 0).ρ = ρ0 → (a.st 1).ρ = ρ1 → ∃ b, Fine T N r D (pcY T D (V.Fk (z ()))).1 a b := by
  intro P e c f e0 e1
  obtain ⟨_, _, st, _⟩ := a
  obtain ⟨⟨rfl, rfl, rfl⟩, -, f0, f1, f2⟩ := f
  subst e0 e1
  let U := (setup r dv ft hrd).on (V.Fk ∘ z)
  have ac := U.device.complete (exQ T Hd V).choose_spec.1 (by decide) (by decide) (z := c) ((setup r dv ft hrd).opens z e).choose_spec.1 (st 0).ρ (st 1).ρ (st 2).ρ
  refine ⟨U.body e κ (fun p => (sys T N r).h (P.col (s p) (P.f c p))) (U.device.m2 c (st 0).ρ) (U.device.m3 c (st 0).ρ (st 1).ρ) (P.f c)
    fun i => if h : i < 1024 then s ⟨i, h⟩ else k0, U.check ⟨le_rfl, rfl⟩ (fun t _ _ i j e => (congrFun (parse_eq w64 t) _).trans
      (congrArg t (Fin.ext ((congrArg (· % 64) e).trans (Nat.mod_eq_of_lt j.2))))) ac (fun i l => ?_) (fun i _ => ?_) trivial, rfl, κ,
    congrArg (fun f => ((_, 0, 0), (w64 f).1, 0, [])) (funext fun j => tree_top2 N r ft.h _ 3 _ _ (by omega))⟩
  · interval_cases i
    exacts [(Prod.mk.inj f0).1, (Prod.mk.inj f1).1, (Prod.mk.inj f2).1]
  · exact congrArg (fun x => N.h ((std T Hd).w.encLeaf false (x, P.f c i))) (by rw [dif_pos (show i.1 < 1024 from i.2)]; rfl)
theorem accepts {G : Spec (sys T N r)} (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p q) {n m : ℕ} (cs : ∀ Ys, (prog r dv ft hrd p q Ys).Costs n m) {tb g a} (Ys rt)
    (ok : Ok T N r D hy (Ys ()) g a) (ag : G.Asked tb g) (aa : G.Asked tb a) (v : Θ.seals.V9 (tb ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)).bare) :
    let o := (X r dv ft hrd).fin Ys (some (out T N r A (Ys ()) g a (decide (Ok T N r D hy (Ys ()) g a)))) [(⟨(), trivial⟩, rt)]
    Spent D A.r A.note A.file ((Y r dv ft hrd Θ p q cs).view tb o) o.Hon o.job := by
  rw [decide_eq_true ok]
  intro o
  obtain ⟨_, _, st, ng⟩ := g
  obtain ⟨_, _, sa, na⟩ := a
  obtain ⟨⟨⟨rfl, rfl, -⟩, -⟩, ⟨rfl, rfl⟩, -⟩ := ok
  refine ⟨?_, rfl, _, ⟨(), rfl⟩, rfl, rfl⟩
  have x : (Θ.seals.v9 (tb ∘ Θ.call) id o).moves = mv 100 D.mint D.f (ent T N r ⟨true, (hy (Ys ()), nx D), st, ng⟩ ⟨false, hd0 N D, sa, na⟩ (b1 T Hd) (b1 T Hd)) true := by
    simp [Seals.v9, o, World.fin, out, mv]; exact ⟨rfl, v⟩
  let C := fun (b : Blk (F T N r) V.par) xs => decide (b.more = true ∧ (Z r dv ft).Cov (G.V7 tb) b.ents xs)
  have t := (D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [ent T N r ⟨true, (hy (Ys ()), nx D), st, ng⟩ ⟨false, hd0 N D, sa, na⟩ (b1 T Hd) (b1 T Hd)], true⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)).trans (if_pos (decide_eq_true ⟨rfl, List.forall_mem_cons.2 ⟨ag.v7 rfl (mem_singleton_self _) trivial,
      List.forall_mem_singleton.2 (aa.v7 rfl (mem_singleton_self _) trivial)⟩, List.forall_mem_singleton.2 fun i l =>
      .inl ⟨_, _, .head _, ft.x _, rfl, rfl, by rw [GroupKit.one] at l; exact (Nat.lt_one_iff.1 l).symm, fun _ => ⟨_, rfl, rfl, rfl⟩⟩⟩))
  rw [← mv_ops x C] at t
  obtain ⟨t1, t2⟩ := Prod.mk.inj t
  exact ⟨t1, List.map_map.trans (congrArg (·.1.map (·.1)) t2), congrArg (·.2) t2⟩
noncomputable def en (ν : ℕ) : (sys T N r).Dig × (sys T N r).Cl := ((((le 64 ν).take 60, 0, 0) : Str × ℕ × ℕ), (0 : ℕ))
theorem made {Ys τ a} (f : ((X r dv ft hrd).Pv Ys).From ⟨(), trivial⟩ 0 τ a) : Made (S := sys T N r) false (hd0 N D) 0 (fun _ => en r) (256 ^ 64) a := by
  have k : ∀ i τ, ∃ ν < 256 ^ 64, ((sys T N r).D false i τ, (0 : ℕ)) = en (T := T) (N := N) r ν := fun i τ => by
    obtain ⟨w, e⟩ : ∃ w : Wd 64, (sys T N r).D false i τ = ((w.1.take 60, 0, 0) : Str × ℕ × ℕ) := ⟨_, rfl⟩
    refine ⟨Frame.val w.1, by have := val_lt w.1; rwa [wd_len] at this, ?_⟩
    have := le_val w.1
    rw [wd_len] at this
    rw [e, en, this]
  refine ⟨f.1, f.2.1, fun i (l : i ≤ 2) => ?_⟩
  interval_cases i
  exacts [f.2.2.1 ▸ k _ _, f.2.2.2.1 ▸ k _ _, f.2.2.2.2 ▸ k _ _]
/-- The closer and the programs, for one value of the constants. -/
theorem met : ∃ (G : Spec (sys T N r)) (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wd 48 → Wp G.W G.A (sys T N r).Rec)
    (q : (sys T N r).Rec → (sys T N r).Rec → Wp G.W G.A Unit) (cs : ∀ Ys, (prog r dv ft hrd p q Ys).Costs (2 ^ 101) (2 ^ 101)),
    (∀ τ y v, Θ.dec τ (Θ.key y) v = dc T N r D y) ∧ (∀ w, (p w).Within (G.Off (0 : ℕ)) (2 ^ 60)) ∧ (∀ g a, (q g a).Within (fun w => ∃ l, w = .other l) (2 ^ 100)) ∧
    (∀ x, G.full x ∧ G.need x = []) ∧ 1 - 1 / 2 ^ 8 ≤ (Y r dv ft hrd Θ p q cs).Pr (Spent D A.r A.note A.file) := by
  obtain ⟨Θ, ⟨hon, ⟨ex⟩⟩, cv, hdec, cl⟩ := native_types (B := K') (Z r dv ft) T.P.kp (dc T N r D) (b1 T Hd, b1 T Hd, eta T N r D) T.cs.1 T.p.hL
    (Nat.card_eq_fintype_card.symm.trans T.cι)
  have : Nonempty Θ.Sh := ⟨(⟨[], nofun, by simp⟩, ex)⟩
  choose! sh h1 h2 using fun g a (h : ∃ w, Ok T N r D hy w g a) => cl _ (passes r dv ft h.choose_spec (b1 T Hd) (b1 T Hd))
  let MG := fun w g => Made (S := sys T N r) true (hy w, nx D) 0 (fun l n => ((lp T N r D hy w).dg l, (2 * n + (1 : Fin 2) : ℕ))) (2 ^ (32 + 1 + 13)) g
  let MA := Made (S := sys T N r) false (hd0 N D) 0 (fun _ => en r) (256 ^ 64)
  let Xs : Set Θ.Sh := {x | ∃ w g a, MG w g ∧ MA a ∧ Ok T N r D hy w g a ∧ x = sh g a}
  have fin : Xs.Finite := ((Set.finite_iUnion (f := fun w => {g | MG w g}) fun w => Made.finite (S := sys T N r) true (hy w, nx D) 0 _ _).image2 sh
      (show {a | MA a}.Finite from Made.finite (S := sys T N r) false _ 0 _ _)).subset
    fun _ ⟨w, g, a, x, y, _, e⟩ => ⟨g, Set.mem_iUnion.2 ⟨w, x⟩, a, y, e.symm⟩
  obtain ⟨m, hs⟩ := Θ.shut (b1 T Hd, b1 T Hd, eta T N r D) (spec T N r) hon fin (by
    rintro _ ⟨w, g, a, -, -, ok, rfl⟩; exact ⟨h1 g a ⟨w, ok⟩, by rw [GroupPlan.bits_nil _ cv]; exact Nat.zero_le _⟩)
  let G := Θ.wide' (b1 T Hd, b1 T Hd, eta T N r D) (spec T N r) m
  let Θ' := Θ.closer' (b1 T Hd, b1 T Hd, eta T N r D) (spec T N r) m
  let Q := fun x (tb : G.W → Option G.A) => ∀ y z, Θ.At x y z → Θ'.seals.V9 (tb ∘ Θ'.call) y
  have : ∀ x, ∃ u : Wp G.W G.A Unit, u.Within (fun w => ∃ l, w = .other l) (2 ^ 100) ∧ (x ∈ Xs → u.val (fun _ => G.μ) (fun tb _ => ind (¬ Q x tb)) (fun _ => none) ≤ 1 / 2 ^ 10) := fun x => by
    by_cases c : x ∈ Xs
    exacts [Exists.imp (fun _ h => ⟨h.1, fun _ => h.2⟩) (hs x c (fun _ => none) fun _ => rfl), ⟨.done (), trivial, (absurd · c)⟩]
  choose qq q1 q2 using this
  let R := fun w (tb : G.calls.Tab) g => MG w g ∧ (lp T N r D hy w).Gives g ∧ G.Asked tb g
  choose p p1 p2 p3 using fun w => ((lp T N r D hy w).reach (.refl _) 1 _ m (fun _ => none) fun _ _ _ _ _ => rfl).run fun tb => (LoggedLedger.pick (R w tb)).getD (g0 T N r D)
  have cs : ∀ Ys, (prog r dv ft hrd p (fun g a => qq (sh g a)) Ys).Costs (2 ^ 101) (2 ^ 101) := fun Ys =>
    costs_mono _ (n := 2 ^ 60 + (8 + (5 + 2 ^ 100))) (m := 2 ^ 61 + (4 + 5)) (by norm_num) (by norm_num) (Pw.lift_costs (fun g n m a b => by
      refine ⟨_, _, 5 + 2 ^ 100, 5, Spec.ready_costs _, a, b, ?_⟩
      rintro (_ | x)
      · trivial
      exact Pw.lift_costs (n' := 2 ^ 100) (m' := 0) (fun a n m u v => costs_mono _ (n := 2 ^ 100 + 0) (m := 0 + 0) u v (Pw.lift_costs (fun _ _ _ _ _ => by trivial) _ _ _
        ((q1 _).costs (k := 0) (by rintro _ ⟨_, rfl⟩; rfl) (by simp)))) _ 5 5 (Wp.Within.costs (S := fun w => (G.flds w).length ≤ 1) (k := 1) (fun _ => id) (n := 5) le_rfl
          ⟨Nat.zero_le _, by omega, fun _ => ⟨le_rfl, by omega, fun _ => ⟨le_rfl, by omega, fun _ => ⟨le_rfl, by omega, fun _ => ⟨le_rfl, by omega, fun _ => trivial⟩⟩⟩⟩⟩))
      _ _ _ ((p1 _).costs (fun _ => And.left) (by norm_num)))
  refine ⟨G, Θ', p, fun g a => qq (sh g a), cs, hdec, fun w => (p1 w).mono (fun _ x _ _ _ _ e => absurd (x.2.2 _ _ _ _ 0 0 e) (by decide)) le_rfl, fun _ _ => q1 _,
    fun _ => ⟨trivial, rfl⟩, (Law.E_const _ _).ge.trans (Law.E_mono _ fun z => ?_)⟩
  refine le_of_le_of_eq ?_ (Pw.lift_real _ _).symm
  have a1 := p3 (V.Fk (z ())) (R (V.Fk (z ()))) fun tb _ (h : ∃ a, R (V.Fk (z ())) tb a) => by rw [LoggedLedger.pick, dif_pos h]; exact h.choose_spec
  refine le_trans ?_ (Wp.val_mono (k := fun tb g => (1 - 1 / 2 ^ 10) * ind (R (V.Fk (z ())) tb g) + 0) (p1 _) fun tb g x => ?_)
  · refine le_of_le_of_eq ?_ (Wp.val_affine (1 - 1 / 2 ^ 10) 0 (fun tb g => ind (R (V.Fk (z ())) tb g)) _ _).symm
    exact le_trans (by norm_num) (add_le_add (mul_le_mul_of_nonneg_left a1 (by norm_num)) le_rfl)
  by_cases h : R (V.Fk (z ())) tb g
  swap; · rw [ind_neg h, mul_zero, add_zero]; exact Wp.val_nonneg _ (fun _ _ => ind_nonneg _) _ _
  rw [ind_pos h, mul_one, add_zero]
  refine use_real _ _ _ _ _ (c0 := (0 : ℕ)) (fun _ => rfl) rfl ⟨trivial, rfl⟩ (fun _ _ => ind_nonneg _) (by norm_num)
    (Sup := fun c => ∃ ρ, c = (⟨(), trivial⟩, ((setup r dv ft hrd).opens z ⟨(), trivial⟩).choose, ρ))
    (fun f u => (Law.E_const _ _).ge.trans ((Law.E_mono _ fun ρ => u _ ⟨ρ, rfl⟩).trans_eq (Law.E_map _ _ _).symm))
    (fun _ _ _ _ => x.2 _ fun y => absurd (y.2.2 _ _ _ _ 0 0 rfl) (by decide)) g ?_
  rintro _ κ s ρ0 ρ1 a t ⟨ρ, rfl⟩ rt e f e0 e1 aa
  have ok : Ok T N r D hy (V.Fk (z ())) g a := ⟨h.2.1, ⟨f.1.1, f.1.2.1⟩, fine_real r dv ft hrd z ρ κ s ρ0 ρ1 a f e0 e1⟩
  refine Wp.local_ge (Q := Q (sh g a)) (fun tb tb' u => ?_) (q1 _) (q2 _ ⟨_, g, a, h.1, made r dv ft hrd f, ok, rfl⟩) ?_ fun t' e' v =>
    accepts r dv ft hrd Θ' p _ cs (V.Fk ∘ z) rt ok ((h.2.2.grow e).grow e') (aa.grow e') ((h2 g a ⟨_, ok⟩).elim (v _))
  · have : tb ∘ Θ'.call = tb' ∘ Θ'.call := funext fun w => u _ ⟨_, rfl⟩
    simp only [Q, this]
  · rintro _ ⟨l, rfl⟩
    exact (e.2 _ fun n => n l rfl).trans (x.2 _ fun y => y.2.1 l rfl)
end Used
end PaidTheft
