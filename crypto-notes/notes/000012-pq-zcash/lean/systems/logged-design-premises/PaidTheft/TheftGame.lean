import PaidTheft.ListedHash
import PaidTheft.SameRequest
import PaidTheft.LateRaid
import MergedToy.MergedParties
/-! The parties' two provers, the device, and what the last game outputs. -/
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
open MergedToy (sent sent_past)
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} (N : Env Hd V) (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
/-- The header of the group, of the parties' approval and of the device's. -/
noncomputable def hd0 : Hd × Wd 32 := (N.x0, V.par.tid D.x.f.sd)
variable (T) in
noncomputable def pc0 : Wd 112 := T.σ.pcw (V.par.Lk D.k (V.Fk D.z))
variable (T) in
structure Fits : Prop where
  x : N.x N.x0 = D.x
  w : N.w N.x0 = D.w
  h : N.h = hash V.H (pc0 T D).1 (w6 (six V D.x 0 D.w)).1 (V.par.tid D.x.f.sd).1
variable (T) in
noncomputable abbrev sys := (fkit T N r).sys
variable (T) in
noncomputable def b0 := bd T N r (hd0 N D)
variable (T) in
noncomputable def eta : (F T N r).Head := (F T N r).hd true (b0 T N r D).y (b0 T N r D).rt
noncomputable irreducible_def ba := (plays_app N r dv (hd0 N D) D.k D.z).choose
theorem ba_spec : (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (ba N r D dv ρ).τ i = (ba N r D dv ρ').τ i) ∧
    (∀ ρ ρ', (ba N r D dv ρ).col = (ba N r D dv ρ').col ∧ (ba N r D dv ρ).salt = (ba N r D dv ρ').salt ∧ (ba N r D dv ρ).path = (ba N r D dv ρ').path) ∧
    (∃ lv : Fin 1024 → Wd 64, ∀ ρ, (ba N r D dv ρ).y = ([], (pc0 T D).1, some 0) ∧ (ba N r D dv ρ).rt = (press T N r (hd0 N D) (pc0 T D)).device.root () k0 lv) ∧
    ∀ st nv, (∀ i ≤ 2, (st i).d = (std T Hd).w.D N.h false ((ba N r D dv fun i => (st i).ρ).τ i)) →
      (sys T N r).Check ⟨false, hd0 N D, st, nv⟩ (ba N r D dv fun i => (st i).ρ) := by
  rw [ba_def]; exact (plays_app N r dv (hd0 N D) D.k D.z).choose_spec
noncomputable def play : Bool → (ℕ → T.Cg) → (bytes (car T Hd)).Body
  | true => fun _ => b0 T N r D
  | false => ba N r D dv
variable (T) in
noncomputable def spec : Spec (sys T N r) := @Spec.std _ (inferInstanceAs (Fintype Bool)) (.plain _) Unit none
variable (T) in
noncomputable def lp : Lp (spec T N r) := ⟨true, hd0 N D, 0, fun l => (std T Hd).w.D N.h true ((b0 T N r D).τ l.length),
  fun l => good T l.length, rfl, ⟨(by decide : 6 ≤ 7), (by decide : 2 ≤ 8), fun i _ => (by unfold bL; split <;> decide : bL i ≤ 32)⟩,
  ⟨trivial, rfl, rfl⟩, fun l _ => good_half T _⟩
noncomputable def la : Lp (spec T N r) := ⟨false, hd0 N D, 0, fun l => (std T Hd).w.D N.h false (sent (C := bytes (car T Hd)) (ba N r D dv) l), fun _ _ => ¬ False,
  rfl, ⟨(by decide : 2 ≤ 7), (by decide : 2 ≤ 8), fun _ _ => Nat.zero_le _⟩, ⟨trivial, rfl, rfl⟩, fun l _ => by rw [Law.P_not, Law.P_false]; norm_num⟩
/-- What the seal's reader returns: the bodies of the two provers. -/
noncomputable def dc (y : Shown (sys T N r)) : Data (F T N r) :=
  (b0 T N r D, y.elim (fun z => z.2.elim (b1 T Hd) fun o => ba N r D dv fun i => (o.rc.st i).ρ) fun _ => b1 T Hd, eta T N r D)
variable (T) in
noncomputable def ent (g a : (sys T N r).Rec) (b b' : (sys T N r).Body) : Ent (F T N r) := .full (leafOcc g, b) (some (leafOcc a, b'))
variable (T) in
noncomputable def g0 : (sys T N r).Rec := ⟨true, hd0 N D, fun _ => ⟨default, 0, default, default⟩, 0⟩
variable {D} (A : Ask D)
noncomputable def job : Job V.par := ⟨A.r, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩
variable (T) in
noncomputable def out (g a : (sys T N r).Rec) (mo : Bool) : Out (F T N r) V.par :=
  ⟨mv 100 D.mint D.f (ent T N r g a (b1 T Hd) (b1 T Hd)) mo, [], D.named, D.claims, [], job A, fun _ => False, [], False⟩
variable (T) in
noncomputable def o0 : Out (F T N r) V.par := ⟨[], [], [], [], [], job A, fun _ => False, [], False⟩
variable {N} (ft : Fits T N D)
include ft in
theorem y0 : (b0 T N r D).y = ((w6 (six V D.x 0 D.w)).1, (pc0 T D).1, some 0) := by
  rw [b0, bd, hd0, ft.x, ft.w, pc0, D.rel.pc]
include ft in
theorem h77 (s) : N.h (77, s) = V.H s := (congrFun ft.h _).trans (hash77 ..)
noncomputable abbrev Z := reads N r dv (h77 ft)
include ft in
theorem port0 : port N.q0 (b0 T N r D).y.1 = q' D := by rw [y0 r ft]; exact port_w6 _ _
theorem passes {g a} (u : (lp T N r D).Gives g) (v : (la N r D dv).Gives a) (b b') :
    let y := (ent T N r g a b b').bare; (Z r dv ft).Passes (y.fill (dc N r D dv y)) := by
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨_, _, sa, _⟩ := a
  obtain ⟨⟨rfl, rfl, rfl⟩, -, u⟩ := u
  obtain ⟨⟨rfl, rfl, rfl⟩, -, v⟩ := v
  have pc : T.σ.pc (C := car T Hd) (b0 T N r D).y = V.par.Lk D.k (V.Fk D.z) := by rw [y0 r ft]; exact parse_eq _ _
  have py : Pays T N N.x0 (b0 T N r D).y (N.w N.x0) := by
    rw [Pays, port0 r ft, pc, ft.x, ft.w]
    exact ⟨(same D.rel (tie0 D)).rel D.rel, by have := D.rng.ins; rwa [D.xf], D.rng.nums⟩
  have c1 := check_grp T N r (hd := hd0 N D) (st := st) (nv := 0) py (fun i l => (u i l).1.trans (congrArg
    (fun n => (std T Hd).w.D N.h true ((b0 T N r D).τ n)) (past_len _ i))) (u 0 (Nat.zero_le _)).2
  obtain ⟨s1, -, ⟨_, s3⟩, s4⟩ := ba_spec N r D dv
  have c2 := s4 sa 0 fun i l => (v i l).1.trans (congrArg ((std T Hd).w.D N.h false) (sent_past (C := bytes (car T Hd)) s1 ⟨false, hd0 N D, sa, 0⟩ i))
  refine ⟨c1, ?_, fun a h => ?_⟩
  · show Tie (N.x N.x0).f 0 (port N.q0 (b0 T N r D).y.1)
    rw [port0 r ft, ft.x]; exact (same D.rel (tie0 D)).tie (tie0 D)
  obtain rfl := Option.some.inj h
  refine ⟨c2, pc.trans (Eq.symm ?_)⟩
  show T.σ.pc (C := car T Hd) (ba N r D dv fun i => (sa i).ρ).y = _
  rw [(s3 _).1]; exact parse_eq _ _
variable {rd : Wd 48 ≃ (Fin 3 → K)} (hrd : V.rd = rd)
/-- One key; its device is asked for the payment's own request. -/
noncomputable def setup : Setup (press T N r (hd0 N D) ⟨zero 112, zero_len _⟩) V Unit rd :=
  ⟨Z r dv ft, _, T.ord.choose_spec, dv.dj, (exQ T Hd V).choose_spec.1, by decide, ek, ek, hrd, dv.hP, dv.hF, rfl, rfl,
    fun _ _ _ a b => (nomatch a.symm.trans b), fun _ => ((), A.r), fun _ => k0, fun _ _ => True,
    fun _ _ _ => ⟨A.ok, congrArg V.par.tid (A.sd.trans (congrArg (·.sd) D.xf).symm)⟩⟩
noncomputable abbrev X := (setup r dv A ft hrd).world (Calls.fl _) 0 D.δ (g0 T N r D, eta T N r D) (b1 T Hd) (o0 T N r A) (fun _ => .done (o0 T N r A)) fun _ => trivial
variable {G : Spec (sys T N r)} (Θ : Closer K' K K ι (Fin 128) (Z r dv ft) G K) (p : Wp G.W G.A (Out (F T N r) V.par)) {n m : ℕ}
  (cs : ∀ Ys, (Pw.thenPress (P := (X r dv A ft hrd).Pv Ys) p ⟨(), trivial⟩).Costs n m)
noncomputable abbrev Y : Raid (X r dv A ft hrd) G := Closer.raid (X := X r dv A ft hrd) Θ (fun _ => .thenPress p ⟨(), trivial⟩) cs rfl
noncomputable abbrev gm := (Y r dv A ft hrd Θ p cs).world.game
variable (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc N r D dv y) {M} (off : p.Within (G.Off (0 : ℕ)) M)
  (sh : p.Outs fun o => ∃ g a mo, (mo = true → (lp T N r D).Gives g ∧ (la N r D dv).Gives a) ∧ o = out T N r A g a mo)
include hdec off sh
theorem gm_out (H) : let o := (gm r dv A ft hrd Θ p cs).out H
    (o.files = [] ∧ (∀ z ∈ o.lg, z.2 = A.r) ∧ ∃ key pc tp : Str, (key.length = 64 ∧ tp.length = 4096) ∧ ∀ z ∈ o.held, z.1.id = false ∧
      z.2.τ 0 = .first ([], pc, some (0 : Fin 1)) ((key, 0, 0), tp, 0, [])) ∧
    ((o.moves = [] ∧ o.claims = [] ∧ o.named = []) ∨ (o.claims = D.claims ∧ o.named = D.named) ∧ ∃ e mo, o.moves = mv 100 D.mint D.f e mo ∧
      (mo = true → ∃ g a, g.id = true ∧ a.id = false ∧ e = ent T N r g a (b0 T N r D) (ba N r D dv fun i => (a.st i).ρ))) := by
  obtain ⟨Ys, x, hs, u, v, w⟩ := (Y r dv A ft hrd Θ p cs).late_out (fun _ => rfl) rfl off sh H
  intro o
  rw [show o = _ from u]
  have a : (x.getD (o0 T N r A)).files = [] ∧ (x.getD (o0 T N r A)).lg = [] := by
    cases x with
    | none => exact ⟨rfl, rfl⟩
    | some y => obtain ⟨_, _, ⟨_, _, _, -, rfl⟩, rfl⟩ := v y rfl; exact ⟨rfl, rfl⟩
  refine ⟨⟨a.1, fun z c => ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.1 c with c | c
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 c; rfl
    · exact absurd (List.mem_filter.1 c).1 (List.eq_nil_iff_forall_not_mem.1 a.2 z)
  · rcases w with rfl | ⟨e, κ, lv, rfl⟩
    · exact ⟨zero 64, [], zero 4096, ⟨zero_len _, zero_len _⟩, nofun⟩
    refine ⟨_, _, _, ?_, fun z c => by obtain rfl := List.mem_singleton.1 (List.mem_filter.1 c).1; exact ⟨rfl, rfl⟩⟩
    exact ⟨by rw [List.length_append, wd_len]; exact congrArg (· + 32) κ.2, wd_len _⟩
  cases x with
  | none => exact .inl ⟨rfl, rfl, rfl⟩
  | some y =>
    clear a
    obtain ⟨tr, _, ⟨g, a, mo, gv, rfl⟩, rfl⟩ := v y rfl
    obtain ⟨t, x⟩ : ∃ t, ((Y r dv A ft hrd Θ p cs).vet tr (out T N r A g a mo)).moves = mv 100 D.mint D.f (Θ.seals.read (tr ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)))
        (mo && decide (Θ.seals.V9 (tr ∘ Θ.call) (ent T N r g a (b1 T Hd) (b1 T Hd)).bare) && t) :=
      ⟨_, by simp [Raid.vet, Seals.v9, out, mv, Blk.shown]; exact ⟨rfl, rfl⟩⟩
    refine .inr ⟨⟨rfl, rfl⟩, _, _, x, fun c => ?_⟩
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c).1
    exact ⟨g, a, (gv c1).1.1.1, (gv c1).2.1.1, Θ.read_eq hdec (of_decide_eq_true c2)⟩
theorem gm_ent {H b e} (c : b ∈ ((gm r dv A ft hrd Θ p cs).out H).sealed) (u : e ∈ b.ents) :
    ∃ g a, g.id = true ∧ a.id = false ∧ e = ent T N r g a (b0 T N r D) (ba N r D dv fun i => (a.st i).ρ) := by
  rcases (gm_out r dv A ft hrd Θ p cs hdec off sh H).2 with x | ⟨-, _, _, x, y⟩
  · rw [Out.sealed, x.1] at c; cases c
  · obtain ⟨t, rfl⟩ := mv_sealed x c u; exact y t
/-- Bodies read are those of the two provers. -/
theorem gm_bod {H} {z : (sys T N r).Rec × (sys T N r).Body} (c : z ∈ (((gm r dv A ft hrd Θ p cs).out H).sealed.flatMap (·.shown)).map fun z => (z.1.rc, z.2)) :
    z.2 = play N r D dv z.1.id fun i => (z.1.st i).ρ := by
  obtain ⟨y, c1, rfl⟩ := List.mem_map.1 c
  obtain ⟨b, c2, u1⟩ := List.mem_flatMap.1 c1
  obtain ⟨e, u, v⟩ := List.mem_flatMap.1 u1
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨⟩, ⟨⟩, rfl⟩ := gm_ent r dv A ft hrd Θ p cs hdec off sh c2 u
  rcases List.mem_pair.1 v with rfl | rfl <;> rfl
theorem gm_pick (H y g) : ((gm r dv A ft hrd Θ p cs).pick H y g).1.1.id = true ∧ ((gm r dv A ft hrd Θ p cs).pick H y g).1.2 = eta T N r D := by
  rw [Game.pick]; split_ifs with u
  swap; · exact ⟨rfl, rfl⟩
  obtain ⟨b, c, s | ⟨z, a, s, e1, e2⟩⟩ := u.choose_spec.2 <;> obtain ⟨g, _, i, -, e⟩ := gm_ent r dv A ft hrd Θ p cs hdec off sh c s
  · cases e
  cases (Ent.full.inj e).1
  have : u.choose.1.1.id = true := e1 ▸ i
  exact ⟨this, e2.trans (by rw [this]; rfl)⟩
end PaidTheft
