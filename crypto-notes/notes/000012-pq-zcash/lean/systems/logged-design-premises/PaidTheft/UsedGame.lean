import PaidTheft.WordHash
import PaidTheft.VictimLedger
import PaidTheft.UseRaid
import PaidTheft.TheftPremises
/-! The payment under the device's approval: group prover, reader, outputs, and why no safety event occurs. -/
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
namespace Used
open PayingToy (Victim)
open GroupKit (mv mv_sealed mv_ops q')
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {Hd : Type} {V : Side K} (N : Env Hd V) (r : NRow) {D : Led V} {ek} (dv : Dev T V ek) (A : Victim D) (hy : Wd 48 → Hd)
structure Fits : Prop where
  x : ∀ Y, N.x (hy Y) = D.x
  w : ∀ Y, N.w (hy Y) = A.w Y
  h : N.h = hash2 V.H
variable (D) in
noncomputable def nx : Wd 32 := V.par.tid D.x.f.sd
variable (D) in
noncomputable def outs : Str := (w6 (six V D.x 0 D.w)).1
variable (T D) in
noncomputable def pcY (Y : Wd 48) : Wd 112 := T.σ.pcw (V.par.Lk D.k Y)
variable (T D) in
noncomputable def eta : (F T N r).Head := head N r (outs D) (nx D)
variable (T D) in
noncomputable def lp (Y : Wd 48) : Lp (spec T N r) := ⟨true, (hy Y, nx D), 0, fun l => (std T Hd).w.D N.h true ((bd T N r (hy Y, nx D)).τ l.length),
  fun l => good T l.length, rfl, ⟨(by decide : 6 ≤ 7), (by decide : 2 ≤ 8), fun i _ => (by unfold bL; split <;> decide : bL i ≤ 32)⟩,
  ⟨trivial, rfl, rfl⟩, fun l _ => good_half T _⟩
variable (T D) in
/-- b passes for a and has the form of a device's body on the port pc. -/
def Fine (pc : Str) (a : (sys T N r).Rec) (b : (bytes (car T Hd)).Body) : Prop :=
  (sys T N r).Check a b ∧ b.y = ([], pc, some 0) ∧ ∃ κ : Wd 32, b.rt = ((κ.1 ++ (nx D).1, 0, 0), tops, 0, [])
variable (T D) in
noncomputable irreducible_def pickB (pc : Str) (a : (sys T N r).Rec) : (bytes (car T Hd)).Body := @epsilon _ ⟨b1 T Hd⟩ (Fine T N r D pc a)
variable (T D) in
/-- What the seal's reader returns: the group's body, and any fine body of the approval. -/
noncomputable def dc (y : Shown (sys T N r)) : Data (F T N r) := y.elim (fun z => (bd T N r z.1.rc.hd,
  z.2.elim (b1 T Hd) (fun o => pickB T N r D (bd T N r z.1.rc.hd).y.2.1 o.rc), eta T N r D)) fun _ => (b1 T Hd, b1 T Hd, eta T N r D)
variable (T D) in
def Ok (Y : Wd 48) (g a : (sys T N r).Rec) : Prop := (lp T N r D hy Y).Gives g ∧ (a.id = false ∧ a.hd = hd0 N D) ∧ ∃ b, Fine T N r D (pcY T D Y).1 a b
noncomputable def job : Job V.par := ⟨A.r, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩
variable (T) in
noncomputable def out (Y : Wd 48) (g a : (sys T N r).Rec) (mo : Bool) : Out (F T N r) V.par :=
  ⟨mv 100 D.mint D.f (ent T N r g a (b1 T Hd) (b1 T Hd)) mo, [], [A.note], D.claims, [A.file Y], job A, fun _ => False, [], False⟩
variable (T) in
noncomputable def o0 : Out (F T N r) V.par := ⟨[], [], [], [], [], job A, fun _ => False, [], False⟩
variable {N A hy} (ft : Fits N A hy)
include ft in
theorem yY (Y) : (bd T N r (hy Y, nx D)).y = (outs D, (pcY T D Y).1, some 0) := by
  rw [bd, ft.x, ft.w, A.six, (A.seat Y).1, (A.seat Y).2]; rfl
include ft in
theorem h77 (s) : N.h (77, s) = V.H s := (congrFun ft.h _).trans (hash2_77 ..)
noncomputable abbrev Z := reads N r dv (h77 ft)
theorem fine_pick {pc a} (h : ∃ b, Fine T N r D pc a b) : Fine T N r D pc a (pickB T N r D pc a) := by rw [pickB_def]; exact epsilon_spec h
theorem passes {Y g a} (h : Ok T N r D hy Y g a) (b b') : let y := (ent T N r g a b b').bare; (Z r dv ft).Passes (y.fill (dc T N r D y)) := by
  obtain ⟨_, _, st, _⟩ := g
  obtain ⟨⟨⟨rfl, rfl, rfl⟩, -, u⟩, -, v⟩ := h
  have po : port N.q0 (bd T N r (hy Y, nx D)).y.1 = q' D := by rw [yY r ft]; exact port_w6 _ _
  have pc : T.σ.pc (C := car T Hd) (bd T N r (hy Y, nx D)).y = V.par.Lk D.k Y := by rw [yY r ft]; exact parse_eq _ _
  have py : Pays T N (hy Y) (bd T N r (hy Y, nx D)).y (N.w (hy Y)) := by
    rw [Pays, po, pc, ft.x, ft.w]
    exact ⟨(same D.rel (tie0 D)).rel (A.rel Y), by have := (A.rng Y).ins; rwa [D.xf], (A.rng Y).nums⟩
  have c1 := check_grp T N r (hd := (hy Y, nx D)) (st := st) (nv := 0) py (fun i l => (u i l).1.trans (congrArg
    (fun n => (std T Hd).w.D N.h true ((bd T N r (hy Y, nx D)).τ n)) (past_len _ i))) (u 0 (Nat.zero_le _)).2
  have c2 : Fine T N r D (bd T N r (hy Y, nx D)).y.2.1 a (pickB T N r D (bd T N r (hy Y, nx D)).y.2.1 a) := fine_pick r (by rwa [yY r ft])
  refine ⟨c1, ?_, fun a h => ?_⟩
  · show Tie (N.x (hy Y)).f 0 (port N.q0 (bd T N r (hy Y, nx D)).y.1)
    rw [po, ft.x]; exact (same D.rel (tie0 D)).tie (tie0 D)
  obtain rfl := Option.some.inj h
  exact ⟨c2.1, congrArg (parse T.σ.pcw) (congrArg (·.2.1) c2.2.1).symm⟩
variable {rd : Wd 48 ≃ (Fin 3 → K)} (hrd : V.rd = rd)
/-- One key; its device is asked for the payment's request, on the payment's blind. -/
noncomputable def setup : Setup (press T N r (hd0 N D) ⟨zero 112, zero_len _⟩) V Unit rd :=
  ⟨Z r dv ft, _, T.ord.choose_spec, dv.dj, (exQ T Hd V).choose_spec.1, by decide, ek, ek, hrd, dv.hP, dv.hF, rfl, rfl,
    fun _ _ _ a b => (nomatch a.symm.trans b), fun _ => ((), A.r), fun _ => D.k, fun _ _ => True,
    fun _ _ _ => ⟨A.ok, congrArg V.par.tid (A.sd.trans (congrArg (·.sd) D.xf).symm)⟩⟩
noncomputable abbrev X := (setup r dv ft hrd).world (Calls.fl _) 0 D.δ (g0 T N r D, eta T N r D) (b1 T Hd) (o0 T N r A) (fun _ => .done (o0 T N r A)) fun _ => trivial
variable (A) in
/-- What outputs look like: if the block of the payment is marked, the request is in the log under the one honest word. -/
def Shape (Y : Wd 48) (o : Out (F T N r) V.par) : Prop := ((∀ z ∈ o.lg, z.2 = A.r) ∧ ∀ y, o.Hon y → y = Y) ∧
  ((o.moves = [] ∧ o.claims = [] ∧ o.named = [] ∧ o.files = []) ∨ (o.claims = D.claims ∧ o.named = [A.note] ∧ o.files = [A.file Y]) ∧
    ∃ e mo, o.moves = mv 100 D.mint D.f e mo ∧ (mo = true → (Y, A.r) ∈ o.lg))
section
variable {Gb : Type} (tb : Table (sys T N r).Qry (sys T N r).Ans Gb) {Y : Wd 48} {o : Out (F T N r) V.par} (s : Shape r A Y o)
noncomputable def vw (o : Out (F T N r) V.par) : View V.par := let c := trail D.δ ((Z r dv ft).ops tb o)
  ⟨c.1.len, c.2.1.map fun z => (z.1, fun _ => q' D), c.2.2, o.lg, o.claims ++ o.named, o.files⟩
include s
theorem vw_cases : (vw r dv ft tb o = ⟨0, [], [], o.lg, [], []⟩ ∧ o.claims = []) ∨ o.claims = D.claims ∧
    (vw r dv ft tb o = ⟨101, [], minted 0 D.mint, o.lg, D.claims ++ [A.note], [A.file Y]⟩ ∨ ((trail D.δ ((Z r dv ft).ops tb o)).2.1 = [(⟨101, D.f⟩, D.x)] ∧ (Y, A.r) ∈ o.lg) ∧
    vw r dv ft tb o = ⟨102, [(⟨101, D.f⟩, fun _ => q' D)], minted 0 D.mint, o.lg, D.claims ++ [A.note], [A.file Y]⟩) := by
  obtain ⟨-, ⟨x, a2, a3, a4⟩ | ⟨⟨a2, a3, a4⟩, e, mo, x, y⟩⟩ := s
  · refine .inl ⟨?_, a2⟩
    rw [vw, Reads.ops, x, a2, a3, a4]; rfl
  let C := fun b xs => decide ((Z r dv ft).Covers tb b xs)
  have t := D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [e], mo⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩)
  rw [← mv_ops x C] at t
  change ((trail D.δ ((Z r dv ft).ops tb o)).1.len, (trail D.δ ((Z r dv ft).ops tb o)).2) = _ at t
  refine .inr ⟨a2, ?_⟩
  split_ifs at t with c <;> rw [vw, (Prod.mk.inj t).1, (Prod.mk.inj t).2, a2, a3, a4]
  exacts [.inr ⟨⟨rfl, y (of_decide_eq_true c).1⟩, rfl⟩, .inl rfl]
theorem vw_short : NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (vw r dv ft tb o).short) := by
  obtain ⟨a, b, c⟩ := same D.rel (tie0 D)
  have l := s.1.1
  rcases vw_cases r dv ft tb s with ⟨e, -⟩ | ⟨-, e | ⟨-, e⟩⟩ <;> rw [e]
  · refine nc_sub (A.short0 Y _ l) fun c u => V.fm.mem_only.2 ((V.fm.mem_only.1 u).imp_left fun u => ?_)
    simp only [View.short, List.flatMap_nil, List.map_nil, List.nil_append, List.append_nil, List.mem_append] at u ⊢
    exact .inl (.inr u)
  · exact A.short0 Y _ l
  · refine Eq.subst (motive := fun l => NoColl _ (V.fm.only l)) ?_ (A.short1 Y _ l)
    simp only [View.short, List.flatMap_singleton, tieCalls, b, c, (a 0 two_pos).1, (a 0 two_pos).2, (a 1 one_lt_two).1, (a 1 one_lt_two).2]
theorem vw_safe (tr : Tr (vw r dv ft tb o).ch) (rg : (vw r dv ft tb o).Rng V.fm) :
    ¬ (((vw r dv ft tb o).Sup o.claims ∨ (vw r dv ft tb o).Dbl ∨ (vw r dv ft tb o).Dev) ∨ (vw r dv ft tb o).Thf o.Hon) := fun w => by
  obtain ⟨va, st⟩ := trail_ok D.δ ((Z r dv ft).ops tb o)
  have va : Valid (vw r dv ft tb o).len (vw r dv ft tb o).ch (vw r dv ft tb o).ms := by
    rw [show (vw r dv ft tb o).ch = _ from List.map_map]
    exact va
  have l := s.1.1
  have lo : ∀ z ∈ o.lg, z.2.Ok := fun z u => l z u ▸ A.ok
  have ms : (trail D.δ ((Z r dv ft).ops tb o)).2.2 = (vw r dv ft tb o).ms := rfl
  rcases vw_cases r dv ft tb s with ⟨e, cl⟩ | ⟨cl, e | ⟨⟨c, lg⟩, e⟩⟩ <;> rw [e, cl] at w <;> rw [e] at va tr rg ms
  · simp [View.Sup, View.Dbl, Par.Dbl, View.Dev, View.Thf, View.ch, pool] at w
  · obtain ⟨x1, x2, x3, -⟩ := Fm.four (ws := []) ⟨va, tr, nofun, lo⟩ rg .nil (A.wide0 Y _ l) (A.short0 Y _ l) (List.Subset.refl _) (List.Subset.refl _)
    rcases w with (w | w | w) | ⟨_, -, _, -, -, _, m, -⟩
    exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, nomatch m]
  have sx := st (⟨101, D.f⟩, D.x) (by rw [c]; exact .head _)
  rw [c, ms] at sx
  obtain ⟨x1, x2, x3, x4⟩ := Fm.four (V := ⟨102, [(⟨101, D.f⟩, fun _ => D.q)], minted 0 D.mint, o.lg, D.claims ++ [A.note], [A.file Y]⟩)
    (ws := [fun _ => (V.par.Lk D.k Y, A.w Y)]) ⟨va, tr, List.forall_mem_singleton.2 fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact D.tie, lo⟩ ⟨rg.forms, rg.log, rg.named, rg.files⟩ (.cons (fun g l => by
      obtain rfl : g = 0 := by rw [one'] at l; omega
      exact ⟨(show D.x = _ from sx) ▸ A.rel Y, A.rng Y⟩) .nil) (A.wide1 Y _ l) (A.short1 Y _ l) (List.Subset.refl _) (List.Subset.refl _)
  rcases w with (w | w | w) | w
  exacts [x1 _ (List.subset_append_left _ _) w, x2 w, x3 w, by
    obtain ⟨z, u, -, -, -, y, -, hon, -, no⟩ := x4 _ w
    obtain rfl := List.mem_singleton.1 u
    exact no A.r (s.1.2 y hon ▸ lg) (congrArg V.par.tid A.sd)]
end
end Used
end PaidTheft
