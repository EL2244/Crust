import Join.ToyGame
import Premises.HeldReads
/-! A toy game with a key bit under every first digest that the cut forgets and the party draws by a coin.
The spend is mined under a node and as a full item. Toy sizes, no digits; slices read the key off the node's header. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys WitnessLedger WitnessLedger.Par
theorem Game.seen_of_read {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (Γ : Game is P) {H} (rd : Γ.M.Read H) :
    ∀ z ∈ Γ.ledgerGame.use.sel H, ∀ η ∈ z.2, Γ.Seen H z.1 η := fun z hz η m => by
  rcases List.mem_append.mp hz with h | h <;> obtain ⟨⟨i, g⟩, hi, rfl⟩ := List.mem_map.mp h <;> cases m
  obtain ⟨a, lt⟩ := Γ.ledgerGame.mem_idx.mp hi
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp a
  have f := Γ.found rd hy lt
  show Γ.Seen H (Γ.pick H y.1 g).1.1 (Γ.pick H y.1 g).1.2
  rw [Game.pick, dif_pos f]; exact f.choose_spec.2
/-- If no finder ever wins, the work factors hold. -/
theorem hyp_of_none {S : Sys} {B : Heads S} {M : Main S} (U : Use B M) (n1 : ∀ ω tp a, ¬ B.DevWin M ω tp a) (n2 : ∀ ω tp a, ¬ M.ColWin ω tp a)
    (n3 : ∀ k ω, ¬ U.HeadWin k ω) (n4 : ∀ ω tp, ¬ U.Solved ω tp) {Q T : ℕ} {N W : ℝ} (hQ : ∀ H, M.t.nq H ≤ Q) (QT : Q ≤ T)
    (hT : ∀ s, #(M.flds s) ≤ T) (hN : ∀ H, #(M.Need H) ≤ N) (Z0 : 0 < N * S.wb) (W0 : 0 < W) : U.Hyp Q T N W fun _ => W := by
  refine ⟨hQ, QT, hT, hN, Z0, W0, fun _ => W0, fun _ => ?_, ?_, fun _ => ?_, ?_⟩
  · simp only [ind_neg (n1 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU]
  · simp only [ind_neg (n2 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU]
  · exact (Law.P_mono _ (n3 _)).trans ((Law.P_false _).trans_le (mul_nonneg (by positivity) (add_nonneg zero_le_one (Law.E_nonneg _
      fun _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (Main.rc_nonneg _ _)))))
  · rw [show Space.Ev U.Solved = ∅ from Set.eq_empty_of_forall_notMem fun _ h => h.exists.elim fun _ => n4 _ _, MeasureTheory.measure_empty]
    exact zero_le
namespace ToyFree
open WitnessLedger.Toy WitnessLedger.Toy.Tm
variable (K Lk : Type) [Field K] [Fintype K] [Fintype Lk] [Inhabited Lk]
noncomputable def w0 := (wits 0 (by decide)).choose
noncomputable def w1 := (wits 1 (by decide)).choose
/-- Types: some true a group, some false an approval, none the node. -/
noncomputable abbrev car : Car where
  Ty := Option Bool
  Hd := P.Stmt × ℕ × ℕ × Lk
  Sl := Unit
  Port := Bool × (ℕ × ℕ) × Option Unit
  Msg := Unit
  Cl := K
  Sym := K
  Salt := Unit
  Chal := K × K
  NV := K → Prop
  Wit := P.Wit
  Str := Tm
  Hash := Tm
  Root := Bool × Tm
  Dig := Tm
  Link := Lk
  K := K
  Word := K
  inhSym := ⟨0⟩
  inhChal := ⟨0⟩
  inhWord := ⟨0⟩
variable {K Lk}
noncomputable def bodyk (κ : Bool) (y : (car K Lk).Port) (x : K) : (car K Lk).Body :=
  ⟨y, (κ, z (Fintype.equivFin K x)), fun _ => (), fun _ => x, fun _ => (), fun _ => []⟩
noncomputable abbrev body := bodyk (K := K) (Lk := Lk) false
/-- The cut forgets the first word of a pair. -/
def cutk : Tm → Tm
  | c _ t => t
  | t => t
def D : (car K Lk).T → Tm
  | .first y r => c (z y.1.toNat) (c (c (z y.2.1.1) (z y.2.1.2)) r.2)
  | .next _ _ => z 0
def pts (o : Bool) := r.ports (90 + ·) 6 o.toNat
def Rl (id : Option Bool) (hd : (car K Lk).Hd) (y : (car K Lk).Port) (w : P.Wit) : Prop :=
  if id = some true then Rel hd.1 hd.2.2.1 (pts y.1) y.2.1 w ∧ w.Rng hd.1.f else Appr (P := P) y.2.1
noncomputable def dec (x : K) : P.Wit := if x = 0 then w0 else w1
def Vf (p : (car K Lk).Pre) (nv : Unit → K → Prop) : Prop := p.τ.port.2.2 = p.id.map (fun _ => ()) ∧
  if p.id ≠ none then Rl p.id p.hd p.τ.port (dec (p.f 0)) else ∃ e, p.past.head? = some e ∧ p.cl = e.ρ.1 * p.f 0 * e.ρ.2 ∧ nv () (p.f 0)
def Chk (r : (car K Lk).Rec) (y : (car K Lk).Port) (x : K) : Prop :=
  (∀ i ≤ 1, (r.st i).d = D ((body (Lk := Lk) y x).τ i)) ∧ Vf (r.pre ((body y x).τ 1) (fun _ => x) 1) r.nv
abbrev y0 : Bool × (ℕ × ℕ) × Option Unit := (false, (0, 14), some ())
abbrev y1 : Bool × (ℕ × ℕ) × Option Unit := (true, (1, 10), some ())
variable (K Lk)
noncomputable abbrev sys (W : ℝ) : Sys where
  toCar := car K Lk
  leaf id := id ≠ none
  last _ := 1
  ℓ _ := 1
  t _ := 1
  io _ := 0
  v _ := 1
  e _ := 0
  depth _ := 0
  slots _ := {()}
  pick _ _ := ()
  types _ _ _ := [some true, some false]
  allowed _ _ := True
  rule _ _ _ R := ∀ r ∈ R, r.id ≠ none
  nm hd _ := hd.2.2.2
  b _ _ := 0
  law _ _ := Law.uniform _
  pos _ _ := {0}
  V p nv _ := Vf p nv
  Nat _ _ _ R _ Ω := ∀ r ∈ R, Chk r y0 Ω
  h := id
  encLeaf _ x := z (Fintype.equivFin K x.2)
  encNode _ _ x := c x.1 x.2
  cap _ rt _ := rt.2
  D _ _ := D
  ε _ _ := 0
  B _ _ _ _ := False
  Rel := Rl
  Dec _ _ _ _ _ ps := dec (ps.head?.elim 0 (·.2))
  rp _ _ _ := ⟨0, 0, 1, 1, 1, 6, 6, 6, 0, 0, 0⟩
  pt _ _ _ ρ := (fun _ => ρ.1, fun _ => ρ.2)
  rest _ _ _ _ := 0
  side _ _ _ _ := 0
  mat _ _ _ Ω _ := Ω
  emb _ _ _ m := m (0, 0)
  ev cl _ := cl
  Ω p _ _ := p.f 0
  slice _ hd _ _ _ := bodyk (hd.2.2.1 = 1) y0
  φ _ _ _ _ _ _ := True
  α _ _ _ := 1
  wn _ _ _ := 2
  wb := 2
  W := W
  W' := W
variable {K Lk} {W : ℝ}
theorem check_of {r y x κ} (h : Chk r y x) : (sys K Lk W).Check r (bodyk κ y x) := ⟨fun i hi => (h.1 i hi).trans (by cases i <;> rfl), fun _ _ => ⟨rfl, rfl⟩, h.2⟩
theorem ok (h2 : (2 : K) = 0) (W0 : 0 < W) : (sys K Lk W).OK :=
  have t := TapeTheorems.CompiledLine.Toy.ok (Lk := Lk) h2 W0
  { leaf_inj _ a b e := Prod.ext rfl ((Fintype.equivFin K).injective (Fin.ext (Tm.z.inj e)))
    node_inj _ _ _ _ e := Prod.ext (Tm.c.inj e).1 (Tm.c.inj e).2
    two _ := one_pos
    pos_ne _ _ := singleton_nonempty _
    pos_sub _ _ := by simp
    pos_card _ _ := le_rfl
    V_local r b f f' h := by simp only [Accepts, Vf, Rec.pre, h 0 (mem_singleton_self _)]; exact id
    B_small _ _ _ := (Law.P_false _).le
    ε0 _ _ := le_rfl
    ev _ := one_pos
    L r b f c l _ _ _ ps _ len cl := by
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
      obtain ⟨h1, nv, ρ, h2, h3⟩ := not_not.mp fun n => List.countP_eq_zero.mp (Nat.le_zero.mp cl) x List.mem_cons_self
        (decide_eq_true n)
      exact (congrArg (fun u => Rl r.id r.hd b.y (dec u)) (h1.trans (congrArg f (mem_singleton.mp h3)))).mpr ((if_pos l).mp h2.2)
    cov _ A _ := t.cov true A rfl
    io _ := one_pos
    side _ _ _ _ := ⟨0, by simp⟩
    pt _ _ _ p p' q _ := t.pt false (0, default) () p p' q (by simp)
    shape _ _ _ := rfl
    N r b f c R nl _ _ acc nv _ := by
      obtain ⟨_, ⟨⟩, h1, h2⟩ := (if_neg nl).mp acc.2
      exact ⟨⟨fun j x hx => check_of ((congrFun nv _).mp h2 x (List.mem_of_getElem? hx)), trivial⟩,
        h1.trans (by simp [Sys.eval, FiniteLaws.Par.bil, Rec.pre])⟩
    rp _ _ _ := ⟨(t.rp true (0, default) ()).1, fun _ _ => by norm_num [RP.α, RP.β]⟩
    wn1 _ _ _ := one_le_two
    wb _ _ _ _ := by simp only [Sys.wh, Sys.w]; split_ifs <;> norm_num
    W0 := W0
    W0' := W0 }
theorem weights : (sys K Lk W).Weights 0 := ⟨fun _ _ _ => le_rfl, fun _ _ _ => by norm_num, fun _ _ _ R h =>
  (List.sum_eq_zero (List.forall_mem_map.mpr fun r hr => by simp [Sys.w, h r hr])).le⟩
variable (K Lk W)
noncomputable abbrev fm : Fmt (sys K Lk W) where
  Cut := Tm; Kd := Unit; Out := Bool; Inn := ℕ × ℕ; Key := Bool; Core := Tm; Rw := Tm; Text := Unit; Mw := Unit; Nu := Unit
  cls _ := ()
  cut _ := cutk
  nd _ _ _ x := c x.1.1 x.1.2
  nd_inj _ _ _ _ _ e := Prod.ext (Prod.ext (Tm.c.inj e).1 (Tm.c.inj e).2) rfl
  pt := id
  pt_inj _ _ := id
  rt r := (r.1, r.2, 0, [])
  rt_inj _ _ e := Prod.ext (Prod.mk.inj e).1 (Prod.mk.inj (Prod.mk.inj e).2).1
  msg _ := ((), 0, [])
  msg_inj _ _ _ := rfl
  f0 _ _ := True
  fR _ _ := True
  fM _ _ _ := True
  R _ x := c (c (z x.1.1) (z x.1.2)) x.2
  Rc _ _ := []
  R_bd _ := bd_inj _ _ fun _ _ _ _ e => by simpa [Prod.ext_iff] using e
  Mh _ _ := id
  Mc _ _ _ := []
  M_bd _ _ := bd_inj _ _ fun _ _ _ _ => id
  e0 _ _ x := c (z x.1.toNat) (c (z x.2.1.toNat) x.2.2)
  e0_inj := by rintro - - ⟨_ | _, _ | _, _⟩ ⟨_ | _, _ | _, _⟩ <;> simp
  e1 _ _ _ := z 0
  e1_inj _ _ _ _ _ _ _ := rfl
  dig _ _ d := (d, 0, 0)
theorem is : (fm K Lk W).Is := fun x b ck i _ => by
  cases i
  · refine ⟨⟨ck.2.2.1.trans ?_, trivial, rfl⟩, trivial⟩
    simp only [grp, Rec.pre]; cases x.id <;> simp
  · exact ⟨trivial, rfl⟩
noncomputable abbrev reads : Reads ((fm K Lk W).heads (is K Lk W)) P where
  enc := hh
  G := G
  enc_inj _ _ _ _ e := hh_inj e
  h_eq _ _ := rfl
  stm hd := hd.1
  no hd _ := hd.2.2.1
  port := pts
  pc y := y.2.1
  wit := id
  w0 := w0
  typed id _ _ := id = some true
  rows id hd _ _ _ _ _ _ _ _ ty e _ h := by
    obtain ⟨a, b⟩ := (if_pos ty).mp h
    rw [e] at b; exact ⟨a, b.ins, b.nums⟩
  appr id := id = some false
  msg hd := hd.2.1
  appr_leaf _ h := by simp [h]
  arows _ _ _ _ ty h := (if_neg (by simp [ty])).mp h
  phi _ _ _ _ _ _ _ _ := rfl
abbrev An := Lk × K × K
variable {K Lk}
def x0 : P.Stmt := stmt V.ch V.ms f
noncomputable def mk (id : Option Bool) (g : ℕ) (l : Lk) (y : (car K Lk).Port) (x : K) (nv : K → Prop) (a : An K Lk × An K Lk) :
    (car K Lk).Rec := ⟨id, (x0, P.tid x0.f.sd, g, l), fun i => if i = 1 then ⟨z 0, a.1.2.1 * x * a.1.2.2, a.2.1, a.2.2⟩
      else ⟨D ((body (Lk := Lk) y x).τ 0), 0, a.1.1, a.1.2⟩, fun _ => nv⟩
noncomputable def r0 (b : Bool) := mk (K := K) (Lk := Lk) (some b) 0 default y0 0 fun _ => True
noncomputable def r1 (b : Bool) := mk (K := K) (Lk := Lk) (some b) 1 default y1 1 fun _ => True
noncomputable def rN (κ : Bool) (a b) (n : An K Lk) := mk none κ.toNat n.1 default (0 : K) fun Ω => ∀ r ∈ [r0 (K := K) (Lk := Lk) true a, r0 false b], Chk r y0 Ω
def oL (r : (car K Lk).Rec) : (car K Lk).Occ := .mk r (fun _ => some 0) fun _ j => j.elim0
def oN (n r a : (car K Lk).Rec) : (car K Lk).Occ := .mk n (fun _ => some 2) fun _ => ![oL r, oL a]
noncomputable def blk (κ : Bool) (a b d e : An K Lk × An K Lk) (n : An K Lk) (u : An K Lk × An K Lk) : Blk (fm K Lk W) P := ⟨[f], [], [.top (oN (rN κ a b n u) (r0 true a) (r0 false b), bodyk κ default 0),
  .head (r0 true a) ((fm K Lk W).hd (some true) y0 (bodyk (K := K) (Lk := Lk) κ y0 0).rt),
  .full (oL (r1 true d), bodyk κ y1 1) (some (oL (r1 false e), bodyk κ y1 1))], true⟩
noncomputable def out (B : Blk (fm K Lk W) P) : Out (fm K Lk W) P :=
  ⟨some ⟨[], mint, [], true⟩ :: (List.replicate 7 (some ⟨[], [], [], true⟩) ++ [some B]), V.lg, [o0], [], [φ],
    ⟨{r with n := 0}, 0, 0, [], [], [], 0, 0, 0⟩, fun _ => False, [], False⟩
variable (K Lk) in
abbrev Pg := Prog (car K Lk).Qry (Option (K × K)) (An K Lk) Unit (Out (fm K Lk W) P)
variable {W} in
noncomputable def prove (m : An K Lk × An K Lk → (car K Lk).Rec) (k : An K Lk × An K Lk → Pg K Lk W) : Pg K Lk W :=
  .ask ((m ((default, 0), default, 0)).q 0, none) fun a => .ask ((m (a.2, a.2)).q 1, none) fun a' => k (a.2, a'.2)
variable (K Lk)
noncomputable def prog (κ : Bool) : Pg K Lk W := prove (r0 true) fun a => prove (r0 false) fun b => prove (r1 true) fun d => prove (r1 false) fun e =>
  .ask (.name [(sys K Lk W).key (r0 true a), (sys K Lk W).key (r0 false b)], none) fun n => prove (rN κ a b n.2) fun u =>
    .done (out W (blk W κ a b d e n.2 u))
theorem asks (κ) : (prog K Lk W κ).Asks (fun q => q.2 = none ∧ #{k | (sys K Lk W).Field k q.1} ≤ 2) 11 := by
  have s : ∀ id i x d cl, #{k | (sys K Lk W).Field k (.step id i x d cl)} ≤ 2 := fun _ _ x _ _ =>
    (card_le_one.mpr fun a ha b hb => by
      have a := (mem_filter.mp ha).2; have b := (mem_filter.mp hb).2
      cases x; exacts [a.2.elim fun _ a => b.2.elim fun _ b => a.2.symm.trans b.2, a.symm.trans b]).trans one_le_two
  have n : ∀ a b, #{k | (sys K Lk W).Field k (.name [a, b])} ≤ 2 := fun a b =>
    (card_le_card (t := {a.1, b.1}) fun k => by simp [Sys.Field]).trans card_le_two
  simp only [prog, prove, Prog.Asks, Rec.q, s, n]; simp
theorem shape (κ) : (prog K Lk W κ).Ends fun o => ∃ a b d e n u, o = out W (blk W κ a b d e n u) := by
  simp only [prog, prove, Prog.Ends]
  exact fun _ _ _ _ _ _ _ _ _ _ _ => ⟨_, _, _, _, _, _, rfl⟩
variable {K Lk W}
theorem chain {L id g l y x nv a} (h0 : (((mk id g l y x nv a).q 0, none), a.1) ∈ L) (h1 : (((mk id g l y x nv a).q 1, none), a.2) ∈ L) :
    (sys K Lk W).Chain L (mk id g l y x nv a) := ⟨fun i hi => if_neg (ne_of_gt hi), fun i hi => by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl; exacts [⟨_, h0⟩, ⟨_, h1⟩]⟩
theorem accL {L r} (h : (sys K Lk W).Chain L r) (l : r.id ≠ none) : Acc (S := sys K Lk W) L (oL r) :=
  ⟨⟨h, trivial, fun _ => ⟨rfl, fun _ _ h => ⟨rfl, (Option.some.inj h).symm⟩⟩, fun _ _ _ => ⟨mem_singleton_self _, fun n => absurd l n⟩⟩,
    fun _ j => j.elim0⟩
theorem good (κ) : (prog K Lk W κ).Sure (fun L o => ∃ a b d e n u, o = out W (blk W κ a b d e n u) ∧
    ∀ y ∈ (blk W κ a b d e n u).shown, Acc (S := sys K Lk W) (L.map fun e => ((e.1, none), e.2)) y.1) [] := by
  intro a a' b b' d d' e e' n u u'
  refine ⟨_, _, _, _, _, _, rfl, List.forall_mem_cons.mpr ⟨⟨⟨chain ?_ ?_, trivial, fun l => absurd rfl l, ?_⟩, fun _ =>
    Fin.forall_fin_two.mpr ⟨accL (chain ?_ ?_) nofun, accL (chain ?_ ?_) nofun⟩⟩, List.forall_mem_cons.mpr ⟨accL (chain ?_ ?_) nofun,
    List.forall_mem_singleton.mpr (accL (chain ?_ ?_) nofun)⟩⟩⟩
  case refine_3 =>
    rintro _ _ ⟨⟩
    exact ⟨mem_singleton_self _, fun _ => ⟨rfl, ⟨none, n.2, .tail _ (.tail _ (.head _))⟩, rfl,
      List.forall_mem_cons.mpr ⟨nofun, List.forall_mem_singleton.mpr nofun⟩⟩⟩
  exacts [.tail _ (.head _),
    .head _,
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    .tail _ (.tail _ (.tail _ (.tail _ (.head _)))),
    .tail _ (.tail _ (.tail _ (.head _)))]
variable (K Lk W)
theorem lgs (B : Blk (fm K Lk W) P) : ∀ z ∈ (out W B).lg, z.2.Ok := clean.approved
variable {K Lk W}
/-- All that is used of the program. -/
structure Fine (κ : Bool) (p : Pg K Lk W) : Prop where
  asks : p.Asks (fun q => q.2 = none ∧ #{k | (sys K Lk W).Field k q.1} ≤ 2) 11
  shape : p.Ends fun o => ∃ a b d e n u, o = out W (blk W κ a b d e n u)
  good : p.Sure (fun L o => ∃ a b d e n u, o = out W (blk W κ a b d e n u) ∧
    ∀ y ∈ (blk W κ a b d e n u).shown, Acc (S := sys K Lk W) (L.map fun e => ((e.1, none), e.2)) y.1) []
theorem fine (κ) : Fine κ (prog K Lk W κ) := ⟨asks K Lk W κ, shape K Lk W κ, good κ⟩
/-- The key is a fair coin, thrown first. -/
def kk (i : Fin 2) : Bool := i = 1
variable {p : Fin 2 → Pg K Lk W} (φp : ∀ i, Fine (kk i) (p i))
noncomputable def both (p : Fin 2 → Pg K Lk W) : Pg K Lk W := .coin 2 (Law.uniform _) p
include φp in
theorem asks2 : (both p).Asks (fun q => q.2 = none ∧ #{k | (sys K Lk W).Field k q.1} ≤ 2) 11 := fun i => (φp i).asks
noncomputable def game : Game (is K Lk W) P where
  toReads := reads K Lk W
  Gb := Unit
  fl _ := Law.dirac ((), default, 0)
  p := both p
  Q := 11
  δ := 1
  d0 := (r0 true ((default, 0), default, 0), none, (false, false, z 0), 0, [])
  apart _ _ _ a b := by cases a.symm.trans b
  asks := (asks2 φp).mono fun _ h _ _ _ _ _ _ _ => h.1
  prog := never_programs _ ((asks2 φp).mono fun _ h => h.1)
  sim H := by
    obtain ⟨_, _, _, _, _, _, x⟩ := Prog.ends _ (φp H.1).shape _ H.2
    intro o
    have e : o = _ := x
    clear_value o
    subst e
    exact ⟨fun _ _ _ _ m => absurd ((((both p).good _ _ H).2 _ _ (asks2 φp)).2 _ m).1 (Option.some_ne_none _), lgs K Lk W _, fun _ h => absurd h List.not_mem_nil⟩
theorem chk {id g l y x nv a} (h : Vf ((mk id g l y x nv a).pre ((body y x).τ 1) (fun _ => x) 1) fun _ => nv) :
    Chk (K := K) (Lk := Lk) (mk id g l y x nv a) y x := ⟨fun i hi => by interval_cases i <;> rfl, h⟩
theorem rl0 (b m l) : Rl (K := K) (Lk := Lk) (some b) (x0, m, 0, l) y0 (dec (0 : K)) := by
  rw [show dec (0 : K) = w0 from if_pos rfl]
  have h := (wits 0 (by decide)).choose_spec
  cases b
  exacts [(if_neg nofun).mpr ⟨7, 0, rfl⟩, (if_pos rfl).mpr ⟨h.1, h.2.ins, h.2.nums⟩]
theorem rl1 (b m l) : Rl (K := K) (Lk := Lk) (some b) (x0, m, 1, l) y1 (dec (1 : K)) := by
  rw [show dec (1 : K) = w1 from if_neg one_ne_zero]
  have h := (wits 1 (by decide)).choose_spec
  cases b
  exacts [(if_neg nofun).mpr ⟨5, 1, rfl⟩, (if_pos rfl).mpr ⟨h.1, h.2.ins, h.2.nums⟩]
theorem chk0 (b a) : Chk (r0 (K := K) (Lk := Lk) b a) y0 0 := chk ⟨rfl, (if_pos nofun).mpr (rl0 _ _ _)⟩
theorem chk1 (b a) : Chk (r1 (K := K) (Lk := Lk) b a) y1 1 := chk ⟨rfl, (if_pos nofun).mpr (rl1 _ _ _)⟩
theorem tie (g) (hg : g < 2) : Tie x0.f g (r.ports (90 + ·) 6 g) :=
  have t := clean.tie _ List.mem_cons_self g hg
  ⟨t.n0, t.n1, t.a, t.a', t.z1⟩
theorem tie0 : Tie x0.f 0 (pts false) := tie 0 (by decide)
theorem tie1 : Tie x0.f 1 (pts true) := tie 1 (by decide)
theorem ties {id g l y x nv a η} (h : Tie x0.f g (pts η.2.1.2.1)) : (reads K Lk W).Ties (mk id g l y x nv a) η := h
theorem pass0 {κ} (a b n u) : (reads K Lk W).Passes (.top (oN (rN κ a b n u) (r0 true a) (r0 false b), bodyk κ default 0)) :=
  check_of (r := rN κ a b n u) (chk ⟨rfl, (if_neg fun x => x rfl).mpr ⟨_, rfl, rfl, List.forall_mem_cons.mpr ⟨chk0 _ _,
    List.forall_mem_singleton.mpr (chk0 _ _)⟩⟩⟩)
theorem pass1 {κ} (a) : (reads K Lk W).Passes (.head (r0 true a) ((fm K Lk W).hd (some true) y0 (bodyk (K := K) (Lk := Lk) κ y0 0).rt)) :=
  ⟨(fm K Lk W).honest_head (is K Lk W) (check_of (chk0 true a)), ties tie0⟩
theorem pass2 {κ} (d e) : (reads K Lk W).Passes (.full (oL (r1 true d), bodyk κ y1 1) (some (oL (r1 false e), bodyk κ y1 1))) :=
  ⟨check_of (chk1 _ _), ties tie1, fun _ h => Option.some.inj h ▸ ⟨check_of (chk1 _ _), rfl⟩⟩
theorem sealed {B B'} (h : B' ∈ (out (K := K) (Lk := Lk) W B).sealed) : B'.ents = [] ∨ B' = B := by
  rcases List.mem_cons.mp (List.reduceOption_mem_iff.mp (List.mem_filter.mp h).1) with e | e
  · exact .inl (congrArg Blk.ents (Option.some.inj e))
  · exact (List.mem_append.mp e).imp (fun e => congrArg Blk.ents (Option.some.inj (List.eq_of_mem_replicate e)))
      fun e => Option.some.inj (List.mem_singleton.mp e)
theorem reads_all (H) : (game φp).M.Read H := not_not.mp fun n => by
  obtain ⟨B, hB, E, hE, no⟩ := (game φp).misread n
  obtain ⟨a, b, d, e, n, u, x⟩ := Prog.ends (game φp).fl (φp H.1).shape _ H.2
  rcases sealed ((show (game φp).out H = _ from x) ▸ hB) with e | rfl
  · rw [e] at hE; cases hE
  · exact no (List.forall_mem_cons.mpr ⟨pass0 _ _ _ _, List.forall_mem_cons.mpr ⟨pass1 _, List.forall_mem_singleton.mpr (pass2 _ _)⟩⟩ E hE)
theorem vs : ∀ t < 8, Valid (P := P) (t + 1) [] V.ms := fun t _ => by
  interval_cases t <;> exact ⟨.nil, by simp, by simp, .nil, by decide, by decide, by decide⟩
theorem trl {e0 e e1 : List P.Stmt → Bool} (h0 : e0 [] = true) (h : e [] = true) (h1 : e1 [x0] = true) {u}
    (hu : u = trail 1 (.apply [] mint e0 :: (List.replicate 7 (.apply [] [] e) ++ [.apply [f] [] e1]))) :
    u.2.1.map (·.1) = V.ch ∧ u.2.2 = V.ms := by
  have a := accept0 h 7 vs (accept (u := (P.st0, [], [])) (b := []) (n := mint) (ev := e0) ⟨⟨rep0 1, nofun⟩, rfl, rfl, rfl⟩
    (vs 0 (by decide)) h0)
  have c : [] ++ block (0 + 1 + 7) [f] = V.ch := rfl
  have m : V.ms ++ minted (0 + 1 + 7) [] = V.ms := List.append_nil _
  have b := accept (b := [f]) (n := []) (ev := e1) a
  rw [c, m] at b
  rw [hu, trail, List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact (b v2 h1).2.2
theorem cv {tb : Table _ _ Unit} {κ a b d e n u} (ac : ∀ y ∈ (blk W κ a b d e n u).shown, AccT tb y.1) :
    (reads K Lk W).Covers tb (blk W κ a b d e n u) [x0] := by
  refine ⟨rfl, ac, List.forall_mem_singleton.mpr fun g hg => ?_⟩
  rw [show groups x0.f.sd.n = 2 by decide] at hg
  interval_cases g
  exacts [.inr ⟨_, _, some (r0 false b), .tail _ (.head _), ⟨rfl, rfl, nofun, rfl, fun _ => ⟨_, rfl, rfl, rfl⟩⟩, _, _, (), .top (.head _),
    fun l => l rfl, rfl⟩, .inl ⟨_, _, .tail _ (.tail _ (.head _)), rfl, rfl, nofun, rfl, fun _ => ⟨_, rfl, rfl, rfl⟩⟩]
theorem tcs (f : P.Form) (h : groups f.sd.n = 2) (s : ℕ → Ports Tm) (q : ℕ → Bool) :
    tieCalls f (fun g => s (q g).toNat) ⊆ tieCalls f s := by
  refine List.append_subset.mpr ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ (List.append_subset.mpr
    ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ ?_⟩)⟩
  rw [h, show List.range 2 = [0, 1] from rfl]
  cases h0 : q 0 <;> cases h1 : q 1 <;> simp [h0, h1]
theorem sub (l) (q : ℕ → Bool) : View.short ⟨l, [(⟨8, f⟩, fun g => pts (q g))], V.ms, V.lg, V.named, V.files⟩ ⊆ V.short :=
  app (app (app (app (tcs f (by decide) _ q))))
theorem shape' {H B} (x : (game φp).out H = out W B) (b : B.forms = [f] ∧ B.mints = [])
    (c : (reads K Lk W).Covers ((game φp).run.tab H) B [x0]) :
    ∃ l, ∃ q : ℕ → Bool, (game φp).view H = ⟨l, [(⟨8, f⟩, fun g => pts (q g))], V.ms, V.lg, V.named, V.files⟩ := by
  have em : ∀ ms, decide ((reads K Lk W).Covers ((game φp).run.tab H) ⟨[], ms, [], true⟩ []) = true :=
    fun _ => decide_eq_true ⟨rfl, nofun, nofun⟩
  let ev B xs := decide ((reads K Lk W).Covers ((game φp).run.tab H) B xs)
  have tr := trl (e0 := ev ⟨[], mint, [], true⟩) (e := ev ⟨[], [], [], true⟩) (e1 := ev B) (em mint) (em []) (decide_eq_true c) (u := (game φp).chain H)
    (congrArg (trail 1) (by
      rw [Game.ops, x, Reads.ops, out, List.map_cons, List.map_append, List.map_replicate, List.map_singleton]
      simp only [Option.elim_some, b.1, b.2]; rfl))
  obtain ⟨y, e1, e2⟩ := List.map_eq_singleton_iff.mp tr.1
  refine ⟨((game φp).chain H).1.len, fun g => ((game φp).pick H y.1 g).1.2.2.1.2.1, ?_⟩
  rw [Game.view, tr.2, e1, x, List.map_singleton, ← show y.1 = ⟨8, f⟩ from e2]
  rfl
/-- With chance 1 the spend is mined, the run is accepted and no names collide. -/
theorem mined : (game φp).M.law.P (fun H => ((game φp).view H).ch = V.ch ∧ (game φp).ledgerGame.Acc H ∧ ¬ (game φp).ledgerGame.ShortCol H) = 1 := by
  refine (Tree.E_coin _ _).trans ((sum_congr rfl fun i _ => congrArg _ ?_).trans (Law.E_const _ 1))
  refine le_antisymm (Law.P_le_one _ _) ((Prog.sure (game φp).fl (sys K Lk W).oracle (fun q => by simp only [oracle]; split <;> simp)
    (fun _ => none) (φp i).good (fun _ _ h => by cases h) fun _ h => absurd h List.not_mem_nil).ge.trans (Law.P_mono _ ?_))
  rintro H' ⟨L, hL, a, b, d, e, n, u, x, ac⟩
  let H : (game φp).M.Run := ⟨i, H'⟩
  obtain ⟨l, q, v⟩ := shape' φp (H := H) x ⟨rfl, rfl⟩ (cv fun y hy => ⟨_, List.forall_mem_map.mpr hL, ac y hy⟩)
  show ((game φp).view H).ch = V.ch ∧ (Tr ((game φp).view H).ch ∧ ((game φp).view H).Rng G) ∧ ¬ Found _ ((G.only ((game φp).view H).short).map hh)
  rw [v]
  refine ⟨rfl, ⟨clean.tr, rng.forms, rng.log, rng.named, rng.files⟩, fun s => found_iff.mp s fun _ hp _ hq => ?_⟩
  obtain ⟨p', mp, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q', mq, rfl⟩ := List.mem_map.mp hq
  exact fun e => congrArg hh (short p' (sub l q (G.mem_only.mp mp).1) q' (sub l q (G.mem_only.mp mq).1) e)
/-- The strings under key κ; the cut is one to one on them. -/
def Form (κ : Bool) (s : Tm) : Prop := s = z 0 ∨ ∃ u v, s = c (z κ.toNat) (c u v)
theorem apart {κ l} (h : ∀ s ∈ l, Form κ s) : ¬ Found cutk l := fun x => found_iff.mp x fun a ha b hb => by
  rcases h a ha with rfl | ⟨_, _, rfl⟩ <;> rcases h b hb with rfl | ⟨_, _, rfl⟩ <;> simp [cutk]
theorem all_form (id) (b : (car K Lk).Body) (i) : ∀ s ∈ ((fm K Lk W).heads (is K Lk W)).all id (b.τ i), Form b.rt.1 s := by
  induction i with
  | zero => exact List.forall_mem_singleton.mpr (.inr ⟨_, _, rfl⟩)
  | succ i ih => exact List.forall_mem_cons.mpr ⟨.inl rfl, ih⟩
theorem ents (H : (game φp).M.Run) : ((game φp).out H).held = [] ∧ ∃ a b d e n u, ∀ B ∈ ((game φp).out H).sealed, B.ents ⊆ (blk W (kk H.1) a b d e n u).ents := by
  obtain ⟨a, b, d, e, n, u, x⟩ := Prog.ends (game φp).fl (φp H.1).shape _ H.2
  rw [show (game φp).out H = _ from x]
  exact ⟨rfl, a, b, d, e, n, u, fun B hB => (sealed hB).elim (fun e => e ▸ List.nil_subset _) fun e => e ▸ List.Subset.refl _⟩
theorem held_key {ω : (game φp).M.X} {r b} (h : (game φp).M.Held ω r b) : b.rt.1 = kk ω.1.1 := by
  obtain ⟨-, a, a', d, e, n, u, x⟩ := ents φp ω.1
  have tp : ∀ y ∈ (game φp).M.tops ω.1, y.2.rt.1 = kk ω.1.1 ∧ (y.1 = oN (rN (kk ω.1.1) a a' n u) (r0 true a) (r0 false a') ∨ ∃ r, y.1 = oL r) := fun y hy => by
    obtain ⟨B, hB, m⟩ := List.mem_flatMap.mp (List.mem_filter.mp hy).1
    obtain ⟨E, hE, m⟩ := List.mem_flatMap.mp m
    have : y ∈ [(oN (rN (kk ω.1.1) a a' n u) (r0 true a) (r0 false a'), bodyk (kk ω.1.1) default 0), (oL (r1 true d), bodyk (kk ω.1.1) y1 1),
      (oL (r1 false e), bodyk (kk ω.1.1) y1 1)] := (List.mem_flatMap.mpr ⟨E, x B hB hE, m⟩ : y ∈ (blk W (kk ω.1.1) a a' d e n u).shown)
    clear hy m
    rcases this with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
    exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inr ⟨_, rfl⟩⟩, ⟨rfl, .inr ⟨_, rfl⟩⟩]
  have pl : ∀ o q, Placed ((game φp).M.tops ω.1) o q → o = oN (rN (kk ω.1.1) a a' n u) (r0 true a) (r0 false a') ∨ ∃ r, o = oL r := fun o q h => by
    induction h with
    | top m => exact (tp _ m).2
    | kid c j _ ih =>
      rcases ih with ih | ⟨_, ih⟩ <;> cases ih
      · revert j; exact Fin.forall_fin_two.mpr ⟨.inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩⟩
      · exact j.elim0
  rcases h with ⟨o, m, -⟩ | m | ⟨⟨o, _, q⟩, ha, j, hj, rfl⟩
  · exact (tp _ m).1
  · cases m
  · rcases pl o q ((game φp).M.need_ok _ _ ha).2.1 with rfl | ⟨_, rfl⟩
    · show decide ((kk ω.1.1).toNat = 1) = _
      cases kk ω.1.1 <;> rfl
    · cases hj
theorem seen_form {H r η} (h : (game φp).Seen H r η) : ∀ s ∈ (fm K Lk W).hcalls r.id η, Form (kk H.1) s := by
  obtain ⟨-, a, a', d, e, n, u, x⟩ := ents φp H
  obtain ⟨B, hB, m | ⟨y, _, m, -, rfl⟩⟩ := h <;> rcases x B hB m with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;>
    exact List.forall_mem_singleton.mpr (.inr ⟨_, _, rfl⟩)
theorem on_coin {s H} (h : (game φp).M.On s H) : H.1 = s.1 := by
  obtain ⟨_, _⟩ := H
  obtain ⟨_, m⟩ := h
  obtain ⟨_, -, e⟩ := List.mem_map.mp m
  exact congrArg (·.1.1) e
/-- No finder ever wins, though the cut collides on the openings of every first digest. -/
theorem hyp (W0 : 0 < W) : (game φp).ledgerGame.use.Hyp 11 22 11 W fun _ => W := by
  have n1 : ∀ ω tp a, ¬ ((fm K Lk W).heads (is K Lk W)).DevWin (game φp).M ω tp a := by
    rintro ω tp a ⟨x, u, U, -, hv, hf, u', hu, f⟩
    obtain ⟨ω', -, hv'⟩ := (fail_spec _ _ _ _ _ hf).2 u' hu
    obtain ⟨_, b, q, rfl⟩ := Main.val_eq.mp hv
    obtain ⟨_, b', q', rfl⟩ := Main.val_eq.mp hv'
    have e : b'.rt.1 = b.rt.1 := by
      rw [held_key φp (prf_held q), held_key φp (prf_held q'), on_coin φp (Main.prf_eq.mp q).1.1, on_coin φp (Main.prf_eq.mp q').1.1]
    exact apart (List.forall_mem_append.mpr ⟨all_form _ b _, e ▸ all_form _ b' _⟩) f
  have n2 : ∀ ω tp a, ¬ (game φp).M.ColWin ω tp a := fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, u⟩ => u.1 u.2
  have ky : ∀ ω r b, (game φp).ledgerGame.use.Has ω r b → b.rt.1 = kk ω.1.1 := fun ω r b h =>
    h.elim (held_key φp) fun m => absurd m (List.eq_nil_iff_forall_not_mem.mp (ents φp ω.1).1 _)
  refine hyp_of_none _ n1 n2 ?_ (fun _ _ h => no_found (fun _ _ => id) _ h.2) (game φp).run.budget (by decide)
    ((game φp).run.flds_card (c := 2) (n := 11) ((asks2 φp).mono fun _ h => h.2)) (fun H => (Nat.cast_le.mpr ((game φp).M.need_card (cb := 1) (Q := 11)
      (game φp).run.budget (fun _ => le_rfl) H)).trans_eq (by norm_num)) (show (0 : ℝ) < 11 * 2 by norm_num) W0
  rintro _ ω ⟨r, b, h, -, -, ⟨_, b', h', -, f⟩ | ⟨y, hy, η, m, -, f⟩⟩
  · exact apart (List.forall_mem_append.mpr ⟨ky _ _ _ h ▸ all_form r.id b 0, ky _ _ _ h' ▸ all_form r.id b' 0⟩) f
  · exact apart (List.forall_mem_append.mpr ⟨seen_form φp ((game φp).seen_of_read (reads_all φp _) y hy η m), ky _ _ _ h ▸ all_form r.id b 0⟩) f
/-- The first half of At alone also admits the head under the other key, which pairs with the head read. -/
theorem unseen_head {H x g r η a} (h : (game φp).At H x g ((r, η), a)) : ∃ η', (game φp).toReads.Group (game φp).M H ((game φp).out H).held
    ((game φp).chain H).2.1 (x, fun _ => pts η'.2.1.2.1) g r η' a ∧ Found cutk ((fm K Lk W).hcalls r.id η' ++ (fm K Lk W).hcalls r.id η) := by
  obtain ⟨c0, ⟨κ, o, w⟩, j, ys⟩ := η
  obtain ⟨e1, -, e2⟩ := h.1.cover.opens _ rfl
  obtain rfl : ys = [] := List.length_eq_zero_iff.mp (Prod.mk.inj (Prod.mk.inj e2).2).1.symm
  refine ⟨(c0, (!κ, o, w), j, []), ⟨h.1.stm, h.1.typed, h.1.no, ⟨h.1.cover.leaf, h.1.cover.fresh, h.1.cover.placed, ?_⟩, rfl, h.1.tie, h.1.appr⟩,
    found_iff.mpr fun n => ?_⟩
  · rintro _ ⟨⟩; exact ⟨e1, trivial, e2⟩
  · have := n _ (.head _) _ (.tail _ (.head _)) rfl
    cases κ <;> cases this
theorem kd (g : ((fm K Lk W).heads (is K Lk W)).Kd → ℝ) : ∑ k, g k = g () := Fintype.sum_unique (ι := Unit) g
theorem max (W0 : 0 < W) : (sys K Lk W).Max (charge ((fm K Lk W).heads (is K Lk W)) 0 (22 : ℕ) W fun _ => W)
    (54 / Fintype.card K + 8800 / W) := by
  have u : 0 < W⁻¹ := inv_pos.mpr W0
  have q : 0 ≤ (Fintype.card K : ℝ)⁻¹ := by positivity
  refine ⟨by positivity, fun id hd _ i hi => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> cases id <;> simp only [charge, kd] <;>
    simp [Xi, xi, Holds, Fmt.heads, Sys.ΛL, Sys.vs, Sys.w, Sys.wh, Sys.cnt, RP.ζ, RP.n, RP.β, ind, div_eq_mul_inv] <;> linarith
end ToyFree
open ToyFree in
/-- Over fields of characteristic 2, all hypotheses of LedgerGame.bound hold for every W > 0, in a game that mines a ring spend under a node with chance 1 and a free key, and ε_0 is small for large fields, links and W. -/
theorem toy_free (K Lk : Type) [Field K] [Fintype K] [Fintype Lk] [Inhabited Lk] (h2 : (2 : K) = 0) {W : ℝ} (W0 : 0 < W) :
    ∃ (p : Fin 2 → Pg K Lk W) (φp : ∀ i, Fine (kk i) (p i)), let Y := (game φp).ledgerGame; let m := 54 / Fintype.card K + 8800 / W
    (sys K Lk W).OK ∧ (sys K Lk W).Weights 0 ∧ Y.use.Hyp 11 22 11 W (fun _ => W) ∧
    (sys K Lk W).Max (charge ((fm K Lk W).heads (is K Lk W)) 0 (22 : ℕ) W fun _ => W) m ∧
    (game φp).M.law.P (fun H => (Y.view H).ch = WitnessLedger.Toy.V.ch ∧ Y.Acc H) = 1 ∧
    Y.eps (11 : ℕ) (22 : ℕ) 11 W m (fun _ => W) ≤ 363 / Fintype.card Lk + 594 / Fintype.card K + 97834 / W := by
  obtain ⟨p, φp⟩ : ∃ p : Fin 2 → Pg K Lk W, ∀ i, Fine (kk i) (p i) := ⟨_, fun _ => fine _⟩
  refine ⟨p, φp, ok h2 W0, weights, hyp φp W0, ToyFree.max W0, le_antisymm (Law.P_le_one _ _) ((mined φp).ge.trans (Law.P_mono _ fun _ h => ⟨h.1, h.2.1⟩)), ?_⟩
  have a := (Law.P_mono (game φp).M.law fun H (h : ¬ (game φp).M.Clash H ∧ ¬ (game φp).M.Read H) => h.2 (reads_all φp H)).trans_eq
    (Law.P_false _)
  have b := (mined φp).ge.trans ((Law.P_mono (game φp).M.law fun _ h => h.2.2).trans_eq (Law.P_not _ _))
  have c : (game φp).M.law.P (game φp).ledgerGame.Alias = 0 := Law.P_false _
  have d := mul_le_mul_of_nonneg_left (Law.E_le (game φp).M.law (f := fun H => ((game φp).M.t.nq H : ℝ)) (c := (11 : ℕ))
    fun H => Nat.cast_le.mpr ((game φp).run.budget H)) (ToyFree.max (K := K) (Lk := Lk) W0).1
  have e : flat ((fm K Lk W).heads (is K Lk W)) (11 : ℕ) (22 : ℕ) 11 W (fun _ => W) = 363 / Fintype.card Lk + 1034 / W := by
    rw [flat, kd]; push_cast; ring
  unfold LedgerGame.eps
  rw [e, c]
  push_cast at d
  simp only [div_eq_mul_inv] at *
  linarith
end LoggedLedger
#print axioms LoggedLedger.toy_free
#print axioms LoggedLedger.ToyFree.unseen_head
