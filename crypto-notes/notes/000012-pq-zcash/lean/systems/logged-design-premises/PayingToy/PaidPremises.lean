import PayingToy.HonestBodiesPass
import PayingToy.NativeRowSeal
import PayingToy.MineFromEmpty
/-! All premises of stage1_spec, met by a program that mints, spends and is accepted. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace GroupKit
open PayingToy (Led)
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
section
variable {S : CompiledLine.Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} (X : Bare is P) {ε} (Λ : Seals X.toReads X.X.A ε)
  (n : ℕ) (mint : List (S.Hash × P.Hn × ℕ)) (f : P.Form) (e : Ent F)
/-- A block of mints, n empty blocks, a block of one form and one item. -/
def mv (mo : Bool) : List (Option (Blk F P)) := some ⟨[], mint, [], true⟩ :: List.replicate n (some ⟨[], [], [], true⟩) ++ [some ⟨[f], [], [e], mo⟩]
variable {n mint f e} {mo : Bool} {o : Out F P} (h : o.moves = mv n mint f e mo)
include h
theorem mv_v9 (ts g) : (Λ.v9 ts g (X.toReads.whole o)).moves =
    mv n mint f (g e) (mo && decide (X.toReads.Whole [e.bare]) && decide (Λ.V9 ts e.bare)) := by
  have : X.toReads.Whole [] := nofun
  simp [Seals.v9, Reads.whole, h, mv, this]
theorem mv_vet (tr) : ∃ t, (X.vet tr o).moves = mv n mint f e (mo && t) := ⟨_, by simp [Bare.vet, h, mv, Blk.shown]; rfl⟩
theorem mv_sealed {b} (m : b ∈ o.sealed) {y} (u : y ∈ b.ents) : mo = true ∧ y = e := by
  obtain ⟨m, t⟩ := List.mem_filter.mp m
  rw [List.reduceOption_mem_iff, h] at m
  simp only [mv, List.cons_append, List.mem_cons, List.mem_append, List.mem_replicate, Option.some.injEq, List.not_mem_nil, or_false] at m
  rcases m with rfl | ⟨-, rfl⟩ | rfl
  exacts [(nomatch u), (nomatch u), ⟨t, List.mem_singleton.mp u⟩]
theorem mv_ops (C : Blk F P → List P.Stmt → Bool) : (o.moves.map fun m => m.elim .undo fun b => Op.apply b.forms b.mints (C b)) =
    .apply [] mint (C ⟨[], mint, [], true⟩) :: List.replicate n (.apply [] [] (C ⟨[], [], [], true⟩)) ++ [.apply [f] [] (C ⟨[f], [], [e], mo⟩)] := by
  simp [h, mv]
end
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (m : ℕ) (r : NRow) (D : Led V) {ek} (dv : Dev T V ek)
theorem one : groups D.x.f.sd.n = 1 := by rw [D.xf]; exact congrArg groups D.two
theorem one' : groups D.f.sd.n = 1 := congrArg groups D.two
noncomputable def hd0 : Hd V m := ⟨(D.x, 0, D.w, V.par.tid D.x.f.sd), one_pos.trans_eq (one D).symm⟩
noncomputable abbrev q' := un (six V D.x 0 D.w)
variable (T) in
noncomputable abbrev sys := (fkit T V m (q' D) D.w r).sys
noncomputable abbrev Z := reads m (q' D) D.w r dv
variable (T) in
noncomputable abbrev b0 := bd T V m (q' D) D.w r (hd0 m D) 0
theorem tie0 : Tie D.x.f 0 D.q := by rw [D.xf]; exact ⟨D.tie.n0, D.tie.n1, D.tie.a, D.tie.a', D.tie.z1⟩
theorem port0 : port (q' D) (b0 T m r D).y.1 = q' D := port_w6 _ _
theorem pc0 : T.σ.pc (C := car T V m) (b0 T m r D).y = V.par.Lk D.k (V.Fk D.z) := (parse_eq _ _).trans D.rel.pc.symm
theorem pays : Pays T V m (q' D) (hd0 m D) (b0 T m r D).y D.w := by
  rw [Pays, port0, pc0]
  exact ⟨(same D.rel (tie0 D)).rel D.rel, by have := D.rng.ins; rwa [show (hd0 m D).1.1 = D.x from rfl, D.xf], D.rng.nums⟩
theorem gs0 {c} : c ∈ (Z m r D dv).gs true (hd0 m D) ↔ c = 0 := by
  refine mem_filter.trans ((and_iff_right (mem_univ _)).trans ?_)
  show (m + 1) * 0 + c.1 < groups D.x.f.sd.n ↔ _
  rw [one, Fin.ext_iff, Fin.val_zero]; omega
variable (T) in
noncomputable def nv0 (_ : Fin (m + 1)) : K := T.zz (m + 1) 0
theorem pick0 (m7 : m ≤ 7) : (kit T V m (q' D) D.w r).pick true (nv0 T m) = 0 :=
  Function.leftInverse_invFun (T.zz_inj (le_trans (by omega : _ ≤ 8) (by norm_num))) 0
variable (T) in
def d0 : Data (fm (kit T V m (q' D) D.w r) (std T V m).w) := (b1 T V m, b1 T V m, none, (([], 0, 0), [], []), 0, [])
variable (T) in
/-- What the seal's reader returns: the explicit body of the group; any passing body of the approval (no finder reads it). -/
noncomputable def dc : Shown (sys T m r D) → Data (fm (kit T V m (q' D) D.w r) (std T V m).w)
  | .inl z => let b := bd T V m (q' D) D.w r z.1.rc.hd ((kit T V m (q' D) D.w r).pick true z.1.rc.nv)
    (b, @epsilon _ ⟨b⟩ fun b' => ∀ a ∈ z.2, (sys T m r D).Check a.rc b' ∧ T.σ.pc (C := car T V m) b.y = T.σ.pc (C := car T V m) b'.y, (d0 T m r D).2.2)
  | _ => d0 T m r D
variable (T) in
noncomputable def ent (g a : (sys T m r D).Rec) : Ent (fm (kit T V m (q' D) D.w r) (std T V m).w) :=
  .full (leafOcc g, b1 T V m) (some (leafOcc a, b1 T V m))
variable (T) in
noncomputable def out (g a : (sys T m r D).Rec) : Out (fm (kit T V m (q' D) D.w r) (std T V m).w) V.par :=
  ⟨mv 100 D.mint D.f (ent T m r D g a) true, D.lg, D.named, D.claims, [],
    ⟨(ok_exists V).choose, 0, 0, [], [], [], fun _ _ => k0, fun _ => k0, fun _ => V.Fk k0⟩, fun _ => False, [], False⟩
variable (T) in
noncomputable def g0 : (sys T m r D).Rec := ⟨true, hd0 m D, fun _ => ⟨default, 0, default, default⟩, nv0 T m⟩
section
variable {G : Spec (sys T m r D)} (p : Wp G.W G.A (Out (fm (kit T V m (q' D) D.w r) (std T V m).w) V.par)) {Q Fd : ℕ}
  (cs : p.Costs (fun w => (G.flds w).length) Q Fd)
noncomputable def told : Told (framed_is (kit T V m (q' D) D.w r) (std T V m).w) V.par G :=
  {toReads := Z m r D dv, p := p, Q := Q, Fd := Fd, δ := D.δ, d0 := (g0 T m r D, (d0 T m r D).2.2), apart := fun _ _ _ a b => (nomatch a.symm.trans b), costs := cs}
variable (Θ : Closer K' K K ι (Fin 128) (Z m r D dv) G K) (hdec : ∀ τ y v, Θ.dec τ (Θ.key y) v = dc T m r D y) (m7 : m ≤ 7)
  (sh : p.Outs fun o => ∃ g a, g.hd = hd0 m D ∧ g.nv = nv0 T m ∧ o = out T m r D g a)
noncomputable abbrev gm := ((told m r D dv p cs).bare.whole.reading Θ.seals Θ.call).game
include hdec m7 sh
theorem gm_out (H) : let o := (gm m r D dv p cs Θ).out H; (o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧
    ∃ e mo, o.moves = mv 100 D.mint D.f e mo ∧ (mo = true → ∃ z a, e = .full (z, b0 T m r D) a ∧ z.rc.hd = hd0 m D) := by
  obtain ⟨ta, ts, _, ⟨g, a, g1, g2, rfl⟩, e⟩ := (told m r D dv p cs).bare.outs Θ.seals Θ.call sh H
  intro o
  rw [show o = _ from e]
  obtain ⟨t, x⟩ := mv_vet (told m r D dv p cs).bare (mv_v9 (told m r D dv p cs).bare Θ.seals (o := out T m r D g a) rfl ts (Θ.seals.read ts)) ta
  refine ⟨⟨List.filter_eq_self.2 fun y u => decide_eq_true (D.logok y u), rfl, rfl, rfl⟩, _, _, x, fun mo => ?_⟩
  rw [Θ.read_eq hdec (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp mo).1).2)]
  refine ⟨leafOcc g, _, congrArg (fun b => Ent.full (leafOcc g, b) _) ?_, g1⟩
  show bd T V m (q' D) D.w r g.hd ((kit T V m (q' D) D.w r).pick true g.nv) = _
  rw [g1, g2, pick0 m r D m7]
theorem gm_sel {H π} (h : (gm m r D dv p cs Θ).Sel H π) : π.rc.id = true ∧ π.rc.hd = hd0 m D ∧
    ∀ c ∈ (Z m r D dv).gs true (hd0 m D), π.bd c = b0 T m r D := by
  obtain ⟨⟨_, _, ty : π.rc.id = true⟩, -, -, ok⟩ := (pick_mem h.2).1
  obtain ⟨-, b, sb, o, a, me, rc⟩ := ok (0 : Fin (m + 1)) (mem_filter.2 ⟨ty ▸ mem_univ _, π.rc.hd.2⟩)
  obtain ⟨-, e, mo, x, y⟩ := gm_out m r D dv p cs Θ hdec m7 sh H
  obtain ⟨t, rfl⟩ := mv_sealed x sb me
  obtain ⟨z, _, u, v⟩ := y t
  obtain ⟨rfl, u'⟩ := Prod.mk.inj (Ent.full.inj u).1
  exact ⟨ty, (congrArg (·.hd) rc).symm.trans v, fun c g => (gs0 m r D dv).1 g ▸ u'⟩
theorem gm_view (H) : let Γ := gm m r D dv p cs Θ
    Γ.view1 H = ⟨101, [], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ ∨
    Γ.view1 H = ⟨102, [(⟨101, D.f⟩, fun _ => q' D)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩ := by
  intro Γ
  obtain ⟨⟨a1, a2, a3, a4⟩, e, mo, x, -⟩ := gm_out m r D dv p cs Θ hdec m7 sh H
  let C := fun b xs => decide (Γ.toReads.Covers (Γ.run.tab H) b xs)
  have t := D.trail (C ⟨[], D.mint, [], true⟩) (C ⟨[], [], [], true⟩) (C ⟨[D.f], [], [e], mo⟩) (decide_eq_true ⟨rfl, nofun, nofun⟩)
    (decide_eq_true ⟨rfl, nofun, nofun⟩)
  rw [← mv_ops x C] at t
  change ((Γ.chain H).1.len, (Γ.chain H).2) = _ at t
  have pt : ∀ y g, Γ.port (Γ.port1 H y g).1 = q' D := fun y g => by
    rw [Game.port1]
    cases u : LoggedLedger.pick (Γ.Has H y g) with
    | none => exact port_nil _
    | some z =>
      obtain ⟨s, c, -⟩ := pick_mem u
      obtain ⟨i, j, l⟩ := gm_sel m r D dv p cs Θ hdec m7 sh s
      rw [i, j] at c
      exact (congrArg (fun b : (sys T m r D).Body => port (q' D) b.y.1) (l _ c)).trans (port0 m r D)
  have v : Γ.view1 H = ⟨(Γ.chain H).1.len, (Γ.chain H).2.1.map fun z => (z.1, fun _ => q' D), (Γ.chain H).2.2, D.lg, D.claims ++ D.named, []⟩ := by
    rw [← a1, ← a2, ← a3, ← a4]
    exact congrArg (View.mk _ · _ _ _ _) (List.map_congr_left fun z _ => congrArg _ (funext (pt z.1)))
  split_ifs at t <;> rw [v, (Prod.mk.inj t).1, (Prod.mk.inj t).2]
  exacts [.inr rfl, .inl rfl]
end
end GroupKit
