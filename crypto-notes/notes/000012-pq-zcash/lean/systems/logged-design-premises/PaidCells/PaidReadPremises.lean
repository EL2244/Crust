import PaidCells.CellGame
import PaidCells.PairCells
import Checks.ReadBoundsMet
/-! All premises of stage1_read, from a ledger on the sponge: the program mints, pays and is accepted, with the reader that spells items from cells. -/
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
open GroupKit (Ends)
/-- The programs of the block proof are those of the types; approvals are of the device's type; V accepts, but for chance 2^-8, a mint, 100 blocks and a real
payment with change. -/
def Pays1 (a : Read.One) : Prop := (∃ deg κ hκ bat, a.t.Named deg (κ := κ) hκ bat) ∧ (∀ id, a.X.appr id → a.ap id) ∧ a.X.G = a.V.fm ∧ ∃ D : Led a.V, D.Real ∧
  a.X.p.Outs (fun o => o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = []) ∧
  1 - 1 / 2 ^ 8 ≤ a.X.p.val (fun _ => a.G.μ) (fun tr o => ind (Ends a.X.bare (102, [(⟨101, D.f⟩, D.x)], minted 0 D.mint) tr
    (a.u.closer.seals.v9 (tr ∘ a.u.closer.call) id (a.X.toReads.whole o)))) fun _ => none
/-- Constant forms, for the bytes s. -/
noncomputable def cst {X : Type} [AddCommMonoid X] [Module F2 X] (s : List ℕ → Byte) (a : List ℕ) (u : Fin 8) : Quartic X :=
  ⟨.C (bif (s a).1.testBit u then 1 else 0), (MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le _)⟩
theorem byte_bits : ∀ b : Byte, byteOf (fun u => bif b.1.testBit u then 1 else 0) = b := by decide +kernel
theorem cst_bytes {X : Type} [AddCommMonoid X] [Module F2 X] (s : List ℕ → Byte) (x : X) : formBytes (cst s) x = s :=
  funext fun a => (congrArg byteOf (funext fun _ => MvPolynomial.eval_C _)).trans (byte_bits (s a))
theorem case_met {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} {r : NRow} (k : r.Holds) (K0 : r.K = 0) {D : Led V} (re : D.Real) {ek} (dv : Dev T V ek)
    (hH : ∀ s, V.H s = hB T.sy T.P.p (31, s)) (hf : V.fill = T.std.fill) (hp : V.par.pb D.f.l = false) {s} (hw : witAt s V = D.w)
    {π : B →ₗ[F2] K} (lo : Low T.sy π)
    (hs : ∀ qs : ℕ → Ports (Wd 64), (∀ u ∈ [(qs 0).B, (qs 0).B', (qs 0).y0 0, (qs 0).y0 1, (qs 0).y1 0, (qs 0).y1 1], u ∈ [D.q.B, D.q.B', D.q.y0 0, D.q.y0 1, z64]) →
      NoColl (fun c => V.par.bits (V.par.h c)) (V.fm.only (View.short ⟨102, [(⟨101, D.f⟩, qs)], minted 0 D.mint, D.lg, D.claims ++ D.named, []⟩)))
    (c : CRow) (row : c ∈ crows) (n : ℕ) (lo' : 2 ^ 102 ≤ n) (hi : (n : ℝ) ^ 10 ≤ 2 ^ c.bits) : ∃ a : Read.One, a.c = c ∧ a.n = n ∧ Pays1 a := by
  let a := Rig.base (C := car T V) (T := T.toRig) (D := std T V) (Z := Z r D dv hH) rfl ⟨hf, hH⟩ lo rfl
  obtain ⟨i, sz, kd, cl⟩ := Rig.pair_cut (a := a) rfl (G T V D.w r) (Ap T V D.w r) (lays T D.w r) rfl rfl (fun _ _ => congrArg (parse T.σ.pcw)) (g0 T r D)
    T.fl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.card_fin 40, Nat.card_fin 37⟩
  obtain ⟨t, nm, hon, _, sp⟩ := cells_one _ _ i sz T.cs.1 T.p.hL (Nat.card_eq_fintype_card.symm.trans T.cι)
  have bt := built T V D.w r k (hd0 T D) (K1 := K1) (bytesB T.sy T.P.p (std T V) (kit T V D.w r) rfl)
  have : ∀ g x, (lg T r D).Gives g → (la r D dv).Gives x → ∃ z, t.types.Spelt (Gd T r D) z ∧ ∃ j, t.types.At z (ent T r D g x).bare j := fun g x u v => by
    obtain ⟨f1, f2, b, f3, f4⟩ := fine r D dv hH hp u v
    obtain ⟨w, m, ag⟩ := cl (leafOcc g) (leafOcc x) _ b u.1.1 v.1.1 f1 f2 f3 f4
    refine sp _ (ent T r D g x).bare w (kd ▸ ⟨rfl, ?_⟩) m (by rintro _ ⟨⟩; exact ag)
    exact congrArg₂ (fun a b => [a, b]) u.1.1 v.1.1
  choose! sh h1 h2 using this
  obtain ⟨m, p, cs, ou, wn⟩ := t.types.mine' (blank _ _) (Gd T r D) (spec T r D) hon bt.lk (lg T r D) (la r D dv) (.refl _) sh h1
    (out T r D true) (out T r D false (g0 T r D) (g0 T r D))
  let Θ := t.types.closer' (blank _ _) (spec T r D) m
  have ou' : p.OutsT (fun tb o => ∃ mo g a, o = out T r D mo g a ∧ (mo = true → g.hd = hd0 T D ∧ ∀ e : Ent (F T r D), Θ.seals.V9 (tb ∘ Θ.call) e.bare →
      ∃ β, Gd T r D (recs e.bare) β ∧ Θ.seals.read (tb ∘ Θ.call) e = e.bare.fill β)) fun _ => none :=
    Wp.OutsT.imp (fun _ _ h => h.elim (fun e => ⟨_, _, _, e, nofun⟩) fun ⟨g, a, x, _, e, y⟩ => ⟨_, g, a, e, fun _ => ⟨x.1.2.1, y⟩⟩) _ _ ou
  have os : p.Outs fun o => o.lg = D.lg ∧ o.claims = D.claims ∧ o.named = D.named ∧ o.files = [] :=
    Wp.OutsT.outs (by rintro _ _ ⟨_, _, _, rfl, -⟩; exact ⟨rfl, rfl, rfl, rfl⟩) _ _ ou'
  have w : ∀ m, 0 < c.W m := fun m => div_pos (wf0 _) (Nat.cast_pos.2 (crows_hold.2 c row).1.1)
  exact ⟨{ C := car T V, B := B, K4 := K', K1 := K1, Bs := K', Kt := K, Yy := ι, Jb := Fin 128, Bk := K, L := K, J := _, I := _, A1 := _, A2 := _, T2 := _
           Eq := _, σ := _, Q := _, M := T.NN T.p1, D := std T V, V := V, r := r, π := _, ap := _, n := n, sy := T.sy, p := T.P.p
           R := kit T V D.w r, R0 := _, Y := _, G := _, X := told r D dv hH p cs, a := a, t := t, u := {Θ with}
           wits := ⟨by
             rintro _ _ _ ⟨⟩
             exact ⟨tp T V D.w r, fun w => Rig.wn w, cst s, rfl, fun _ _ => rfl, fun _ _ =>
               hw.symm.trans (congrArg (witAt · V) (cst_bytes s _).symm)⟩, rfl, rfl⟩
           kit := k, K0 := K0, built := bt, pay := fun _ _ _ a b => (nomatch a.symm.trans b), c := c, row := row, hT := hi
           fields := le_trans lo' (by omega)
           work := hyp r D dv hH p cs Θ ou' (fun i => by cases i <;> rfl) (fun _ _ _ _ => rfl) (le_trans (by norm_num) lo') (w _) (w _)
           names := ((Law.P_mono _ fun H h => no_shortCol r D dv hH hp p cs Θ ou' hs H h).trans (Law.P_false _).le).trans (by positivity) }, rfl, rfl,
    ⟨_, _, _, _, nm⟩, fun _ => id, rfl, D, re, os,
    wn _ fun tb g a x y ag aa v => accepts r D dv hH p cs Θ x.1 ⟨y.1.1, y.1.2.1⟩ ag aa ((h2 g a x y).elim (v _))⟩
end PaidCells
