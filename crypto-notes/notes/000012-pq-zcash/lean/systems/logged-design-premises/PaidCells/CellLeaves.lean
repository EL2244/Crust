import PaidCells.CellKit
/-! How the kit reads the ledger; the honest group and the device's approval, in format. -/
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
variable {T : Full B K' K1 K ι E Gc Gs Cs Sp Tg} {V : Side K} (w0 : V.par.Wit) (r : NRow) {ek} (dv : Dev T V ek) (hH : ∀ s, V.H s = hB T.sy T.P.p (31, s))
variable (T) in
noncomputable abbrev sys := (framed (kit T V w0 r) (std T V).w).sys
noncomputable def reads : Reads ((fm (kit T V w0 r) (std T V).w).heads (framed_is _ _)) V.par where
  enc c := (31, V.enc c)
  G := V.fm
  enc_inj a b x y e := V.enc_inj a b x y (Prod.mk.inj e).2
  h_eq _ _ := hH _
  stm := (·.x)
  no hd _ := hd.g
  port := port4 T.sy
  pc := T.σ.pc (C := car T V)
  wit := (·.1)
  w0 := (witAt 0 V, 0)
  typed id _ _ := id = .grp
  rows := by
    rintro _ hd c y t w ch ms x - rfl e f ⟨z, u⟩
    obtain ⟨a, b⟩ : Pays T V w0 hd := by_contra fun n => one_ne_zero ((if_neg n).symm.trans (z none))
    have e1 : y.1 = hd.outer.1 := gap_zero T (fun i => z (some (.inl i))) f.1.2.1.1 (wd_len _)
    have e2 : y.2.1 = hd.rk.1 := gap_zero T (fun i => z (some (.inr i))) f.2.1 (wd_len _)
    rw [← e1, ← e2, ← u] at a
    exact ⟨a, by have := b.ins; rwa [e, ← u] at this, u ▸ b.nums⟩
  appr := (· = .app)
  msg := (·.nx)
  appr_leaf := by rintro _ rfl; rfl
  arows := by rintro _ hd y w rfl e; exact (Side.arows _ ek ek dv.hP dv.hF _).2 ⟨w.2.1, w.2.2, e⟩
  phi _ _ _ _ _ _ _ _ := rfl
variable (T)
noncomputable def lays : ∀ id, Lay (bytesB T.sy T.P.p (std T V) (kit T V w0 r) rfl) id | .grp => (G T V w0 r).lay rfl | .app => (Ap T V w0 r).lay rfl
noncomputable irreducible_def tr0 := tree (kit T V w0 r) (std T V).w .grp fun _ => hB T.sy T.P.p ((std T V).w.encLeaf .grp (k0, zs 512))
/-- The body of a group: the header's ports, zero words, zero salts. -/
noncomputable def bg (hd : Hd V) : (bytes (car T V)).Body where
  y := (hd.outer.1, hd.rk.1, some 0)
  rt := ((k0.1 ++ hd.nx.1, 0, 0), (w64 fun j => tr0 T w0 r 10 j).1, 0, List.replicate 3 (z64, 0))
  m i := ((hd.nx.1 ++ zs (Rig.ntG (i - 1)), 0), 0, List.replicate 3 (z64, 0))
  col _ := zs 512
  salt _ := k0
  path j := (List.range 10).map fun i => tr0 T w0 r (0 + i) (j / 2 ^ i ^^^ 1)
theorem shape (hd) : ∀ i, (std T V).w.Shape .grp hd (some 0) ((bg T w0 r hd).τ i)
  | 0 => ⟨rfl, wd_len _, wd_len _, wd_len _, fun _ => ⟨rfl, rfl⟩, by simp [bg, Wire.std], List.drop_left' (wd_len _), rfl⟩
  | i + 1 => ⟨shape hd i, by rw [round_τ (S := sys T w0 r)]; simp [bg, Wire.std, std, Full.std, Mt.ty, zs_len], fun _ => ⟨rfl, rfl⟩,
      List.take_left' (wd_len _)⟩
/-- The first coin has no root in B. -/
def good (i : ℕ) (ρ : Cg T) : Prop := GroupKit.good T i ρ.1
theorem good_half (i) : 1 / 2 ≤ (law T .grp i).P (good T i) := by
  rcases i with _ | i
  · exact (GroupKit.good_half T 0).trans_eq (Law.E_map (T.law .grp 0) (fun x => ((x, 0) : Cg T)) fun ρ => ind (good T 0 ρ)).symm
  · exact le_of_le_of_eq (by norm_num) ((Law.E_congr _ fun _ => ind_pos nofun).trans (Law.E_const _ 1)).symm
attribute [local irreducible] ClaimLayer.NoRoot in
theorem tp_acc {hd y t} {ms : ℕ → (bytes (car T V)).Msg} {st : ℕ → (bytes (car T V)).Step} {ρ} (py : tgt T V w0 hd y = 0)
    (z : ∀ i, T.txt (C := car T V) (ms i) = 0) (g : good T 0 (st 0).ρ) : (tp T V w0 r).acc hd (fun _ => zs 512)
      (.next (.next (.next (.next (.next (.next (.first y t) (ms 1)) (ms 2)) (ms 3)) (ms 4)) (ms 5)) (ms 6)) [st 5, st 4, st 3, st 2, st 1, st 0] ρ := by
  have k : ∀ {X : Type} [Field X] [Algebra B X] {a} (κ : Fin a → X) o n i, pI κ o n (T.txt (C := car T V) (ms i)) = 0 :=
    fun κ o n i => by rw [z, map_zero]
  refine acc_pin _ _ py _ _ _ _ _ _ (g rfl) ?_ (k _ _ _ 2) (k _ _ _ 3) (k _ _ _ 4) (k _ _ _ 5) (k _ _ _ 5) (k _ _ _ 6) ?_ _
  · exact (congrArg (AdjoinRoot.mk _) (k _ _ _ 1)).trans (map_zero _)
  · exact funext fun _ => funext fun w => congrFun (rd_zero T.s0 512) _
theorem tr0_climb (n j) : climbH (hB T.sy T.P.p) ((std T V).w.encNode .grp) 0 (hB T.sy T.P.p ((std T V).w.encLeaf .grp (k0, zs 512))) j
    ((List.range n).map fun i => tr0 T w0 r (0 + i) (j / 2 ^ i ^^^ 1)) = tr0 T w0 r (0 + n) (j / 2 ^ n) := by
  rw [tr0_def]; exact tree_climb (kit T V w0 r) (std T V).w .grp (fun _ => _) n 0 j
theorem fine_grp {hd st nv} (py : Pays T V w0 hd) (d : ∀ i ≤ 6, (st i).d = (std T V).w.D (hB T.sy T.P.p) .grp ((bg T w0 r hd).τ i))
    (g : good T 0 (st 0).ρ) : Fine (C := car T V) (lays T w0 r) ⟨.grp, hd, st, nv⟩ (bg T w0 r hd) := by
  refine ⟨fun i l => by rw [d i l]; simp [Wire.D, Std.w, Wire.std, Wire.hb, std, Full.std, Mt.ty], ⟨d, fun j l => ⟨by simp [bg], ?_⟩, ⟨?_, trivial⟩,
    tp_acc T w0 r (t := (bg T w0 r hd).rt) (funext fun | none => if_pos py | some (.inl _) => sub_self _ | some (.inr _) => sub_self _)
      (fun i => (congrArg (rdS T.sy) (List.drop_left' (wd_len _))).trans (rd_zero T.s0 _)) g⟩,
    (G T V w0 r).shows rfl (fun i _ => shape T w0 r hd i) ⟨rfl, fun _ _ => rfl⟩ (fun _ _ _ x => x.2.2.elim) fun q => ⟨zs_len _, nofun⟩⟩
  · have lt : j < 64 * 1024 := by obtain ⟨a, -, rfl⟩ := mem_image.mp l; exact Fin.is_lt _
    refine (tr0_climb T w0 r 10 j).trans ((Equiv.symm_apply_eq _).mpr (funext fun o => Eq.trans (congrArg (rdS T.sy _) ?_)
      (rd_tops (fun j : Fin 64 => tr0 T w0 r 10 j) ⟨j / 1024, by omega⟩ o))).symm
    show _ = j / 1024 * 32 + o; omega
  · show (std T V).w.Shape .grp hd (if (kit T V w0 r).leaf .grp then some 0 else none) _
    rw [if_pos (by rfl)]
    exact shape T w0 r hd 6
include dv in
/-- The device's approval: ba ρ is its body for the coins ρ. -/
theorem plays_app (x : Hd V) (k z : Wd 32) : ∃ ba : (ℕ → Cg T) → (bytes (car T V)).Body,
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (ba ρ).τ i = (ba ρ').τ i) ∧ (∀ ρ ρ', (ba ρ).col = (ba ρ').col ∧ (ba ρ).salt = (ba ρ').salt ∧ (ba ρ).path = (ba ρ').path) ∧
    (∀ ρ, (ba ρ).y.2.1 = (T.σ.pcw (V.par.Lk k (V.Fk z))).1) ∧ ∀ st nv, (∀ i ≤ 2, (st i).d = (std T V).w.D (hB T.sy T.P.p) .app ((ba fun i => (st i).ρ).τ i)) →
      Fine (C := car T V) (lays T w0 r) ⟨.app, x, st, nv⟩ (ba fun i => (st i).ρ) := by
  obtain ⟨v, hv, -⟩ := (Circ.link_iff T.ord.choose_spec T.Pk T.Fk (mu (C := car T V) V.hm) (T.σ.pc (C := car T V)) x
    ([], (T.σ.pcw (V.par.Lk k (V.Fk z))).1, some 0)).2 dv.dj (ek k) (ek z) ((parse_eq _ _).trans (by rw [← dv.hP, ← dv.hF]; rfl))
  let U := press T V w0 r x (T.σ.pcw (V.par.Lk k (V.Fk z)))
  obtain ⟨f, m2, m3, lf, ac⟩ : ∃ (f : ℕ → Str) (m2 : Cg T → V2 B K rowP) (m3 : Cg T → Cg T → T.p.V3), (∀ i, (f i).length = 354) ∧ ∀ a c d,
      (W T V).Acc (U.x ()) (U.device.y ()) a c d f (U.device.wr2 () (m2 a)) (U.device.wr3 () (m3 a c)) :=
    ⟨_, _, _, fun _ => (wd_len _).trans (by rw [T.sz.2]; rfl), U.device.complete (exQ T V).choose_spec.1 (by decide) (by decide) (z := ((), v, Classical.ofNonempty)) hv⟩
  refine ⟨fun ρ => U.body () k0 (fun i => hB T.sy T.P.p ((std T V).w.encLeaf .app (k0, f i))) (m2 (ρ 0)) (m3 (ρ 0) (ρ 1)) f fun _ => k0,
    fun ρ ρ' i e => ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun st nv d => ?_⟩
  · induction i with
    | zero => rfl
    | succ i ih =>
      refine congrArg₂ Tau.next (ih fun j l => e j (by omega)) ?_
      rcases i with _ | i
      · exact congrArg (fun a => U.device.wr2 () (m2 a)) (e 0 one_pos)
      · exact congrArg₂ (fun a c => if i + 1 + 1 ≤ 1 then U.device.wr2 () (m2 a) else U.device.wr3 () (m3 a c)) (e 0 (by omega)) (e 1 (by omega))
  have s := U.shape () k0 (fun i => hB T.sy T.P.p ((std T V).w.encLeaf .app (k0, f i))) (m2 (st 0).ρ) (m3 (st 0).ρ (st 1).ρ)
  refine ⟨fun i l => by rw [d i l]; simp [Wire.D, Std.w, Wire.std, Wire.hb, std, Full.std, Mt.ty], U.check ⟨le_rfl, rfl⟩
    (fun t k l i j a => (Equiv.symm_apply_eq _).mpr (funext fun o => Eq.trans (congrArg (rdS T.sy _) ?_) (rd_tops t j o))) (ac _ _ _) d (fun _ _ => rfl) trivial,
    (Ap T V w0 r).shows rfl (fun i (l : i ≤ 2) => ?_) ⟨rfl, fun i (l : i < 2) => ?_⟩ ?_ fun q => ⟨lf _, nofun⟩⟩
  · have a : i / 16 = j := a
    have : j.1 < 64 := j.2
    omega
  · interval_cases i
    exacts [s.1.1, s.1, s]
  · interval_cases i <;> rfl
  · rintro _ _ m ⟨-, rfl, rfl, a, z⟩
    exact (congrArg (rdS T.sy · _) (List.drop_left' (wd_len _))).trans (rd_gap T.s0 _ _ _ 1794 rfl a z)
end PaidCells
