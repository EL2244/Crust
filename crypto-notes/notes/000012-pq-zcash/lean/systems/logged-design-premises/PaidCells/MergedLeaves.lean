import PaidCells.MergedKit
/-! The kit meets Both, its slices are the parse; how it reads the ledger; the honest group and approval. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy.OnCells
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof
  LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig
open GroupKit
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (w0 : V.par.Wit) (r : NRow)
noncomputable def mix (_ : Side K) (x : Byte × Str) : Wd 64 := hB T.sy T.P.p x
theorem mix_eq (x : Byte × Str) (_ : x.1 ≠ 77) : hB T.sy T.P.p x = mix T V x := rfl
noncomputable abbrev S0 := kit T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r)
noncomputable abbrev SK := WideNodeRig.Rig.sizes (S0 T V w0 r) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb (S0 T V w0 r).slice
noncomputable abbrev sys := (framed (SK T V w0 r) (std T V).w).sys
theorem acc_iff (h Γ s) (x : (bytes (car T V)).Rec) (b) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts x b b.col ↔
    (framed (R0 T V w0 r) (std T V).w).sys.Accepts x b b.col := by
  have a1 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.one, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .one hd none (b.τ 5) ∧
      T.Zs1 (C := car T V) (b.τ 5)) ∧ (n1 T V fun _ => 0).acc hd b.col (Function.invFun id (nv 0)) (b.τ 5) (Rec.past (C := bytes (car T V)) ⟨.one, hd, st, nv⟩ 5) (st 5).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩
  have a2 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.grp, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .grp hd (some 0) (b.τ 6) ∧
      True) ∧ (tp T V w0 r).acc hd b.col (b.τ 6) (Rec.past (C := bytes (car T V)) ⟨.grp, hd, st, nv⟩ 6) (st 6).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_pos (by rfl)]; rfl)) Iff.rfl
  have a3 : ∀ h Γ s hd st nv, (framed (kit T V w0 r h Γ s) (std T V).w).sys.Accepts ⟨.app, hd, st, nv⟩ b b.col ↔ ((std T V).w.Shape .app hd (some 0) (b.τ 2) ∧
      True) ∧ (ap T V w0).acc hd b.col (b.τ 2) (Rec.past (C := bytes (car T V)) ⟨.app, hd, st, nv⟩ 2) (st 2).ρ :=
    fun _ _ _ _ _ _ => and_congr (and_congr_left' (by rw [if_pos (by rfl)]; rfl)) Iff.rfl
  obtain ⟨_ | _ | _, hd, st, nv⟩ := x
  · exact (a1 h Γ s hd st nv).trans (a1 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
  · exact (a2 h Γ s hd st nv).trans (a2 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
  · exact (a3 h Γ s hd st nv).trans (a3 (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) hd st nv).symm
theorem last_eq (h Γ s id) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.last id = lst id := by cases id <;> rfl
noncomputable def ps : Mt → Cg T → Finset ℕ | .one => (n1 T V fun _ => 0).pos | .grp => (tp T V w0 r).pos | .app => (ap T V w0).pos
theorem pos_eq (h Γ s id) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.pos id = ps T V w0 r id := by cases id <;> rfl
theorem chk_iff (h Γ s) (x : (bytes (car T V)).Rec) (b) : (framed (kit T V w0 r h Γ s) (std T V).w).sys.Check x b ↔
    (∀ i ≤ lst x.id, (x.st i).d = (std T V).w.D h x.id (b.τ i)) ∧ (∀ p ∈ ps T V w0 r x.id (x.st (lst x.id)).ρ, (b.path p).length = (R0 T V w0 r).depth x.id ∧
      climbH h ((std T V).w.encNode x.id) 0 (h ((std T V).w.encLeaf x.id (b.salt p, b.col p))) p (b.path p) = (R0 T V w0 r).cap x.id b.rt p) ∧
    (framed (R0 T V w0 r) (std T V).w).sys.Accepts x b b.col := by
  rw [← acc_iff T V w0 r h Γ s, Sys.Check, Sys.rpos, last_eq, pos_eq]
theorem SK_eq : SK T V w0 r = S0 T V w0 r := rfl
/-- Check does not see the change of weights or slices. -/
theorem check_iff {x : (bytes (car T V)).Rec} {b : (bytes (car T V)).Body} :
    (framed (R0 T V w0 r) (std T V).w).sys.Check x b ↔ (sys T V w0 r).Check x b := by
  have a := chk_iff T V w0 r (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) x b
  have c := chk_iff T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r) x b
  simp only [D_eq (std T V) (mix_eq T V), climb_eq (std T V) (mix_eq T V), leaf_eq (std T V) (mix_eq T V)] at a
  exact a.trans c.symm
section
variable (Tw : WideNodeRig.Rig B K' K ι) (x2) (e : T.toRig = low Tw x2) (hR : (R0 T V w0 r).h = hB Tw.sy Tw.P.p)
include e in
theorem knot (pn) : WideNodeRig.Rig.Knot (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) pn .one 402 ((S0 T V w0 r).kind .one) id ((S0 T V w0 r).slice .one) := by
  obtain ⟨T, κ1, sp, out, s0, g233, cs, dL, p, sz, Z, ord, Pk, Fk, hm⟩ := T
  dsimp only at e
  subst e
  let T : Full B K' K1 K ι E Gc Gs Cs Sp Tg := ⟨low Tw x2, κ1, sp, out, s0, g233, cs, dL, p, sz, Z, ord, Pk, Fk, hm⟩
  refine WideNodeRig.Rig.Knot.o31 (C := car T V) (T := Tw) (x := x2) (S := framed (SK T V w0 r) (std T V).w) (id := Mt.one) id (fun z : K × ℕ => z.1) (fun _ _ => gam T V w0 r) T.κ1 (fun z : Cg T => z.1.1.2) ?_ ?_ ?_ ?_
  · exact fun _ _ => rfl
  · exact ⟨rfl, rfl, le_rfl⟩
  · have s := halves (halves T.onto).1
    have t1 := halves s.2; have t2 := halves t1.2; have t3 := halves t2.2
    exact ⟨unif_map (unif_of t1.1) fun _ => rfl, unif_map (unif_of t2.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl,
      unif_map (unif_of (halves t3.1).1) fun _ => rfl, unif_map (unif_of (halves t3.2).1) fun _ => rfl, unif_map (unif_of (halves t3.2).2) fun _ => rfl⟩
  · obtain ⟨s, e, -⟩ := sl_spec T V w0 r
    exact fun hd c _ => ⟨pair T V w0 r, 0, 0, gam_def T V w0 r, fun _ => ⟨_, s, e, fun _ _ x _ => x⟩⟩
include e in
theorem parsed : WideNodeRig.Rig.Parsed (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb (S0 T V w0 r).slice
  | .one => .inr (knot T V w0 r Tw x2 e hR True) | .grp => .inl rfl | .app => .inl rfl
noncomputable def press (h Γ s) (x : Hd V) (pc : Wd 112) :
    Press (C := car T V) T.σ (Q T V) (kit T V w0 r h Γ s) (std T V).w T.Pk T.Fk fun k z => (w0, k, z) :=
  ⟨.app, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, fun _ => x, fun _ => pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
theorem pay (k : r.Holds) : (framed (S0 T V w0 r) (std T V).w).Pay r .grp (tp T V w0 r) KitInstances.ρ0 := by
  have t := halves (halves (halves T.onto).2).1
  have t2 := halves t.2
  have t3 := halves t2.2
  exact ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_map (unif_of t.1) fun _ => rfl, unif_of Prod.snd_surjective,
      fun _ _ => ⟨unif_map (unif_of t3.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl, unif_map (unif_of t3.1) fun _ => rfl⟩,
      unif_map (unif_of (halves t3.2).1) fun _ => rfl, unif_map (unif_of (halves t3.2).2) fun _ => rfl⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, (card_singleton _).trans_le (by decide)⟩, fun _ _ _ h => ⟨fun i => (h i).symm, rfl⟩⟩
theorem appr : ∃ X : Signer (bytes (car T V)) B, (framed (S0 T V w0 r) (std T V).w).Appr .app X := by
  obtain ⟨a, -, w, -⟩ := (exQ T V).choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact Press.built (C := car T V) (press T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r) (r0 T V w0).hd ⟨zero 112, zero_len _⟩)
    T.ord.choose_spec a ⟨w1.symm ▸ unif_map (unif_of s.1) fun _ => rfl, (Prod.mk.inj w).1.symm ▸ unif_map (unif_of (halves s.2).1) fun _ => rfl,
      (Prod.mk.inj w).2.symm ▸ unif_map (unif_of (halves s.2).2) fun _ => rfl⟩ ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id
include e in
theorem both (k : r.Holds) (K0 : 402 + 1 ≤ r.K) : WideNodeRig.Rig.Both (C := car T V) K1 Tw x2 (std T V) (R0 := R0 T V w0 r) hR (r0 T V w0) T.p
    (framed (SK T V w0 r) (std T V).w) (fun _ => 402) (S0 T V w0 r).kind (S0 T V w0 r).emb r (fun _ _ _ => 8) (· = .app) := by
  have l : ∀ i, (framed (SK T V w0 r) (std T V).w).leaf i ↔ i ≠ .one := leaf T V w0 r (mix T V) (gam T V w0 r) (sl T V w0 r)
  obtain ⟨-, ⟨y1, y2, y3⟩, -⟩ := k.rd.1
  have lo : ∀ i hd c, (framed (SK T V w0 r) (std T V).w).Low i hd c := fun _ _ _ => by simp [Kit.Low, l]
  refine ⟨T.cs, fun (_ : (bytes (car T V)).Rec) (_ : (bytes (car T V)).Body) => (check_iff T V w0 r).1, ?_, ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => by norm_num, fun _ _ _ => (if_pos (lo _ _ _)).symm, fun _ _ _ => rfl, fun _ _ _ L u => ⟨by norm_num, u, ?_⟩,
      fun _ _ _ _ _ => by norm_num, k.wb.2.2.2.2.2.2.1⟩, fun i hd n _ => ⟨by simp; norm_num, fun _ _ => .inl ⟨le_rfl, .grp, rfl, nofun, .inr ⟨.app, rfl, rfl, rfl⟩⟩⟩,
    fun _ _ _ => ⟨by rw [if_pos ⟨.grp, .head _, rfl⟩]; exact ⟨rfl, rfl, rfl, rfl⟩, T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩,
    fun _ => K0, rfl, le_rfl, one_pos⟩
  · rintro (_ | _ | _)
    · exact .inr (.inr ⟨rfl, knot T V w0 r Tw x2 e hR False⟩)
    · exact .inl ⟨nofun, tp T V w0 r, KitInstances.ρ0, {pay T V w0 r k with}⟩
    · exact .inr (.inl ⟨rfl, (appr T V w0 r).imp fun _ a => {a with}⟩)
  · obtain ⟨g, a, rfl, ig, ia⟩ : ∃ g a, L = [g, a] ∧ g.id = .grp ∧ a.id = .app := by
      rcases L with _ | ⟨g, _ | ⟨a, _ | _⟩⟩ <;> simp_all
    simp [l, ig, ia]
end
/-- The device's link, and the ledger's hash is the sponge. -/
structure Dev (ek : Wd 32 ≃ (Fin 32 → E)) : Prop extends GroupKit.Dev T V ek where
  hH : ∀ s, V.H s = hB T.sy T.P.p (31, s)
variable {V}
variable {T} {ek} (dv : Dev T V ek)
noncomputable def reads : Reads ((fm (SK T V w0 r) (std T V).w).heads (framed_is _ _)) V.par where
  enc c := (31, V.enc c)
  G := V.fm
  enc_inj a b x y e := V.enc_inj a b x y (Prod.mk.inj e).2
  h_eq _ _ := dv.hH _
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
  phi _ _ _ _ _ _ _ f := congrArg (parse T.σ.pcw) (f one_lt_two)
variable (T)
noncomputable irreducible_def tr0 := tree (R0 T V w0 r) (std T V).w .grp fun _ => hB T.sy T.P.p ((std T V).w.encLeaf .grp (k0, zs 512))
/-- The body of a group: the header's ports, zero words, zero salts. -/
noncomputable def bg (hd : Hd V) : (bytes (car T V)).Body where
  y := (hd.outer.1, hd.rk.1, some 0)
  rt := ((k1.1 ++ hd.nx.1, 0, 0), (w64 fun j => tr0 T w0 r 10 j).1, 0, List.replicate 3 (s1, 0))
  m i := ((hd.nx.1 ++ zs (Rig.ntG (i - 1)), 0), 0, List.replicate 3 (s1, 0))
  col _ := zs 512
  salt _ := k0
  path j := (List.range 10).map fun i => tr0 T w0 r (0 + i) (j / 2 ^ i ^^^ 1)
theorem shape (hd) : ∀ i, (std T V).w.Shape .grp hd (some 0) ((bg T w0 r hd).τ i)
  | 0 => ⟨rfl, wd_len _, wd_len _, wd_len _, fun _ => ⟨rfl, rfl⟩, by simp [bg, Wire.std], List.drop_left' (wd_len _), rfl⟩
  | i + 1 => ⟨shape hd i, by rw [round_τ (S := sys T V w0 r)]; simp [bg, Wire.std, std, Full.std, Mt.ty, zs_len], fun _ => ⟨rfl, rfl⟩,
      List.take_left' (wd_len _)⟩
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
  rw [tr0_def]; exact tree_climb (R0 T V w0 r) (std T V).w .grp (fun _ => _) n 0 j
theorem fine_grp {hd st nv} (py : Pays T V w0 hd) (d : ∀ i ≤ 6, (st i).d = (std T V).w.D (hB T.sy T.P.p) .grp ((bg T w0 r hd).τ i))
    (g : good T 0 (st 0).ρ) : Fine T V w0 r 0 ⟨.grp, hd, st, nv⟩ (bg T w0 r hd) := by
  refine ⟨fun i l => by rw [d i l]; simp [Wire.D, Std.w, Wire.std, Wire.hb, std, Full.std, Ty.node, Mt.ty], ⟨d, fun j l => ⟨by simp [bg], ?_⟩, ⟨?_, trivial⟩,
    tp_acc T w0 r (t := (bg T w0 r hd).rt) (funext fun | none => if_pos py | some (.inl _) => sub_self _ | some (.inr _) => sub_self _)
      (fun i => (congrArg (rdS T.sy) (List.drop_left' (wd_len _))).trans (rd_zero T.s0 _)) g⟩,
    (G T V w0 r).shows rfl (fun i _ => shape T w0 r hd i) ⟨rfl, fun _ _ => rfl⟩ (fun _ _ _ x => x.2.2.elim) fun q => ⟨zs_len _, nofun⟩⟩
  · have lt : j < 64 * 1024 := by obtain ⟨a, -, rfl⟩ := mem_image.mp l; exact Fin.is_lt _
    refine (tr0_climb T w0 r 10 j).trans ((Equiv.symm_apply_eq _).mpr (funext fun o => Eq.trans (congrArg (rdS T.sy _) ?_)
      (rd_tops (fun j : Fin 64 => tr0 T w0 r 10 j) ⟨j / 1024, by omega⟩ o))).symm
    show _ = j / 1024 * 32 + o; omega
  · show (std T V).w.Shape .grp hd (if (R0 T V w0 r).leaf .grp then some 0 else none) _
    rw [if_pos (by rfl)]
    exact shape T w0 r hd 6
include dv in
/-- The device's approval: ba ρ is its body for the coins ρ. -/
theorem plays_app (x : Hd V) (k z : Wd 32) : ∃ ba : (ℕ → Cg T) → (bytes (car T V)).Body,
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (ba ρ).τ i = (ba ρ').τ i) ∧ (∀ ρ ρ', (ba ρ).col = (ba ρ').col ∧ (ba ρ).salt = (ba ρ').salt ∧ (ba ρ).path = (ba ρ').path) ∧
    (∀ ρ, (ba ρ).y.2.1 = (T.σ.pcw (V.par.Lk k (V.Fk z))).1) ∧ ∀ st nv, (∀ i ≤ 2, (st i).d = (std T V).w.D (hB T.sy T.P.p) .app ((ba fun i => (st i).ρ).τ i)) →
      Fine T V w0 r 1 ⟨.app, x, st, nv⟩ (ba fun i => (st i).ρ) := by
  obtain ⟨v, hv, -⟩ := (Circ.link_iff T.ord.choose_spec T.Pk T.Fk (mu (C := car T V) V.hm) (T.σ.pc (C := car T V)) x
    ([], (T.σ.pcw (V.par.Lk k (V.Fk z))).1, some 0)).2 dv.dj (ek k) (ek z) ((parse_eq _ _).trans (by rw [← dv.hP, ← dv.hF]; rfl))
  let U := press T V w0 r (hB T.sy T.P.p) (fun _ => 0) (fun _ _ _ => b0 T V) x (T.σ.pcw (V.par.Lk k (V.Fk z)))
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
  refine ⟨fun i l => by rw [d i l]; simp [Wire.D, Std.w, Wire.std, Wire.hb, std, Full.std, Ty.node, Mt.ty], U.check ⟨le_rfl, rfl⟩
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
end MergedToy.OnCells
