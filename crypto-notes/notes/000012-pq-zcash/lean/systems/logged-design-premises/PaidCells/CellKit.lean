import MergedToy.PinLeaves
import Checks.ReadBounds
/-! A kit of a group and the device's approval on the sponge, with no node. TOY: the header of a group holds its ports in clear; the group's equations
say that the ports under the digest are these and that one fixed witness w0 meets the ledger's relation at them. No witness row is read. -/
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
inductive Mt | grp | app
noncomputable instance : Fintype Mt := ⟨{.grp, .app}, fun x => by cases x <;> simp⟩
def Mt.ty : Mt → Ty | grp => .grp | app => .app
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K)
/-- nx or m; a group's statement, number and ports. -/
structure Hd where
  nx : Wd 32
  x : V.par.Stmt
  g : ℕ
  outer : Wd 256
  rk : Wd 112
noncomputable abbrev car : Car :=
  {T.car with
    Ty := Mt, Hd := Hd V, Sl := Fin 1, Cl := ℕ, Chal := Cg T, Wit := V.par.Wit × (Fin 32 → E) × (Fin 32 → E)
    finSl := inferInstance, finChal := inferInstance, inhChal := inferInstance}
def std : Std (car T V) := ⟨fun _ => false, T.std.fill, 0, fun i => T.std.lM i.ty, fun _ _ => [], 0, fun i => T.std.lO i.ty,
  fun i => T.std.lI i.ty, fun i => T.std.lC i.ty, fun i => T.std.lS i.ty, fun i => T.std.dep i.ty, 0, (·.nx), 0⟩
theorem fl (m) : (std T V).fl m = 68 * ((m + 71) / 68) := T.fl m
noncomputable abbrev Zf := Circ.link T.Pk T.Fk (mu (C := car T V) V.hm) (T.σ.pc (C := car T V))
theorem exQ : ∃ Q : T.p.Reading 4096 7 (car T V).Hd (bytes (car T V)).Port Unit Unit (Cg T), T.p.Lays Q.Yf (Zf T V) ∧ (∀ hd, Q.c hd = T.σ.pc) ∧
    (Q.w1, Q.w2, Q.w3) = ((·.1.2.2.1), (·.1.2.2.2.1), (·.1.2.2.2.2)) ∧ ∀ hd q, (Q.Yf hd q).co = (Q.Yf hd default).co ∧
      (Q.Yf hd q).cc = (Q.Yf hd default).cc ∧ Q.kq hd q = Q.kq hd default ∧ Q.cq hd q = Q.cq hd default := by
  obtain ⟨G, ok, -⟩ := exists_forms T.p.hE T.p.hB T.Z (T.p.Y0 7) rfl T.p.hj T.p.hθ (fun z => .inl z.1) 0 0
  have s := fun hd q => (Circ.claims_exist T.Pk T.Fk (T.σ.pc (C := (car T V)) q) (mu (C := (car T V)) V.hm hd)).choose_spec.choose_spec
  have c0 : ∀ hd q i, ((Zf T V) hd q).c0 i = ((Zf T V) hd default).c0 i + T.σ.pc (C := (car T V)) default i - T.σ.pc q i := fun hd q i => by
    have a := s hd q 0 i; have b := s hd default 0 i
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at a b
    exact a.trans (congrArg (· - _) (eq_sub_iff_add_eq.mp b).symm)
  let wt := fun hd i (o : Option _) => o.elim (((Zf T V) hd default).c0 i + T.σ.pc (C := (car T V)) default i) (((Zf T V) hd default).ca i)
  refine ⟨⟨T.p.closed (Zf T V) G.la wt (fun _ o => o.elim 1 0) (fun o v => if o = some v then 1 else 0) T.σ.pc, _, _, _,
    fun hd q => Forms.split _ _ _, 0, _, _, _, 0, 0⟩, T.p.lays_closed _ _ _ _ _ _ (fun _ _ => ok.lin) (fun hd q i => (c0 hd q i).trans (by simp [wt]))
      fun hd q i v => ?_, fun _ => rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have a := s hd q (Pi.single v 1) i; have b := s hd default (Pi.single v 1) i
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true] at a b
  simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
  have c := c0 hd q i
  change ((Zf T V) hd q).c0 i + ((Zf T V) hd q).ca i v = _ at a
  change ((Zf T V) hd default).c0 i + ((Zf T V) hd default).ca i v = _ at b
  show _ = ((Zf T V) hd default).ca i v
  linear_combination a - b - c
noncomputable def Q := (exQ T V).choose
noncomputable abbrev W := T.σ.reading (C := car T V) (Q T V)
variable (w0 : V.par.Wit) (r : NRow)
/-- The fixed witness meets the ledger's relation, in range, at the header's ports. -/
def Pays (hd : Hd V) : Prop := Rel hd.x hd.g (port4 T.sy hd.outer.1) (parse T.σ.pcw hd.rk.1) w0 ∧ w0.Rng hd.x.f
noncomputable def tgt (hd : Hd V) (y : (bytes (car T V)).Port) : Eqs → K
  | none => if Pays T V w0 hd then 0 else 1
  | some (.inl i) => gap T y.1 hd.outer.1 i
  | some (.inr i) => gap T y.2.1 hd.rk.1 i
noncomputable abbrev tp : Tip (bytes (car T V)) F2 B :=
  {T.tip (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e with
    I := Eqs, V' := Eqs, fI := inferInstance, fV' := inferInstance
    n := fun hd y => pin _ _ (tgt T V w0 hd y)
    c2 := (·.2)
    cr := fun _ _ _ ρ => ρ.1.2.1.2.2.1
    wit := fun _ _ => (w0, 0)}
noncomputable abbrev ap := (T.p.ap (S := bytes (car T V)) T.Pk T.Fk (Q T V).Yf (W T V).col (Q T V).w1 (Q T V).w2 (Q T V).w3
  (W T V).mR (W T V).my (W T V).mT (W T V).mW fun k z => (w0, k, z)).lf
noncomputable def law : Mt → ℕ → Law (Cg T)
  | .grp, 1 => lawOf (·.2)
  | i, n => (T.law i.ty n).map (·, 0)
def b0 : (bytes (car T V)).Body := ⟨default, default, default, default, fun _ => ⟨zero 32, zero_len _⟩, default⟩
noncomputable abbrev kit : Kit (bytes (car T V)) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dN.x1 * (63 + 1), r.dN.x2 * (402 + 1), r.dN.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dN.s1, r.dN.s2, r.dN.s3)
  kind | .grp => .inl (tp T V w0 r).lf | .app => .inl (ap T V w0)
  ℓ | .app => 1024 | _ => 65536
  depth | .app => 4 | _ => 10
  slots _ := {0}
  pick _ _ := 0
  types _ _ _ := []
  allowed _ _ := True
  rule _ _ _ _ := False
  fmt _ _ _ _ _ _ _ := True
  nm _ _ := default
  b | .grp => bL | .app => 0
  law := law T
  h := hB T.sy T.P.p
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap | .grp => T.capL (C := car T V) 1024 | .app => T.capL (C := car T V) 16
  D _ _ _ := ([], 0, 0)
  ε | .grp => εL | .app => εA
  Rel id hd q w := match id with
    | .grp => (∀ i, tgt T V w0 hd q i = 0) ∧ w.1 = w0
    | .app => T.σ.pc (C := car T V) q = T.Pk.fn w.2.1 + full (mu (C := car T V) V.hm hd) (T.Fk.fn w.2.2)
  w0 := (w0, 0)
  emb _ := id
  en := id
  ev _ _ := 0
  slice _ _ _ _ _ _ := b0 T V
  φ _ _ _ _ _ _ := True
  α _ _ _ := 0
  Ψ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
theorem isG : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r) .grp (tp T V w0 r).lf 1024 128 512 Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isA : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r) .app (ap T V w0) 16 0 177 Rig.ntA :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
noncomputable abbrev gN := (isG T V w0 r).lf ⊥ (fun ρ => T.dL.en ρ.1.2.1.2.2.2.2) (fun _ => T.dL.en_inj _) fun ρ p => mem_image.trans
  ⟨fun ⟨_, m, e⟩ => by obtain ⟨q, rfl⟩ := (T.dL.all _ _).mp m; exact ⟨q, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _).symm.trans e⟩,
    fun ⟨q, e⟩ => ⟨_, (T.dL.all _ _).mpr ⟨q, rfl⟩, (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _).trans e⟩⟩
noncomputable def gx (i j : ℕ) : (Option ((gN T V w0 r).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥)) → B) →ₗ[B] ℕ → B :=
  segL fun m => some (.inl ((gN T V w0 r).ex i j m))
noncomputable def gE : (tp T V w0 r).toSeven.Enc (gates T.N0) (Option ((gN T V w0 r).X ⊕ Fin 40 × (Fin 16 ⊕ Dat 512 ⊥))) (Fin 40) Unit where
  η := pI T.κ 0 640 ∘ₗ gx T V w0 r 1 0
  v := pI T.κ 0 (1623 + 1) ∘ₗ gx T V w0 r 5 0
  v₀ := pI T.κ 1624 (1623 + 1) ∘ₗ gx T V w0 r 5 0
  P i := pI T.κ 0 (0 + 1) ∘ₗ gx T V w0 r (i + 2) 0
  z := pI (fun _ : Fin 1 => 1) 0 (7007 + 1) ∘ₗ gx T V w0 r 6 0
  col q w := some (.inr (q, .inr ⟨Rig.wn w, _root_.id⟩))
  y hd
    | none => (0, if Pays T V w0 hd then 0 else 1)
    | some (.inl i) => (el T.κ (8 * i) ∘ₗ gx T V w0 r 0 2, -el T.κ (8 * i) (rdS T.sy hd.outer.1))
    | some (.inr i) => (el T.κ (8 * i) ∘ₗ gx T V w0 r 0 3, -el T.κ (8 * i) (rdS T.sy hd.rk.1))
  dP _ _ _ _ := pI_le
  dv _ := ⟨po_lt (Nat.lt_succ_self 1623) _, po_lt (Nat.lt_succ_self 1623) _⟩
  dz := Rig.dz_of (tp T V w0 r).toSeven (po_lt (by decide : 7007 < 7008)) rfl rfl T.rK
  same _ _ := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  gt _ := plain _ 0 fun _ _ _ _ => rfl
  es ρ := T.dL.st ρ.1.2.1.2.2.2.2
  es_eq _ := T.dL.all _
theorem gR {x u ys b} (e : x.id = .grp) (s : ((gN T V w0 r).lay rfl).Shows x u ys b) : (gE T V w0 r).Reads x (opt _ u) b := by
  obtain ⟨-, m, c⟩ := (isG T V w0 r).acc e s
  have t : ∀ i < 6, T.txt (C := car T V) (b.m (i + 1)) = gx T V w0 r (i + 1) 0 (opt _ u) := fun i l => (congrArg (rdS T.sy) (m i l)).trans
    (rd_seg T.sy (opt _ u) fun m => some (.inl ((gN T V w0 r).ex (i + 1) 0 m)))
  have y := fun j => rd_seg T.sy (opt _ u) fun m => some (.inl ((gN T V w0 r).ex 0 j m))
  refine ⟨?_, comp_eq (t 0 (by decide)), ⟨comp_eq (t 1 (by decide)), comp_eq (t 2 (by decide)),
    comp_eq (t 3 (by decide))⟩, ⟨comp_eq (t 4 (by decide)), comp_eq (t 4 (by decide))⟩, comp_eq (t 5 (by decide)),
    fun q => funext fun w => (congrArg (fun i => rdS T.sy (b.col i) (Rig.wn w)) (T.tip_ix (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e _)).trans ?_⟩
  · rintro (_ | i | i)
    · exact (zero_add _).symm
    · exact (sub_eq_add_neg _ _).trans (congrArg (· + _) (comp_eq ((congrArg (fun y => rdS T.sy y.1) s.y).trans (y 2))))
    · exact (sub_eq_add_neg _ _).trans (congrArg (· + _) (comp_eq ((congrArg (fun y => rdS T.sy y.2.1) s.y).trans (y 3))))
  refine (congrArg (rdS T.sy · _) (c q)).trans ((congrFun (rd_seg T.sy u _) _).trans ?_)
  rw [segL, LinearMap.pi_apply, dif_pos ⟨(Rig.wn w).2, _root_.id⟩]; rfl
noncomputable def G : T.Grp (C := car T V) (std T V) (R := kit T V w0 r) rfl .grp :=
  { gN T V w0 r with
    Z := (tp T V w0 r).toSeven
    e := gE T V w0 r
    τ1 := T.tip_τ (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e
    kb := (T.G r).kb
    ker := (T.G r).ker
    qn := .refl _
    pc := rfl
    acc x u ys b e s := ⟨gR T V w0 r e s, ((isG T V w0 r).acc e s).1⟩
    own _ _ _ _ n := absurd rfl n }
noncomputable def Ap : T.App (C := car T V) (std T V) (R := kit T V w0 r) rfl (W T V) .app :=
  Rig.app (isA T V w0 r) T.sz T.s0 (exQ T V).choose_spec.2.1 (exQ T V).choose_spec.2.2.2 (T.Ap r).prod
noncomputable def press (x : Hd V) (pc : Wd 112) :
    Press (C := car T V) T.σ (Q T V) (kit T V w0 r) (std T V).w T.Pk T.Fk fun k z => (w0, k, z) :=
  ⟨.app, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, fun _ => x, fun _ => pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
theorem pay (k : r.Holds) : (framed (kit T V w0 r) (std T V).w).Pay r .grp (tp T V w0 r) KitInstances.ρ0 := by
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
theorem built (k : r.Holds) (x : Hd V) {R0 : Kit (bytes (car T V))} {Z : Sponge B K (Fin 4)} (Y : Bytes R0.sys Z) :
    (framed (kit T V w0 r) (std T V).w).Built K' K1 Y r (fun _ _ _ => 0) (· = .app) := by
  have l : ∀ i, (framed (kit T V w0 r) (std T V).w).leaf i := fun i => by cases i <;> rfl
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  obtain ⟨a, -, w, -⟩ := (exQ T V).choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  refine ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, ?_,
    ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => le_rfl, fun _ _ _ => (if_pos nofun).symm, fun _ _ _ => (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (mul_zero _)))).symm, fun _ _ _ _ => False.elim,
      fun i _ _ n => absurd (l i) n, k.wb.2.2.2.2.2.2.1⟩, fun i _ n => absurd (l i) n, fun _ _ _ => ⟨by rw [if_neg nofun]; exact ⟨rfl, rfl, rfl, rfl⟩,
      T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩, fun i n => absurd (l i) n, rfl, le_rfl, one_pos⟩
  rintro (_ | _)
  · exact .inl ⟨nofun, _, _, pay T V w0 r k⟩
  · exact .inr (.inl ⟨rfl, Press.built (C := car T V) (press T V w0 r x ⟨zero 112, zero_len _⟩)
      T.ord.choose_spec a ⟨w1.symm ▸ unif_map (unif_of s.1) fun _ => rfl, (Prod.mk.inj w).1.symm ▸ unif_map (unif_of (halves s.2).1) fun _ => rfl,
        (Prod.mk.inj w).2.symm ▸ unif_map (unif_of (halves s.2).2) fun _ => rfl⟩ ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id⟩)
end PaidCells
