import PayingToy.LedgerJoin
/-! A kit of group and approval on any H. TOY: the header of a group holds its witness in clear and the one-bit equation is
solvable iff that witness meets the ledger's relation at the ports. The approval is the device. -/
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
/-- Six words as ports. -/
def un (t : Fin 6 → Wd 64) : Ports (Wd 64) := ⟨fun j => t (if j = 0 then 0 else 1), fun j => t (if j = 0 then 2 else 3), t 4, t 5⟩
def w6 : (Fin 6 → Wd 64) ↪ Wd (6 * 64) := rep (.refl _) (.refl _)
/-- Strings of another length read as q0. -/
noncomputable def port (q0 : Ports (Wd 64)) : Str → Ports (Wd 64) := Function.extend (fun t => (w6 t).1) un fun _ => q0
theorem port_w6 (q0 t) : port q0 (w6 t).1 = un t := (Subtype.val_injective.comp w6.injective).extend_apply _ _ t
theorem port_nil (q0) : port q0 [] = q0 := Function.extend_apply' _ _ _ fun ⟨t, e⟩ => by
  have := congrArg List.length e; rw [wd_len] at this; cases this
/-- Statement, number of the sheaf, witness, nx or m. -/
def Hd (V : Side K) (m : ℕ) := {z : V.par.Stmt × ℕ × V.par.Wit × Wd 32 // (m + 1) * z.2.1 < groups z.1.f.sd.n}
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K) (m : ℕ)
noncomputable abbrev car : Car :=
  {T.car with
    Ty := Bool, Hd := Hd V m, Sl := Fin (m + 1), Cl := ℕ, Wit := V.par.Wit × (Fin 32 → E) × (Fin 32 → E), finSl := inferInstance}
def std : Std (car T V m) := ⟨fun _ => false, V.fill, 0, fun b i => 32 + 2 * (bif b then Rig.ntG i else Rig.ntA i), fun _ _ => [], 0,
  fun b => bif b then 384 else 0, fun _ => 112, fun _ => 4096, fun b => bif b then 1024 else 354, fun b => bif b then 3 else 0,
  fun _ c => c.elim 0 (·.1), fun hd => hd.1.2.2.2, 0⟩
def no (hd : Hd V m) (c : Option (Fin (m + 1))) : ℕ := (m + 1) * hd.1.2.1 + c.elim 0 (·.1)
noncomputable abbrev Zf := Circ.link T.Pk T.Fk (mu (C := car T V m) V.hm) (T.σ.pc (C := car T V m))
theorem exQ : ∃ Q : T.p.Reading 4096 7 (car T V m).Hd (bytes (car T V m)).Port Unit Unit T.Cg, T.p.Lays Q.Yf (Zf T V m) ∧
    (Q.w1, Q.w2, Q.w3) = ((·.2.2.1), (·.2.2.2.1), (·.2.2.2.2)) := by
  choose G ok h1 h2 h3 h4 using fun hd q => exists_forms T.p.hE T.p.hB (Zf T V m hd q) (T.p.Y0 7) rfl T.p.hj T.p.hθ (fun z => .inl z.1)
    (fun z => if z.2 then 1 else T.p.θ + algebraMap E B (Algebra.trace E B T.p.θ)) (T.σ.pc (C := car T V m) q)
  exact ⟨⟨fun hd q => (G hd q).lay (Zf T V m hd q) (T.p.Y0 7), _, _, _, fun hd q => Forms.split _ _ _, 0, _, _, _, 0, 0⟩,
    fun hd q w => ((ok hd q).rel T.p.hE w).trans (by rw [h2, h3]; rfl), rfl⟩
noncomputable def Q := (exQ T V m).choose
noncomputable abbrev W := T.σ.reading (C := car T V m) (Q T V m)
variable (q0 : Ports (Wd 64)) (w0 : V.par.Wit) (r : NRow)
/-- The ledger's relation, in range, at the ports of y. -/
def Pays (hd : Hd V m) (y : (bytes (car T V m)).Port) (w : V.par.Wit) : Prop :=
  Rel hd.1.1 (no V m hd y.2.2) (port q0 y.1) (T.σ.pc (C := car T V m) y) w ∧ w.Rng hd.1.1.f
noncomputable abbrev tp : Tip (bytes (car T V m)) F2 B :=
  {T.tip (C := car T V m) (·.2.1) 0 (fun _ => (w0, 0)) r.e with
    n := fun hd y => ClaimLayer.toy F2 (some 0, 0) 0 (if Pays T V m q0 hd y hd.1.2.2.1 then 0 else T.τ)
    cr := fun _ _ _ ρ => ρ.2.1.2.2.1
    wit := fun hd _ => (hd.1.2.2.1, 0)}
noncomputable abbrev ap := (T.p.ap (S := bytes (car T V m)) T.Pk T.Fk (Q T V m).Yf (W T V m).col (Q T V m).w1 (Q T V m).w2 (Q T V m).w3
  (W T V m).mR (W T V m).my (W T V m).mT (W T V m).mW fun k z => (w0, k, z)).lf
def k0 : Wd 32 := ⟨zero 32, zero_len _⟩
def b1 : (bytes (car T V m)).Body := ⟨default, default, default, default, fun _ => k0, default⟩
def w64 : (Fin 64 → Wd 64) ↪ Wd (64 * 64) := rep (.refl _) (.refl _)
noncomputable abbrev kit : Kit (bytes (car T V m)) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dN.x1 * (63 + 1), r.dN.x2 * (402 + 1), r.dN.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dN.s1, r.dN.s2, r.dN.s3)
  kind b := .inl (bif b then (tp T V m q0 w0 r).lf else ap T V m w0)
  ℓ b := bif b then 65536 else 1024
  depth b := bif b then 10 else 4
  slots b := bif b then univ else {0}
  pick b nv := bif b then Function.invFun (T.zz (m + 1)) (nv 0) else 0
  types _ _ _ := []
  allowed _ _ := True
  rule _ _ _ _ := False
  fmt _ _ _ _ _ _ _ := True
  nm _ _ := default
  b b := bif b then bL else 0
  law b := T.law (Full.ty b)
  h x := V.H x.2
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap b rt i := parse w64 rt.2.1 (Fin.ofNat 64 (i / bif b then 1024 else 16))
  D _ _ _ := ([], 0, 0)
  ε b := bif b then εL else εA
  Rel b hd y w := bif b then Pays T V m q0 hd y w.1 else
    T.σ.pc (C := car T V m) y = T.Pk.fn w.2.1 + full (mu (C := car T V m) V.hm hd) (T.Fk.fn w.2.2)
  w0 := (w0, 0)
  emb _ := id
  en := id
  ev _ _ := 0
  slice _ _ _ _ _ _ := b1 T V m
  φ _ _ _ _ _ _ := True
  α _ _ _ := 0
  Ψ _ _ _ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
noncomputable abbrev fkit := framed (kit T V m q0 w0 r) (std T V m).w
noncomputable def press (x : Hd V m) (pc : Wd 112) :
    Press (C := car T V m) T.σ (Q T V m) (kit T V m q0 w0 r) (std T V m).w T.Pk T.Fk fun k z => (w0, k, z) :=
  ⟨false, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, fun _ => x, fun _ => pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
variable (k : r.Holds) (m7 : m ≤ 7)
include k m7
theorem pay : (fkit T V m q0 w0 r).Pay r true (tp T V m q0 w0 r) KitInstances.ρ0 := by
  have s := halves (halves (halves T.onto).2).1
  have s2 := halves s.2
  have s3 := halves s2.2
  refine ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := car T V m) (·.2.1) 0 (fun _ => (w0, 0)) r.e).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_of s.1, unif_of s2.1,
      fun _ _ => ⟨unif_of s3.1, unif_of s3.1, unif_of s3.1⟩, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, (card_fin _).trans_le (by omega)⟩, fun hd y w h => by_contra fun n => ?_⟩
  refine (fun (c : F2) (e : algebraMap F2 K c = T.τ) => ?_) _ ((h ()).trans (if_neg n))
  fin_cases c
  exacts [T.τ_out 0 ((map_zero _).trans ((map_zero _).symm.trans e)), T.τ_out 1 ((map_one _).trans ((map_one _).symm.trans e))]
theorem built (x : Hd V m) {R0 : Kit (bytes (car T V m))} {Z : Sponge B K (Fin 4)} (Y : Bytes R0.sys Z) :
    (fkit T V m q0 w0 r).Built K' K1 Y r (fun _ _ _ => 0) (· = false) := by
  have l : ∀ i, (fkit T V m q0 w0 r).leaf i := fun _ => rfl
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  obtain ⟨a, w⟩ := (exQ T V m).choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, Bool.rec (.inr (.inl ⟨rfl, Press.built (C := car T V m) (press T V m q0 w0 r x ⟨zero 112, zero_len _⟩) T.ord.choose_spec a
      ⟨w1.symm ▸ unif_of s.1, (Prod.mk.inj w).1.symm ▸ unif_of (halves s.2).1, (Prod.mk.inj w).2.symm ▸ unif_of (halves s.2).2⟩
      ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id⟩)) (.inl ⟨nofun, _, _, pay T V m q0 w0 r k m7⟩),
    ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => le_rfl, fun _ _ _ => (if_pos nofun).symm, fun _ _ _ => (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (mul_zero _)))).symm, fun _ _ _ _ => False.elim,
      fun i _ _ n => absurd (l i) n, k.wb.2.2.2.2.2.2.1⟩, fun i _ n => absurd (l i) n, fun _ _ _ => ⟨by rw [if_neg nofun]; exact ⟨rfl, rfl, rfl, rfl⟩,
      T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩, fun i n => absurd (l i) n, rfl, le_rfl, one_pos⟩
omit k m7
/-- The ledger's link and key map are the device's circuit. -/
structure Dev (ek : Wd 32 ≃ (Fin 32 → E)) : Prop where
  hP : ∀ k, V.Pk k = T.Pk.fn (ek k)
  hF : ∀ z, V.rd (V.Fk z) = T.Fk.fn (ek z)
  dj : Disjoint T.Pk.A T.Fk.A
variable {T V} {ek} (dv : Dev T V ek)
noncomputable def reads : Reads ((fm (kit T V m q0 w0 r) (std T V m).w).heads (framed_is _ _)) V.par where
  enc c := (31, V.enc c)
  G := V.fm
  enc_inj a b x y e := V.enc_inj a b x y (Prod.mk.inj e).2
  h_eq _ _ := rfl
  stm hd := hd.1.1
  no := no V m
  port := port q0
  pc := T.σ.pc (C := car T V m)
  wit := (·.1)
  w0 := (w0, 0)
  typed id _ _ := id = true
  rows := by
    rintro _ hd c y t w ch ms x - rfl e f ⟨a, b⟩
    obtain rfl : y.2.2 = c := f.1.1
    exact ⟨a, by have := b.ins; rwa [e] at this, b.nums⟩
  appr := (· = false)
  msg hd := hd.1.2.2.2
  appr_leaf _ _ := rfl
  arows := by rintro _ hd y w rfl e; exact (Side.arows _ ek ek dv.hP dv.hF _).2 ⟨w.2.1, w.2.2, e⟩
  phi _ _ _ _ _ _ _ _ := rfl
end GroupKit
