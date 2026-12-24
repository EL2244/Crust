import PayingToy.PaidJoin
/-! The kit of PayingToy, on headers that do not depend on the drawn constants and on any hash. TOY: a header holds its statement and witness in clear. -/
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
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (Hd : Type)
noncomputable abbrev car : Car :=
  {T.car with Ty := Bool, Hd := Hd × Wd 32, Sl := Fin 1, Cl := ℕ, Wit := Hd × (Fin 32 → E) × (Fin 32 → E), finSl := inferInstance}
def std : Std (car T Hd) := ⟨fun _ => false, PayingToy.fill, 0, fun b i => 32 + 2 * (bif b then Rig.ntG i else Rig.ntA i), fun _ _ => [], 0,
  fun b => bif b then 384 else 0, fun _ => 112, fun _ => 4096, fun b => bif b then 1024 else 354, fun b => bif b then 3 else 0,
  fun _ _ => 0, (·.2), 0⟩
variable (V : Side K)
noncomputable abbrev Zf := Circ.link T.Pk T.Fk (mu (C := car T Hd) V.hm) (T.σ.pc (C := car T Hd))
theorem exQ : ∃ Q : T.p.Reading 4096 7 (car T Hd).Hd (bytes (car T Hd)).Port Unit Unit T.Cg, T.p.Lays Q.Yf (Zf T Hd V) ∧
    (Q.w1, Q.w2, Q.w3) = ((·.2.2.1), (·.2.2.2.1), (·.2.2.2.2)) := by
  choose G ok h1 h2 h3 h4 using fun hd q => exists_forms T.p.hE T.p.hB (Zf T Hd V hd q) (T.p.Y0 7) rfl T.p.hj T.p.hθ (fun z => .inl z.1)
    (fun z => if z.2 then 1 else T.p.θ + algebraMap E B (Algebra.trace E B T.p.θ)) (T.σ.pc (C := car T Hd) q)
  exact ⟨⟨fun hd q => (G hd q).lay (Zf T Hd V hd q) (T.p.Y0 7), _, _, _, fun hd q => Forms.split _ _ _, 0, _, _, _, 0, 0⟩,
    fun hd q w => ((ok hd q).rel T.p.hE w).trans (by rw [h2, h3]; rfl), rfl⟩
noncomputable def Q := (exQ T Hd V).choose
noncomputable abbrev W := T.σ.reading (C := car T Hd) (Q T Hd V)
/-- How a header reads; ports of malformed strings; a fixed header; the hash. -/
structure Env where
  x : Hd → V.par.Stmt
  w : Hd → V.par.Wit
  q0 : Ports (Wd 64)
  x0 : Hd
  h : Byte × Str → Wd 64
variable {Hd V} (N : Env Hd V) (r : NRow)
/-- The ledger's relation, in range, at the ports of y. -/
def Pays (hd : Hd) (y : (bytes (car T Hd)).Port) (w : V.par.Wit) : Prop :=
  Rel (N.x hd) 0 (port N.q0 y.1) (T.σ.pc (C := car T Hd) y) w ∧ w.Rng (N.x hd).f
noncomputable abbrev tp : Tip (bytes (car T Hd)) F2 B :=
  {T.tip (C := car T Hd) (·.2.1) 0 (fun _ => (N.x0, 0)) r.e with
    n := fun hd y => ClaimLayer.toy F2 (some 0, 0) 0 (if Pays T N hd.1 y (N.w hd.1) then 0 else T.τ)
    cr := fun _ _ _ ρ => ρ.2.1.2.2.1
    wit := fun hd _ => (hd.1, 0)}
noncomputable abbrev ap := (T.p.ap (S := bytes (car T Hd)) T.Pk T.Fk (Q T Hd V).Yf (W T Hd V).col (Q T Hd V).w1 (Q T Hd V).w2 (Q T Hd V).w3
  (W T Hd V).mR (W T Hd V).my (W T Hd V).mT (W T Hd V).mW fun k z => (N.x0, k, z)).lf
variable (Hd) in
def b1 : (bytes (car T Hd)).Body := ⟨default, default, default, default, fun _ => k0, default⟩
noncomputable abbrev kit : Kit (bytes (car T Hd)) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dN.x1 * (63 + 1), r.dN.x2 * (402 + 1), r.dN.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dN.s1, r.dN.s2, r.dN.s3)
  kind b := .inl (bif b then (tp T N r).lf else ap T N)
  ℓ b := bif b then 65536 else 1024
  depth b := bif b then 10 else 4
  slots _ := {0}
  pick _ _ := 0
  types _ _ _ := []
  allowed _ _ := True
  rule _ _ _ _ := False
  fmt _ _ _ _ _ _ _ := True
  nm _ _ := default
  b b := bif b then bL else 0
  law b := T.law (Full.ty b)
  h := N.h
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap b rt i := parse w64 rt.2.1 (Fin.ofNat 64 (i / bif b then 1024 else 16))
  D _ _ _ := ([], 0, 0)
  ε b := bif b then εL else εA
  Rel b hd y w := bif b then Pays T N hd.1 y (N.w w.1) else
    T.σ.pc (C := car T Hd) y = T.Pk.fn w.2.1 + full (mu (C := car T Hd) V.hm hd) (T.Fk.fn w.2.2)
  w0 := (N.x0, 0)
  emb _ := id
  en := id
  ev _ _ := 0
  slice _ _ _ _ _ _ := b1 T Hd
  φ _ _ _ _ _ _ := True
  α _ _ _ := 0
  Ψ _ _ _ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
noncomputable abbrev fkit := framed (kit T N r) (std T Hd).w
noncomputable def press (x : Hd × Wd 32) (pc : Wd 112) :
    Press (C := car T Hd) T.σ (Q T Hd V) (kit T N r) (std T Hd).w T.Pk T.Fk fun k z => (N.x0, k, z) :=
  ⟨false, rfl, fun _ => rfl, 0, fun _ => rfl, Unit, fun _ => x, fun _ => pc, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by rw [T.sz.1]; rfl⟩
section
variable (k : r.Holds)
include k
theorem pay : (fkit T N r).Pay r true (tp T N r) KitInstances.ρ0 := by
  have s := halves (halves (halves T.onto).2).1
  have s2 := halves s.2
  have s3 := halves s2.2
  refine ⟨rfl, ⟨.head _, k.wb.2.2.2.1, k.wb.2.1, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun e => one_ne_zero ((T.tip_τ (C := car T Hd) (·.2.1) 0 (fun _ => (N.x0, 0)) r.e).symm.trans (LinearMap.congr_fun e 1)), ⟨by simp, by convert T.dL.near⟩,
    fun _ _ _ => ⟨(card_singleton _).trans_le (by decide), Nat.zero_le _⟩, ⟨unif_of s.1, unif_of s2.1,
      fun _ _ => ⟨unif_of s3.1, unif_of s3.1, unif_of s3.1⟩, unif_of (halves s3.2).1, unif_of (halves s3.2).2⟩,
    ⟨fun _ _ _ _ e => congrArg Subtype.val (T.pt.symm.injective (finProdFinEquiv.injective (Fin.ext e))), fun _ => Fin.is_lt _⟩,
    ⟨rfl, rfl, le_rfl, (card_singleton _).trans_le (by omega)⟩, fun hd y w h => by_contra fun n => ?_⟩
  refine (fun (c : F2) (e : algebraMap F2 K c = T.τ) => ?_) _ ((h ()).trans (if_neg n))
  fin_cases c
  exacts [T.τ_out 0 ((map_zero _).trans ((map_zero _).symm.trans e)), T.τ_out 1 ((map_one _).trans ((map_one _).symm.trans e))]
theorem built {R0 : Kit (bytes (car T Hd))} {Z : Sponge B K (Fin 4)} (Y : Bytes R0.sys Z) :
    (fkit T N r).Built K' K1 Y r (fun _ _ _ => 0) (· = false) := by
  have l : ∀ i, (fkit T N r).leaf i := fun _ => rfl
  obtain ⟨-, ⟨x1, x2, x3⟩, -⟩ := k.rd.2
  obtain ⟨a, w⟩ := (exQ T Hd V).choose_spec
  obtain ⟨w1, w⟩ := Prod.mk.inj w
  have s := halves (halves (halves T.onto).2).2
  exact ⟨⟨T.p.hB, T.cs.1, T.cs.2, T.p.hL⟩, Bool.rec (.inr (.inl ⟨rfl, Press.built (C := car T Hd) (press T N r (N.x0, k0) ⟨zero 112, zero_len _⟩) T.ord.choose_spec a
      ⟨w1.symm ▸ unif_of s.1, (Prod.mk.inj w).1.symm ▸ unif_of (halves s.2).1, (Prod.mk.inj w).2.symm ▸ unif_of (halves s.2).2⟩
      ⟨rfl, rfl, le_rfl⟩ fun _ _ _ _ => id⟩)) (.inl ⟨nofun, _, _, pay T N r k⟩),
    ⟨(framed_inj _ _).1, (framed_inj _ _).2, fun _ _ => id, fun _ _ _ => id⟩, by simp,
    ⟨k.wb.1, by norm_num, by norm_num, fun _ _ _ => le_rfl, fun _ _ _ => (if_pos nofun).symm, fun _ _ _ => (div_eq_zero_iff.2 (.inl (sub_eq_zero.2 (mul_zero _)))).symm, fun _ _ _ _ => False.elim,
      fun i _ _ n => absurd (l i) n, k.wb.2.2.2.2.2.2.1⟩, fun i _ n => absurd (l i) n, fun _ _ _ => ⟨by rw [if_neg nofun]; exact ⟨rfl, rfl, rfl, rfl⟩,
      T.zz_inj (by omega), T.zz_inj (by omega), T.zz_inj (by omega)⟩, fun i n => absurd (l i) n, rfl, le_rfl, one_pos⟩
end
noncomputable irreducible_def tr0 := tree (kit T N r) (std T Hd).w true fun _ => N.h ((std T Hd).w.encLeaf true (k0, zs 512))
theorem tr0_climb (n j) : climbH N.h ((std T Hd).w.encNode true) 0 (N.h ((std T Hd).w.encLeaf true (k0, zs 512))) j
    ((List.range n).map fun i => tr0 T N r (0 + i) (j / 2 ^ i ^^^ 1)) = tr0 T N r (0 + n) (j / 2 ^ n) := by
  rw [tr0_def]; exact tree_climb (kit T N r) (std T Hd).w true (fun _ => _) n 0 j
/-- The body of a group: its ports, zero words, zero salts, key and siblings. -/
noncomputable def bd (hd : Hd × Wd 32) : (bytes (car T Hd)).Body where
  y := ((w6 (six V (N.x hd.1) 0 (N.w hd.1))).1, (T.σ.pcw (V.par.Lk (N.w hd.1).seat.k (N.w hd.1).seat.Y)).1, some 0)
  rt := ((k0.1 ++ hd.2.1, 0, 0), (w64 fun j => tr0 T N r 10 j).1, 0, List.replicate 3 (z64, 0))
  m i := ((hd.2.1 ++ zs (Rig.ntG (i - 1)), 0), 0, List.replicate 3 (z64, 0))
  col _ := zs 512
  salt _ := k0
  path j := (List.range 10).map fun i => tr0 T N r (0 + i) (j / 2 ^ i ^^^ 1)
theorem shape (hd) : ∀ i, (std T Hd).w.Shape true hd (some 0) ((bd T N r hd).τ i)
  | 0 => ⟨rfl, wd_len _, wd_len _, wd_len _, fun _ => ⟨rfl, rfl⟩, by simp [bd, Wire.std], List.drop_left' (wd_len _), rfl⟩
  | i + 1 => ⟨shape hd i, by rw [round_τ (S := (fkit T N r).sys)]; simp [bd, Wire.std, std, zs_len], fun _ => ⟨rfl, rfl⟩, List.take_left' (wd_len _)⟩
attribute [local irreducible] ClaimLayer.NoRoot in
theorem tp_acc {hd y t} {ms : ℕ → (bytes (car T Hd)).Msg} {st : ℕ → (bytes (car T Hd)).Step} {ρ} (py : Pays T N hd.1 y (N.w hd.1))
    (z : ∀ i, T.txt (C := car T Hd) (ms i) = 0) (g : good T 0 (st 0).ρ) : (tp T N r).acc hd (fun _ => zs 512)
      (.next (.next (.next (.next (.next (.next (.first y t) (ms 1)) (ms 2)) (ms 3)) (ms 4)) (ms 5)) (ms 6)) [st 5, st 4, st 3, st 2, st 1, st 0] ρ := by
  have k : ∀ {X : Type} [Field X] [Algebra B X] {a} (κ : Fin a → X) o n i, pI κ o n (T.txt (C := car T Hd) (ms i)) = 0 :=
    fun κ o n i => by rw [z, map_zero]
  refine acc_zero _ _ _ _ (if_pos py) _ _ _ _ _ _ (g rfl) ?_ (k _ _ _ 2) (k _ _ _ 3) (k _ _ _ 4) (k _ _ _ 5) (k _ _ _ 5) (k _ _ _ 6) ?_ _
  · exact (congrArg (AdjoinRoot.mk _) (k _ _ _ 1)).trans (map_zero _)
  · exact funext fun _ => funext fun w => congrFun (rd_zero T.s0 512) _
theorem check_grp {hd st nv} (py : Pays T N hd.1 (bd T N r hd).y (N.w hd.1))
    (d : ∀ i ≤ 6, (st i).d = (std T Hd).w.D N.h true ((bd T N r hd).τ i)) (g : good T 0 (st 0).ρ) :
    (fkit T N r).sys.Check ⟨true, hd, st, nv⟩ (bd T N r hd) := by
  refine ⟨d, fun j l => ⟨by simp [bd], ?_⟩, ⟨?_, trivial⟩, tp_acc T N r (t := (bd T N r hd).rt) py (fun i =>
    (congrArg (rdS T.sy) (List.drop_left' (wd_len _))).trans (rd_zero T.s0 _)) g⟩
  · have lt : j < 64 * 1024 := by obtain ⟨a, -, rfl⟩ := mem_image.mp l; exact Fin.is_lt _
    refine (tr0_climb T N r 10 j).trans ((congrFun (parse_eq w64 fun j => tr0 T N r 10 j) (Fin.ofNat 64 (j / 1024))).trans ?_).symm
    exact congrArg (tr0 T N r 10) (Nat.mod_eq_of_lt (by omega))
  · show (std T Hd).w.Shape true hd (if (kit T N r).leaf true then some 0 else none) _
    rw [if_pos (by rfl)]
    exact shape T N r hd 6
variable {T} {ek} (dv : Dev T V ek)
noncomputable def reads (hh : ∀ s, N.h (77, s) = V.H s) : Reads ((fm (kit T N r) (std T Hd).w).heads (framed_is _ _)) V.par where
  enc c := (77, V.enc c)
  G := V.fm
  enc_inj a b x y e := V.enc_inj a b x y (Prod.mk.inj e).2
  h_eq _ _ := (hh _).symm
  stm hd := N.x hd.1
  no _ _ := 0
  port := port N.q0
  pc := T.σ.pc (C := car T Hd)
  wit w := N.w w.1
  w0 := (N.x0, 0)
  typed id _ _ := id = true
  rows := by
    rintro _ hd c y t w ch ms x - rfl e f ⟨a, b⟩
    exact ⟨a, by have := b.ins; rwa [e] at this, b.nums⟩
  appr := (· = false)
  msg := (·.2)
  appr_leaf _ _ := rfl
  arows := by rintro _ hd y w rfl e; exact (Side.arows _ ek ek dv.hP dv.hF _).2 ⟨w.2.1, w.2.2, e⟩
  phi _ _ _ _ _ _ _ _ := rfl
include dv in
/-- An approval made from a known key z: ba ρ is its body for the coins ρ. -/
theorem plays_app (x : Hd × Wd 32) (k z : Wd 32) : ∃ ba : (ℕ → T.Cg) → (bytes (car T Hd)).Body,
    (∀ ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (ba ρ).τ i = (ba ρ').τ i) ∧ (∀ ρ ρ', (ba ρ).col = (ba ρ').col ∧ (ba ρ).salt = (ba ρ').salt ∧ (ba ρ).path = (ba ρ').path) ∧
    (∃ lv : Fin 1024 → Wd 64, ∀ ρ, (ba ρ).y = ([], (T.σ.pcw (V.par.Lk k (V.Fk z))).1, some 0) ∧
      (ba ρ).rt = (press T N r x (T.σ.pcw (V.par.Lk k (V.Fk z)))).device.root () k0 lv) ∧
    ∀ st nv, (∀ i ≤ 2, (st i).d = (std T Hd).w.D N.h false ((ba fun i => (st i).ρ).τ i)) →
      (fkit T N r).sys.Check ⟨false, x, st, nv⟩ (ba fun i => (st i).ρ) := by
  obtain ⟨v, hv, -⟩ := (Circ.link_iff T.ord.choose_spec T.Pk T.Fk (mu (C := car T Hd) V.hm) (T.σ.pc (C := car T Hd)) x
    ([], (T.σ.pcw (V.par.Lk k (V.Fk z))).1, some 0)).2 dv.dj (ek k) (ek z) ((parse_eq _ _).trans (by rw [← dv.hP, ← dv.hF]; rfl))
  let U := press T N r x (T.σ.pcw (V.par.Lk k (V.Fk z)))
  obtain ⟨f, m2, m3, ac⟩ : ∃ (f : ℕ → Str) (m2 : T.Cg → V2 B K rowP) (m3 : T.Cg → T.Cg → T.p.V3), ∀ a c d,
      (W T Hd V).Acc (U.x ()) (U.device.y ()) a c d f (U.device.wr2 () (m2 a)) (U.device.wr3 () (m3 a c)) :=
    ⟨_, _, _, U.device.complete (exQ T Hd V).choose_spec.1 (by decide) (by decide) (z := ((), v, Classical.ofNonempty)) hv⟩
  refine ⟨fun ρ => U.body () k0 (fun i => N.h ((std T Hd).w.encLeaf false (k0, f i))) (m2 (ρ 0)) (m3 (ρ 0) (ρ 1)) f fun _ => k0,
    fun ρ ρ' i e => ?_, fun _ _ => ⟨rfl, rfl, rfl⟩, ⟨fun i => N.h ((std T Hd).w.encLeaf false (k0, f i)), fun _ => ⟨rfl, rfl⟩⟩, fun st nv d => ?_⟩
  · induction i with
    | zero => rfl
    | succ i ih =>
      refine congrArg₂ Tau.next (ih fun j l => e j (by omega)) ?_
      rcases i with _ | i
      · exact congrArg (fun a => U.device.wr2 () (m2 a)) (e 0 one_pos)
      · exact congrArg₂ (fun a c => if i + 1 + 1 ≤ 1 then U.device.wr2 () (m2 a) else U.device.wr3 () (m3 a c)) (e 0 (by omega)) (e 1 (by omega))
  exact U.check ⟨le_rfl, rfl⟩ (fun t _ _ i j e => (congrFun (parse_eq w64 t) _).trans
    (congrArg t (Fin.ext ((congrArg (· % 64) e).trans (Nat.mod_eq_of_lt j.2))))) (ac _ _ _) d (fun _ _ => rfl) trivial
end PaidTheft
