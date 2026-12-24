import Join.WideKids
import Join.WideOneUsedRows
/-! A kit with all four types on bytes and five lists: carriers, laws, format. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace LoggedLedger.WideNodeRig
open LoggedLedger.NarrowNodeRig TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame ApprovalProof ApprovalProof.Plan
inductive Ty | four | one | grp | app
noncomputable instance : Fintype Ty := ⟨{.four, .one, .grp, .app}, fun x => by cases x <;> simp⟩
inductive Li | void | four | one | grp | pair
def Li.ts : Li → List Ty | void => [] | four => [.four] | one => [.one] | grp => [.grp] | pair => [.grp, .app]
def Li.ok : Li → ℕ → Prop | void, w => w = 0 | four, w | one, w => 9 ≤ w | _, w => 8 ≤ w
def Li.deep : Li → Bool | four | one => true | _ => false
def Li.low : Li → Bool | grp | pair => true | _ => false
def Ty.node : Ty → Bool | four | one => true | _ => false
def Ty.slots : Ty → Finset (Fin 8) | four => univ.map (Fin.castAddEmb 4) | grp => univ | _ => {0}
def Li.Φ {Rc Sl : Type} : ∀ li : Li, Rc → (Fin li.ts.length → Str × Str × Sl) → Prop
  | pair, _, y => (y (0 : Fin 2)).2.1 = (y (1 : Fin 2)).2.1
  | _, _, _ => True
theorem halves {γ α β : Type} [Inhabited γ] {f : γ → α × β} (h : Function.Surjective f) :
    (Function.Surjective fun x => (f x).1) ∧ Function.Surjective fun x => (f x).2 :=
  ⟨fun a => (h (a, (f default).2)).imp fun _ => congrArg Prod.fst, fun b => (h ((f default).1, b)).imp fun _ => congrArg Prod.snd⟩
theorem check_same {C : Car} {R R' : Kit (bytes C)} {D : Std C} {x : (bytes C).Rec} {b}
    (e : R.h = R'.h ∧ R.depth x.id = R'.depth x.id ∧ R.cap x.id = R'.cap x.id)
    (l : R.sys.last x.id = R'.sys.last x.id) (q : R.sys.pos x.id = R'.sys.pos x.id)
    (a : (framed R D.w).sys.Accepts x b b.col → (framed R' D.w).sys.Accepts x b b.col) (c : (framed R D.w).sys.Check x b) :
    (framed R' D.w).sys.Check x b := by
  obtain ⟨u : ∀ i ≤ R.sys.last _, _ = D.w.D R.h _ _, f : ∀ p ∈ R.sys.pos _ (x.st (R.sys.last _)).ρ, _ = R.depth _ ∧
    climbH R.h _ _ (R.h _) _ _ = R.cap _ _ _, c⟩ := c
  rw [l, e.1] at u f
  rw [q, e.2.1, e.2.2] at f
  exact ⟨u, f, a c⟩
section
variable {B K' K1 ι : Type} {C : Car} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] [Fintype ι] [Field K1] [Algebra B K1]
  [Algebra K1 C.K] [IsScalarTower B K1 C.K] [Fintype K1] {T : Rig B K' C.K ι} {D : Std C} {R R' : Kit (bytes C)} {x : (bytes C).Rec} {b : (bytes C).Body}
theorem Rig.IsOne.same {κ1 : Fin 4 → K1} {ch ev c0} (h : T.IsOne κ1 ch ev c0 D R x.id) (h' : T.IsOne κ1 ch ev c0 D R' x.id) (en : R.en = R'.en) :
    (framed R D.w).sys.Check x b → (framed R' D.w).sys.Check x b :=
  check_same ⟨h.h.trans h'.h.symm, h.last.2.trans h'.last.2.symm, h.cap.trans h'.cap.symm⟩ (h.last.1.trans h'.last.1.symm) (h.pos.trans h'.pos.symm)
    fun c => (h'.acc x b rfl).mpr (by rw [Kit.dn, ← en]; exact (h.acc x b rfl).mp c)
theorem Rig.IsLeaf.check {Z w nO nS nt} (h : T.IsLeaf D R x.id Z w nO nS nt) (h' : T.IsLeaf D R' x.id Z w nO nS nt) (p : R.pick = R'.pick)
    (d : R.depth = R'.depth) : (framed R D.w).sys.Check x b → (framed R' D.w).sys.Check x b :=
  check_same ⟨h.h.trans h'.h.symm, congrFun d _, h.cap.trans h'.cap.symm⟩ (by simp only [h.kind, h'.kind, Sum.elim_inl])
    (by simp only [h.kind, h'.kind, Sum.elim_inl]) (h.same h' p)
end
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg]
variable (B K' K1 K ι E Gc Gs Cs Sp Tg) in
/-- A rig, and the approval's plan and circuit. -/
structure Full extends Rig B K' K ι where
  κ1 : Basis (Fin 4) B K1
  sp : Splits β lo ∧ Splits β lo1
  out : ∀ x, algebraMap K1 K x ≠ τ
  s0 : sy (0, 0) = 0
  g233 : xg 89 = .X 1622 * .X 1623
  cs : Fintype.card K' = 2 ^ 32 ∧ Fintype.card K1 = 2 ^ 64
  dL : Drw 40 (1 + 1 / 2 ^ 19)
  p : Plan E B K Gc Gs Cs Sp Tg rowP
  sz : p.ka = 5 ∧ p.w = 151
  Z : Circ E K (Cs × Bool) Gc 7
  ord : ∃ rk, Z.Ord rk
  Pk : Z.Block (Fin 32) (Fin 7)
  Fk : Z.Block (Fin 32) (Fin 3)
  hm : Hm K
namespace Full
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (r : NRow)
abbrev Cg' := (T.Ch × T.Ch1 K1) × Rig.ChL B K T.dL × T.p.Raw 4096
def Cg := T.Cg'
noncomputable instance : Fintype T.Cg := @Fintype.ofFinite _ (@Finite.instProd _ _ (@Finite.instProd _ _ inferInstance inferInstance)
  (@Finite.instProd _ _ inferInstance inferInstance))
noncomputable instance : Inhabited T.Cg := let θ := (default : T.toRig.Cg).2.2.2.1
  ⟨(((default : T.toRig.Cg), 0, 0, 0, (θ, 0), default), (0, 0, ⟨1, by simp⟩, ((⟨θ, (mem_filter.mp θ.2).2⟩, 0, 0), 0), default), Classical.ofNonempty)⟩
/-- A header: for each slot a name, a weight, a list; nx or m, g, the group's statement. -/
noncomputable abbrev car : Car :=
  {T.toTow.car with
    Ty := Ty, Hd := (Fin 8 → (Fin 256 → Bool) × ℕ × Li) × Wd 32 × Fin 16 × K, Sl := Fin 8, Chal := T.Cg, Wit := F2 × (Fin 32 → E) × (Fin 32 → E)
    Word := Fin (63 + 1) × Fin (454 + 1) → K, finWord := Fintype.ofFinite _, inhWord := ⟨0⟩
    finSl := inferInstance, finChal := inferInstance, inhChal := inferInstance}
noncomputable def law : Ty → ℕ → Law T.Cg
  | .four, 0 => lawOf (·.1.1.1) | .four, 1 => lawOf (·.1.1.2.1) | .four, 6 => lawOf (·.1.1.2.2.2.1) | .four, 7 => lawOf (·.1.1.2.2.2.2)
  | .four, _ => lawOf (·.1.1.2.2.1)
  | .one, 0 => lawOf (·.1.2.1) | .one, 1 => lawOf (·.1.2.2.1) | .one, 2 => lawOf (·.1.2.2.2.1) | .one, 3 => lawOf (·.1.2.2.2.1.1)
  | .one, 4 => lawOf (·.1.2.2.2.2.1) | .one, _ => lawOf (·.1.2.2.2.2.2)
  | .grp, 0 => lawOf (·.2.1.1) | .grp, 1 => lawOf (·.2.1.2.1) | .grp, 5 => lawOf (·.2.1.2.2.2.1) | .grp, 6 => lawOf (·.2.1.2.2.2.2)
  | .grp, _ => lawOf (·.2.1.2.2.1)
  | .app, 0 => lawOf (·.2.2.1) | .app, 1 => lawOf (·.2.2.2.1) | .app, _ => lawOf (·.2.2.2.2)
def std : Std T.car where
  node := Ty.node
  fill n := (264 - n % 136) % 136
  gap := 0
  lM | .four, i => 2 * (68 * nb4 (i + 1) - 4) | .one, i => 2 * (68 * nb1 (i + 1) - 4) | .grp, i => 32 + 2 * Rig.ntG i | .app, i => 32 + 2 * Rig.ntA i
  mid _ _ := tail 19 []
  cgap := 0
  lO | .grp => 2 * 128 | _ => 0
  lI id := cond id.node 0 (2 * 56)
  lC id := cond id.node (2 * (68 * 32 - 4)) (2 * 2048)
  lS | .four => 2 * (68 * 17 - 4) | .one => 2 * (68 * 9 - 4) | .grp => 2 * 512 | .app => 2 * 177
  dep | .grp => 3 | _ => 0
  plc _ c := c.elim 0 (·.1)
  nx hd := hd.2.1
  g | .app, hd => hd.2.2.1 | _, _ => 0
theorem fl (m) : T.std.fl m = 68 * ((m + 71) / 68) := by
  unfold Std.fl Std.tl std; rw [padB_eq_fast, Fast.padB]; split_ifs <;> simp at * <;> omega
noncomputable abbrev σ := T.ser (C := T.car) T.p
noncomputable abbrev Zf := Circ.link T.Pk T.Fk (mu (C := T.car) T.hm) (T.σ.pc (C := T.car))
theorem exQ : ∃ Q : T.p.Reading 4096 7 T.car.Hd (bytes T.car).Port Unit Unit T.Cg, T.p.Lays Q.Yf T.Zf ∧ (∀ hd, Q.c hd = T.σ.pc) ∧
    (Q.w1, Q.w2, Q.w3) = ((·.2.2.1), (·.2.2.2.1), (·.2.2.2.2)) ∧ ∀ hd q, (Q.Yf hd q).co = (Q.Yf hd default).co ∧
      (Q.Yf hd q).cc = (Q.Yf hd default).cc ∧ Q.kq hd q = Q.kq hd default ∧ Q.cq hd q = Q.cq hd default := by
  obtain ⟨G, ok, -⟩ := exists_forms T.p.hE T.p.hB T.Z (T.p.Y0 7) rfl T.p.hj T.p.hθ (fun z => .inl z.1) 0 0
  have s := fun hd q => (Circ.claims_exist T.Pk T.Fk (T.σ.pc (C := T.car) q) (mu (C := T.car) T.hm hd)).choose_spec.choose_spec
  have c0 : ∀ hd q i, (T.Zf hd q).c0 i = (T.Zf hd default).c0 i + T.σ.pc (C := T.car) default i - T.σ.pc q i := fun hd q i => by
    have a := s hd q 0 i; have b := s hd default 0 i
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero] at a b
    exact a.trans (congrArg (· - _) (eq_sub_iff_add_eq.mp b).symm)
  let wt := fun hd i (o : Option _) => o.elim ((T.Zf hd default).c0 i + T.σ.pc (C := T.car) default i) ((T.Zf hd default).ca i)
  refine ⟨⟨T.p.closed T.Zf G.la wt (fun _ o => o.elim 1 0) (fun o v => if o = some v then 1 else 0) T.σ.pc, _, _, _,
    fun hd q => Forms.split _ _ _, 0, _, _, _, 0, 0⟩, T.p.lays_closed _ _ _ _ _ _ (fun _ _ => ok.lin) (fun hd q i => (c0 hd q i).trans (by simp [wt]))
      fun hd q i v => ?_, fun _ => rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  have a := s hd q (Pi.single v 1) i; have b := s hd default (Pi.single v 1) i
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true] at a b
  simp only [ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true]
  have c := c0 hd q i
  change (T.Zf hd q).c0 i + (T.Zf hd q).ca i v = _ at a
  change (T.Zf hd default).c0 i + (T.Zf hd default).ca i v = _ at b
  show _ = (T.Zf hd default).ca i v
  linear_combination a - b - c
noncomputable def Q := T.exQ.choose
noncomputable abbrev W := T.σ.reading (C := T.car) T.Q
noncomputable abbrev apLf := (T.p.ap (S := bytes T.car) T.Pk T.Fk T.Q.Yf T.W.col T.Q.w1 T.Q.w2 T.Q.w3 T.W.mR T.W.my T.W.mT T.W.mW fun k z => (0, k, z)).lf
noncomputable abbrev tp := T.tip (C := T.car) (·.2.1) (·.2.2.2) (·, 0) r.e
def wt (_ : Ty) (hd : T.car.Hd) (c : Fin 8) : ℝ := (hd.1 c).2.1
noncomputable def ps (id : Ty) (hd : T.car.Hd) (c : Fin 8) : ℝ :=
  cond (hd.1 c).2.2.deep (r.a * max 0 (min (T.wt id hd c - 1) (32 / 33 * T.wt id hd c))) 0
def sum (id : Ty) (hd : T.car.Hd) : ℕ := cond id.node (∑ c ∈ id.slots, (hd.1 c).2.1) 0
variable (Γ : Li → List (bytes T.car).Rec → T.N0.Gam)
  (sl : Ty → Li → Fin 8 → List (bytes T.car).Rec → ℕ → (Fin (63 + 1) → Fin (454 + 1) → K) → (bytes T.car).Body)
noncomputable abbrev n4 := T.node (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id fun hd c => Γ (hd.1 c).2.2
noncomputable abbrev n1 := T.lone (C := T.car) T.κ1 (·.1.2) id fun hd c => Γ (hd.1 c).2.2
noncomputable abbrev kit : Kit (bytes T.car) where
  rd _ := ⟨63, 454, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ hd c := let d := cond (hd.1 c).2.2.low r.dL r.dN
    ⟨0, 0, d.x1 * (63 + 1), d.x2 * (454 + 1), d.x3 * ((63 + 1) * (454 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ hd c := let d := cond (hd.1 c).2.2.low r.dL r.dN; (d.s1, d.s2, d.s3)
  kind | .four => .inr ((T.n4 Γ).nd (T.law .four) four.ε) | .one => .inr ((T.n1 Γ).nd (T.law .one) one.ε) | .grp => .inl (T.tp r).lf | .app => .inl T.apLf
  ℓ | .app => 1024 | _ => 65536
  depth | .app => 4 | _ => 10
  slots := Ty.slots
  pick | .grp, nv => Function.invFun (T.pts 8) (nv 0) | _, _ => 0
  types _ hd c := (hd.1 c).2.2.ts
  allowed id hd := id.node → T.sum id hd ≤ 2 ^ 14 ∧ ∀ c, (hd.1 c).2.1 ≤ 2 ^ 14 ∧ (hd.1 c).2.2.ok (hd.1 c).2.1
  rule _ hd c L := let s := (L.map fun x => T.sum x.id x.hd).sum
    0 < (hd.1 c).2.1 ∧ L.map (·.id) = (hd.1 c).2.2.ts ∧ s + (s + 31) / 32 ≤ (hd.1 c).2.1
  fmt id _ τ _ _ _ _ := match id with | .four => T.Zs (C := T.car) τ | .one => T.Zs1 (C := T.car) τ | _ => True
  nm hd c := (hd.1 c).1
  b | .four => four.b | .one => one.b | .grp => bL | .app => 0
  law := T.law
  h := hB T.sy T.P.p
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap | .grp => T.capL (C := T.car) 1024 | .app => T.capL (C := T.car) 16 | _ => T.cap (C := T.car)
  D _ _ _ := ([], 0, 0)
  ε | .four => four.ε | .one => one.ε | .grp => εL | .app => εA
  Rel id hd q w := match id with
    | .grp => algebraMap F2 K w.1 = hd.2.2.2 | .app => T.σ.pc q = T.Pk.fn w.2.1 + full (mu (C := T.car) T.hm hd) (T.Fk.fn w.2.2) | _ => True
  w0 := 0
  emb _ := id
  en := id
  ev cl _ := cl
  slice id hd c l j Ω := sl id (hd.1 c).2.2 c l j fun a t => Ω (a, t)
  φ id hd c l _ Ω := (hd.1 c).2.2.Φ l fun j => (sl id (hd.1 c).2.2 c l j fun a t => Ω (a, t)).y
  α id hd c := (r.a * T.wt id hd c - T.ps r id hd c) / (1 + T.ps r id hd c)
  Ψ := T.ps r
  wb := r.wb
  W := r.W 64
  W' := 1
theorem leaf (id) : (T.kit r Γ sl).leaf id ↔ id.node = false := by cases id <;> simp [Kit.leaf, Ty.node]
theorem is4 : T.IsFour (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id (Fin.castAdd 4) T.std (T.kit r Γ sl) .four :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    have e : ∀ c : Fin 4, Fin.ofNat 4 (Fin.castAdd 4 c) = c := by decide
    exact and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl)) ⟨fun a c => (congrArg
      ((T.node (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id 0).acc hd _ · _ _ _ _) (e c)).mp (a _ (mem_map_of_mem _ (mem_univ c))), fun a _ m =>
      (mem_map.mp m).elim fun c x => x.2 ▸ (congrArg ((T.node (C := T.car) (·.1.1) (Fin.ofNat 4 ·) id 0).acc hd _ · _ _ _ _) (e c)).mpr (a c)⟩⟩
theorem is1 : T.IsOne (C := T.car) T.κ1 (·.1.2) id 0 T.std (T.kit r Γ sl) .one :=
  ⟨T.out, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    exact and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩⟩
theorem isG : T.IsLeaf (C := T.car) T.std (T.kit r Γ sl) .grp (T.tp r).lf 1024 128 512 Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isA : T.IsLeaf (C := T.car) T.std (T.kit r Γ sl) .app T.apLf 16 0 177 Rig.ntA :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem same {Γ' sl'} {x : (bytes T.car).Rec} {b : (bytes T.car).Body} : (framed (T.kit r Γ sl) T.std.w).sys.Check x b → (framed (T.kit r Γ' sl') T.std.w).sys.Check x b := by
  obtain ⟨_ | _ | _ | _, hd, st, nv⟩ := x
  exacts [Rig.IsFour.same (C := T.car) (x := ⟨.four, hd, st, nv⟩) (T.is4 r Γ sl) (T.is4 r Γ' sl') (by dsimp only),
    Rig.IsOne.same (C := T.car) (x := ⟨.one, hd, st, nv⟩) (T.is1 r Γ sl) (T.is1 r Γ' sl') (by dsimp only),
    Rig.IsLeaf.check (C := T.car) (x := ⟨.grp, hd, st, nv⟩) (T.isG r Γ sl) (T.isG r Γ' sl') (by dsimp only) (by dsimp only),
    Rig.IsLeaf.check (C := T.car) (x := ⟨.app, hd, st, nv⟩) (T.isA r Γ sl) (T.isA r Γ' sl') (by dsimp only) (by dsimp only)]
end Full
end LoggedLedger.WideNodeRig
