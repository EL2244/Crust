import Join.MixedNodeSizes
import Join.SealLeaf
import Join.SealFullKit
/-! A kit of a group, the device's approval and a one-slot node over the pair. TOY: the header of a group holds its witness and its ports
in clear; the group's equations say that the ports under the digest are these and that the witness meets the ledger's relation at them. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000
namespace MergedToy
open LoggedLedger TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car LoggedLedger.Frame LoggedLedger.ApprovalProof LoggedLedger.ApprovalProof.Plan WitnessLedger WitnessLedger.Par WitnessLedger.Real LoggedLedger.NarrowNodeRig 
variable {B K' K1 K ι E Gc Gs Cs Sp Tg : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K']
  [Algebra K' K] [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] [Fintype ι]
  [Field K1] [Algebra B K1] [Algebra K1 K] [IsScalarTower B K1 K] [Fintype K1] [Field E] [Algebra E B] [Algebra E K] [IsScalarTower E B K]
  [CharP B 2] [Fintype E] [Fintype Gc] [Nonempty Gc] [Fintype Gs] [Fintype Cs] [Fintype Sp] [AddCommGroup Tg] [Fintype Tg] [CharP K 2]
inductive Mt | one | grp | app
noncomputable instance : Fintype Mt := ⟨{.one, .grp, .app}, fun x => by cases x <;> simp⟩
def Mt.ty : Mt → Ty | one => .one | grp => .grp | app => .app
/-- One equation for the relation, 16 for the four words, 7 for rk. -/
abbrev Eqs := Option (Fin 16 ⊕ Fin 7)
/-- No witness row is read: the equations say y = 0. -/
noncomputable def pin (W J : Type) [Fintype W] [Fintype J] (y : Eqs → K) : ClaimLayer.Inner F2 K W J Eqs Eqs 8 where
  D _ := {0}
  dg _ := 0
  lam i := Finsupp.single i 1
  monos := ⟨fun _ _ e => Finsupp.single_left_injective one_ne_zero e, by simp, by simp⟩
  lhs := 0
  y := y
  c0 := 0
  Φ := 0
  γ := 0
  γ0 := 0
  fin := 0
  deg0 _ _ _ _ := ⟨0, le_rfl, fun _ => Polynomial.eval_zero⟩
  deg1 _ _ _ _ := ⟨0, le_rfl, fun _ => Polynomial.eval_zero⟩
  deg2 _ _ _ _ := ⟨0, le_rfl, fun _ => Polynomial.eval_zero⟩
  grid _ _ := by simp
  last _ _ _ := rfl
variable (T : Full B K' K1 K ι E Gc Gs Cs Sp Tg) (V : Side K)
/-- The name of a node's content; nx or m; a group's statement, number, witness and ports. -/
structure Hd where
  nm : Fin 256 → Bool
  nx : Wd 32
  x : V.par.Stmt
  g : ℕ
  w : V.par.Wit
  outer : Wd 256
  rk : Wd 112
def Cg := T.Cg × (Eqs → K)
noncomputable instance : Fintype (Cg T) := inferInstanceAs (Fintype (T.Cg × (Eqs → K)))
noncomputable instance : Inhabited (Cg T) := ⟨(default, 0)⟩
/-- A clear part holds the logged value and a nonce. -/
noncomputable abbrev car : Car :=
  {T.car with
    Ty := Mt, Hd := Hd V, Sl := Fin 1, Cl := K × ℕ, Chal := Cg T, Wit := V.par.Wit × (Fin 32 → E) × (Fin 32 → E)
    finSl := inferInstance, finChal := inferInstance, inhChal := inferInstance}
def std : Std (car T V) := ⟨fun i => T.std.node i.ty, T.std.fill, 0, fun i => T.std.lM i.ty, fun _ _ => tail 19 [], 0, fun i => T.std.lO i.ty,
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
/-- The header's witness meets the ledger's relation, in range, at the header's ports. -/
def Pays (hd : Hd V) : Prop := Rel hd.x hd.g (port4 T.sy hd.outer.1) (parse T.σ.pcw hd.rk.1) hd.w ∧ hd.w.Rng hd.x.f
noncomputable def gap (s t : Str) (i : ℕ) : K := el T.κ (8 * i) (rdS T.sy s) - el T.κ (8 * i) (rdS T.sy t)
noncomputable def tgt (hd : Hd V) (y : (bytes (car T V)).Port) : Eqs → K
  | none => if Pays T V hd then 0 else 1
  | some (.inl i) => gap T y.1 hd.outer.1 i
  | some (.inr i) => gap T y.2.1 hd.rk.1 i
variable (w0 : V.par.Wit) (r : NRow)
noncomputable abbrev tp : Tip (bytes (car T V)) F2 B :=
  {T.tip (C := car T V) (·.1.2.1) 0 (fun _ => (w0, 0)) r.e with
    I := Eqs, V' := Eqs, fI := inferInstance, fV' := inferInstance
    n := fun hd y => pin _ _ (tgt T V hd y)
    c2 := (·.2)
    cr := fun _ _ _ ρ => ρ.1.2.1.2.2.1
    wit := fun hd _ => (hd.w, 0)}
noncomputable abbrev ap := (T.p.ap (S := bytes (car T V)) T.Pk T.Fk (Q T V).Yf (W T V).col (Q T V).w1 (Q T V).w2 (Q T V).w3
  (W T V).mR (W T V).my (W T V).mT (W T V).mW fun k z => (w0, k, z)).lf
noncomputable def law : Mt → ℕ → Law (Cg T)
  | .grp, 1 => lawOf (·.2)
  | i, n => (T.law i.ty n).map (·, 0)
variable (h : Byte × Str → Wd 64) (Γ : List (bytes (car T V)).Rec → T.N0.Gam)
  (sl : List (bytes (car T V)).Rec → ℕ → (Fin (63 + 1) → Fin (402 + 1) → K) → (bytes (car T V)).Body)
noncomputable abbrev n1 := T.lone (C := car T V) T.κ1 (·.1.1.2) (·.1) fun _ _ => Γ
noncomputable abbrev kit : Kit (bytes (car T V)) where
  rd _ := ⟨63, 402, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  rl _ _ _ := ⟨0, 0, r.dL.x1 * (63 + 1), r.dL.x2 * (402 + 1), r.dL.x3 * ((63 + 1) * (402 + 1)), 0, 0, 0, T.zz _, T.zz _, T.zz _⟩
  sh _ _ _ := (r.dL.s1, r.dL.s2, r.dL.s3)
  kind | .one => .inr ((n1 T V Γ).nd (law T .one) one.ε) | .grp => .inl (tp T V w0 r).lf | .app => .inl (ap T V w0)
  ℓ | .app => 1024 | _ => 65536
  depth | .app => 4 | _ => 10
  slots _ := {0}
  pick _ _ := 0
  types _ _ _ := [.grp, .app]
  allowed _ _ := True
  rule _ _ _ L := L.map (·.id) = [.grp, .app]
  fmt id _ τ _ _ _ _ := match id with | .one => T.Zs1 (C := car T V) τ | _ => True
  nm hd _ := hd.nm
  b | .one => one.b | .grp => bL | .app => 0
  law := law T
  h := h
  encLeaf _ _ := (0, [])
  encNode _ _ _ := (0, [])
  cap | .grp => T.capL (C := car T V) 1024 | .app => T.capL (C := car T V) 16 | .one => T.cap (C := car T V)
  D _ _ _ := ([], 0, 0)
  ε | .one => one.ε | .grp => εL | .app => εA
  Rel id hd q w := match id with
    | .grp => (∀ i, tgt T V hd q i = 0) ∧ w.1 = hd.w
    | .app => T.σ.pc (C := car T V) q = T.Pk.fn w.2.1 + full (mu (C := car T V) V.hm hd) (T.Fk.fn w.2.2)
    | .one => True
  w0 := (w0, 0)
  emb _ := id
  en := id
  ev cl _ := cl.1
  slice _ _ _ l j Ω := sl l j fun a t => Ω (a, t)
  φ _ _ _ l _ Ω := 1 < l.length → (sl l 0 fun a t => Ω (a, t)).y.2.1 = (sl l 1 fun a t => Ω (a, t)).y.2.1
  α _ _ _ := (r.a * 8 - 0) / (1 + 0)
  Ψ := 0
  wb := r.wb
  W := r.W 64
  W' := 1
theorem leaf (id) : (kit T V w0 r h Γ sl).leaf id ↔ id ≠ .one := by cases id <;> simp [Kit.leaf]
theorem is1 : T.IsOne (C := car T V) T.κ1 (·.1.1.2) (·.1) 0 (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .one :=
  ⟨T.out, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, by
    rintro ⟨_, hd, st, nv⟩ b rfl
    exact and_congr (and_congr_left' (by rw [if_neg (by simp [Kit.leaf, Rec.pre])]; rfl))
      ⟨fun a => a _ (mem_singleton_self _), fun a _ m => mem_singleton.mp m ▸ a⟩⟩
theorem isG : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .grp (tp T V w0 r).lf 1024 128 512 Rig.ntG :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
theorem isA : T.IsLeaf (C := car T V) (std T V) (kit T V w0 r (hB T.sy T.P.p) Γ sl) .app (ap T V w0) 16 0 177 Rig.ntA :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => trivial, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
end MergedToy
