import Join.HashLinearTests
import Join.KitSystem
/-! The verifiers of the six-round node and of the leaf protocol are hash-linear on symbols. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.NodeRounds.Sys
section
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {Gk Gm Gk' Gm' Rc V : Type} [Fintype Gm] [Fintype Gm'] {ga : Gm → (Gk → K) → K} {ga' : Gm' → (Gk' → K) → K}
variable (ga ga') in
/-- Each gate of ga' is a gate of ga, on a row that holds the entries of ga' and zeros. -/
structure Among where
  ι : Gm' → Gm
  κ : Gk → Option Gk'
  eq : ∀ j v, ga (ι j) (fun n => (κ n).elim 0 v) = ga' j v
def Among.refl : Among ga ga := ⟨id, some, fun _ _ => rfl⟩
theorem push (ι : Gm' → Gm) (g : Gm' → K) (f : Gm → K) : ∑ j, (∑ i, if ι i = j then g i else 0) * f j = ∑ i, g i * f (ι i) := by
  simp only [sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simp
noncomputable def HLin.regate {P : Rc → (V → B) → Prop} (t : HLin ga' P) (m : Among ga ga') : HLin ga P where
  Bf := t.Bf
  Ve := t.Ve
  Cn := t.Cn
  ub := t.ub
  a := t.a
  γ := t.γ
  va r w n := (m.κ n).elim 0 (t.va r w)
  g r e w j := ∑ i, if m.ι i = j then t.g r e w i else 0
  iff r s := by
    have : ∀ w, (fun n => Af.ev ((m.κ n).elim 0 (t.va r w)) s) = fun n => (m.κ n).elim 0 fun n => (t.va r w n).ev s :=
      fun w => funext fun n => by cases m.κ n <;> simp [Af.ev]
    simp only [push, this, m.eq, t.iff]
variable [Fintype V]
noncomputable def rdB (a : V → K) : (V → B) →ₗ[B] K := ∑ v, (LinearMap.proj v : _ →ₗ[B] B).smulRight (a v)
theorem rdB_eq (a : V → K) (s : V → B) : rdB a s = rd s a := by simp [rdB, rd, Algebra.smul_def, mul_comm]
end

variable {C : Car} {B K' : Type} [Field B] [Field K'] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [Algebra B K']
  [Algebra K' C.K] [IsScalarTower B K' C.K] [IsScalarTower F2 B C.K] [Fintype B] [Fintype K'] {V : Type} [Fintype V]
namespace Node
variable {k1 k2 : ℕ} (Y : Node C F2 B K' k1 k2) (ev : C.Cl → C.Sl → C.K) (dn : C.NV → C.K) (ls : Fin Y.N0.cb → C.Sl)
  (e : ∀ hd, Enc K' (Y.N hd) V)
noncomputable def coins (r : C.Rec) : Coins (Y.N r.hd) K' := ⟨psi (Y.c1 (r.st 0).ρ), Y.c2 (r.st 1).ρ, Y.c3 (r.st 2).ρ,
  Y.c4 (r.st 3).ρ, Y.c5 (r.st 4).ρ, Y.c6 (r.st 5).ρ, fun c => ev (r.st 2).cl (ls c), fun c => dn (r.nv (ls c))⟩
def Lin (r : C.Rec) (s : V → B) : Prop := let ρ := Y.coins ev dn ls r
  ∀ x, rd s ((e r.hd).lin ρ x).1 + ((e r.hd).lin ρ x).2 +
    (if x = .inr (.inl ()) then 1 else 0) * ∑ v, ∑ j, (e r.hd).γ ρ v j * algebraMap F2 C.K (Y.N0.β.coord j (s v)) +
    ∑ c, ∑ j, gw ρ x c j * MvPolynomial.eval (fun n => rd s ((e r.hd).v c n)) (Y.N0.gate j) = 0
/-- One form on bits, one vector a slot, on the node's own gates. -/
noncomputable def hlin : HLin (gates Y.N0) (Y.Lin ev dn ls e) where
  Bf := Unit
  Ve := Fin Y.N0.cb
  Cn := (Fin Y.N0.cb × Fin 5) ⊕ Unit ⊕ (Y.Q × Bool)
  ub x _ := if x = .inr (.inl ()) then 1 else 0
  a r x := (rdB ((e r.hd).lin (Y.coins ev dn ls r) x).1, ((e r.hd).lin (Y.coins ev dn ls r) x).2)
  γ r _ := ∑ v, ∑ j, (Y.N0.β.coord j ∘ₗ LinearMap.proj v).smulRight ((e r.hd).γ (Y.coins ev dn ls r) v j)
  va r c n := (rdB ((e r.hd).v c n), 0)
  g r := gw (S := Y.N r.hd) (Y.coins ev dn ls r)
  iff r s := by
    simp only [Lin, Af.ev, rdB_eq, add_zero, gates, Fintype.sum_unique, LinearMap.sum_apply, LinearMap.smulRight_apply,
      Algebra.smul_def, mul_comm (algebraMap F2 C.K _), LinearMap.comp_apply, LinearMap.proj_apply]
/-- The messages and opened columns of b are those that the symbols s spell. -/
structure Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop where
  y : ∀ c, Y.y r.hd (ls c) b.y = fun x => rd s ((e r.hd).y c x)
  g : Y.m2 (b.m 1) = vp fun n => rd s ((e r.hd).g n)
  P1 : ∀ c, Y.mP (b.m 2) (ls c) = vp fun n => rd s ((e r.hd).P1 c n)
  P' : ∀ c, Y.mP' (b.m 2) (ls c) = vp fun n => rd s ((e r.hd).P' c n)
  P2 : ∀ c, Y.m4 (b.m 3) (ls c) = vp fun n => rd s ((e r.hd).P2 c n)
  v : Y.mv (b.m 4) = fun c n => rd s ((e r.hd).v c n)
  Jp : ∀ c, Y.mJ (b.m 4) (ls c) = vp fun n => rd s ((e r.hd).Jp c n)
  g' : Y.m6 (b.m 5) = vp fun n => s ((e r.hd).g' n)
  col : ∀ q i, Y.col (b.col (Y.ix (Y.c6 (r.st 5).ρ q))) i = s ((e r.hd).col q i)
end Node

section gate
variable {K W J I V' Gk Gm : Type} [Field K] [Algebra F2 K] [Fintype W] [Fintype J] [Fintype I] [Fintype Gm] {dl : ℕ}
  (ga : Gm → (Gk → K) → K)
/-- The right side of the third check is linear in (v, v_0) plus gates on the vectors Ve, each affine in v. -/
structure Gated (fin : (V' → K) → K × K × K → K[X] → K[X] → K) (Ve : Type) [Fintype Ve] where
  (a a0 : (V' → K) → K × K × K → K[X] →ₗ[K] K)
  c : (V' → K) → K × K × K → K
  va : (V' → K) → K × K × K → Ve → Gk → (K[X] →ₗ[K] K) × K
  g : (V' → K) → K × K × K → Ve → Gm → K
  eq : ∀ l r v v₀, fin l r v v₀ = a l r v + a0 l r v₀ + c l r +
    ∑ w, ∑ j, g l r w j * ga j fun n => (va l r w n).1 v + (va l r w n).2
/-- The arithmetisation needs ONE vector, if each symbol is a single entry or a gate on a row that holds entries of v,
entries of the public row c(r), and zeros. -/
noncomputable def arith {N N' Sy Bx : Type} [Fintype Sy] [Fintype Bx] (a : ClaimLayer.Arith K W J I V' N N' Sy Bx dl)
    (ι : Sy → Gm ⊕ N) (κ : Gk → Option (N ⊕ N')) (h : ∀ s x, MvPolynomial.eval x (a.S s) =
      (ι s).elim (fun j => ga j fun n => (κ n).elim 0 x) fun n => x (.inl n)) : Gated ga a.fin Unit where
  a l r := ∑ s, a.ΓZ l r s • (ι s).elim (fun _ => 0) a.ent
  a0 l r := ∑ i, (∏ i' ∈ univ.erase i, a.Lg i' (a.o i') (ClaimLayer.co r i')) •
    ∑ d ∈ range (#(a.D i) - 1), ClaimLayer.co r i ^ (5 * d) • a.ent0 i d
  c := 0
  va _ r _ n := (κ n).elim 0 (Sum.elim (fun n => (a.ent n, 0)) fun n => (0, a.cZ r n))
  g l r _ j := ∑ s, if ι s = .inl j then a.ΓZ l r s else 0
  eq l r v v₀ := by
    have x : ∀ o : Option (N ⊕ N'), let z : (K[X] →ₗ[K] K) × K := o.elim 0 (Sum.elim (fun n => (a.ent n, 0)) fun n => (0, a.cZ r n))
        z.1 v + z.2 = o.elim 0 (Sum.elim (fun n => a.ent n v) (a.cZ r)) := by rintro (_ | _ | _) <;> simp
    simp only at x
    simp only [x, ClaimLayer.Arith.fin, ClaimLayer.Arith.sym, ClaimLayer.Arith.Ψ, h, Fintype.sum_unique, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Pi.zero_apply, add_zero, sum_mul, ite_mul, zero_mul]
    rw [add_right_comm, sum_comm (s := (univ : Finset Gm)), ← sum_add_distrib]
    exact congrArg₂ _ (sum_congr rfl fun s _ => by cases ι s <;> simp) rfl
end gate

namespace Seven
variable (Z : Seven C F2 B C.K) {Gk Gm : Type} [Fintype Gm] (ga : Gm → (Gk → C.K) → C.K)
/-- Where the messages of the leaf protocol stand among the symbols V; ports enter through y alone, by affine forms. -/
structure Enc (V Q Ve : Type) [Fintype Ve] where
  (η v v₀ : (V → B) →ₗ[B] C.K[X])
  P : Fin 3 → (V → B) →ₗ[B] C.K[X]
  z : (V → B) →ₗ[B] B[X]
  col : Q → Z.W → V
  y : C.Hd → Z.I → Af B C.K V
  dP : ∀ hd q i s, (P i s).natDegree ≤ (Z.n hd q).dg i
  dv : ∀ s, (v s).degree < Z.k₀ ∧ (v₀ s).degree < Z.k₀
  dz : ∀ s, (z s).degree < (Z.μ * Z.k₀ + Module.finrank F2 C.K * Z.μ : ℕ)
  same : ∀ hd q, let n := Z.n hd q; let n' := Z.n hd default
    n.D = n'.D ∧ n.lam = n'.lam ∧ n.γ = n'.γ ∧ n.γ0 = n'.γ0 ∧ n.fin = n'.fin ∧ ∀ i ρ, (Z.cr hd q i ρ).1 = (Z.cr hd default i ρ).1
  gt : ∀ hd, Gated ga (Z.n hd default).fin Ve
  /-- the opened strata, listed -/
  es : C.Chal → Q → Z.St
  es_eq : ∀ ρ a, a ∈ (Z.draw (Z.c7 ρ)).1.1 ↔ ∃ q, es ρ q = a
variable {Z ga} {Q Ve : Type} [Fintype Q] [Fintype Ve] (e : Z.Enc ga V Q Ve)
def Enc.at (r : C.Rec) (q : Q) : B := Z.pt (e.es (r.st 6).ρ q, (Z.draw (Z.c7 (r.st 6).ρ)).2 (e.es (r.st 6).ρ q))
structure Enc.Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop where
  y : ∀ ι, (Z.n r.hd b.y).y ι = (e.y r.hd ι).ev s
  η : Z.mη (b.m 1) = e.η s
  P : Z.mP (b.m 2) = e.P 0 s ∧ Z.mP (b.m 3) = e.P 1 s ∧ Z.mP (b.m 4) = e.P 2 s
  v : Z.mv (b.m 5) = e.v s ∧ Z.mv₀ (b.m 5) = e.v₀ s
  z : Z.mz (b.m 6) = e.z s
  col : ∀ q, Z.orc b.col (e.at r q) = s ∘ e.col q
variable (Z) in
def rs (r : C.Rec) : C.K × C.K × C.K := (Z.cr r.hd default 0 (r.st 2).ρ, Z.cr r.hd default 1 (r.st 3).ρ, Z.cr r.hd default 2 (r.st 4).ρ)
noncomputable def evB (x : C.K) (f : (V → B) →ₗ[B] C.K[X]) : (V → B) →ₗ[B] C.K := (leval x).restrictScalars B ∘ₗ f
theorem evB_eq (x : C.K) (f : (V → B) →ₗ[B] C.K[X]) (s) : evB x f s = (f s).eval x := rfl
def Enc.Four (r : C.Rec) (s : V → B) : Prop := let n := Z.n r.hd default; let l := Z.c2 (r.st 1).ρ; let c := Z.c6 (r.st 5).ρ
  ∑ a ∈ n.D 0, (e.P 0 s).eval a = ∑ ι, ClaimLayer.monv (n.lam ι) l * (e.y r.hd ι).ev s ∧
  ∑ a ∈ n.D 1, (e.P 1 s).eval a = (e.P 0 s).eval (Z.rs r).1 ∧ ∑ a ∈ n.D 2, (e.P 2 s).eval a = (e.P 1 s).eval (Z.rs r).2.1 ∧
  (e.P 2 s).eval (Z.rs r).2.2 = n.fin l (Z.rs r) (e.v s) (e.v₀ s) ∧
  aeval c.1.1.1 (Z.y.rd (e.z s)) = (e.v s + Polynomial.C c.1.2.1 * e.v₀ s).eval c.1.1.1
noncomputable def Enc.four : HLin ga e.Four where
  Bf := Unit
  Ve := Ve
  Cn := Fin 5
  ub x _ := ![0, 0, 0, 0, 1] x
  a r := let n := Z.n r.hd default; let l := Z.c2 (r.st 1).ρ; let c := Z.c6 (r.st 5).ρ; let g := e.gt r.hd
    ![(∑ a ∈ n.D 0, evB a (e.P 0) - ∑ ι, ClaimLayer.monv (n.lam ι) l • (e.y r.hd ι).1, -∑ ι, ClaimLayer.monv (n.lam ι) l * (e.y r.hd ι).2),
      (∑ a ∈ n.D 1, evB a (e.P 1) - evB (Z.rs r).1 (e.P 0), 0), (∑ a ∈ n.D 2, evB a (e.P 2) - evB (Z.rs r).2.1 (e.P 1), 0),
      ((g.a l (Z.rs r)).restrictScalars B ∘ₗ e.v + (g.a0 l (Z.rs r)).restrictScalars B ∘ₗ e.v₀ - evB (Z.rs r).2.2 (e.P 2),
        g.c l (Z.rs r)),
      (-(evB c.1.1.1 e.v + c.1.2.1 • evB c.1.1.1 e.v₀), 0)]
  γ r _ := (aeval (Z.c6 (r.st 5).ρ).1.1.1).toLinearMap ∘ₗ Z.y.rd ∘ₗ e.z.restrictScalars F2
  va r w n := let x := (e.gt r.hd).va (Z.c2 (r.st 1).ρ) (Z.rs r) w n; (x.1.restrictScalars B ∘ₗ e.v, x.2)
  g r := ![0, 0, 0, (e.gt r.hd).g (Z.c2 (r.st 1).ρ) (Z.rs r), 0]
  iff r s := by
    simp only [Fin.forall_fin_succ, Enc.Four, (e.gt r.hd).eq, Af.ev, IsEmpty.forall_iff, and_true, Matrix.cons_val_zero,
      Matrix.cons_val_succ, zero_mul, sum_const_zero, add_zero, Pi.zero_apply, LinearMap.sub_apply, LinearMap.sum_apply, evB_eq,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, Fintype.sum_unique,
      one_mul, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, eval_add, eval_mul, eval_C, mul_add, sum_add_distrib]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;> constructor <;> intro h <;>
      first | linear_combination h | linear_combination -h
/-- The last check at the opened points: a native test and one affine form a point. -/
noncomputable def Enc.five : HLin ga fun r (s : V → B) => ∀ q, ClaimLayer.Agr Z.x Z.y (Z.n r.hd default) Z.τ Z.𝓘 Z.iM (Z.c1 (r.st 0).ρ)
    (AdjoinRoot.mk _ (e.η s)) (Z.rs r) (Z.c6 (r.st 5).ρ) (e.z s) (e.at r q) (s ∘ e.col q) :=
  ((HLin.pure ga fun r : C.Rec => ∀ q, ClaimLayer.Free (AdjoinRoot.root (ClaimLayer.Mod (Z.c1 (r.st 0).ρ).1)) (e.at r q)).and (HLin.linB ga (fun r q =>
    let o := Z.c1 (r.st 0).ρ; let c := Z.c6 (r.st 5).ρ; let n := Z.n r.hd default; let x := e.at r q
    leval x ∘ₗ e.z - (∑ i, (Z.y.R' Z.𝓘 Z.iM (n.γ (Z.rs r) + c.1.2.1 • n.γ0 (Z.rs r)) c.1.1.1 c.2 i).eval x • LinearMap.proj (e.col q i) +
      (Z.y.m c.1.1.1).eval x • ClaimLayer.piOf Z.τ o.1 c.1.2.2 ∘ₗ LinearMap.mulLeft B (Ring.inverse (algebraMap B _ x - AdjoinRoot.root _)) ∘ₗ
        (∑ i, (LinearMap.proj (e.col q i) : _ →ₗ[B] B).smulRight (Z.x.ψ o i) -
          (AdjoinRoot.mkₐ (ClaimLayer.Mod o.1)).toLinearMap.restrictScalars B ∘ₗ e.η))) 0)).congr fun r s => by
    simp only [ClaimLayer.Agr, ClaimLayer.Agrees, ClaimLayer.qu, forall_and, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.smulRight_apply, LinearMap.mulLeft_apply,
      smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    rfl
/-- The verifier of the leaf protocol: one form on bits, the vectors Ve. -/
noncomputable def Enc.hlin := e.four.and e.five
theorem Enc.lin_iff {r s b} (h : e.Reads r s b) : (e.Four r s ∧ ∀ q, ClaimLayer.Agr Z.x Z.y (Z.n r.hd default) Z.τ Z.𝓘 Z.iM (Z.c1 (r.st 0).ρ)
    (AdjoinRoot.mk _ (e.η s)) (Z.rs r) (Z.c6 (r.st 5).ρ) (e.z s) (e.at r q) (s ∘ e.col q)) ↔
    Z.acc r.hd b.col (b.τ 6) (r.past 6) (r.st 6).ρ := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := e.same r.hd b.y
  simp only [Body.τ, Rec.past, acc, ClaimLayer.Acc, pre, ClaimLayer.Opens, mem_univ, true_and, e.es_eq, forall_exists_index,
    forall_apply_eq_imp_iff, ClaimLayer.Agr, Seven.η, h.η, h.P, h.v, h.z, a3, a4, a6, ← h.col]
  refine and_congr ?_ Iff.rfl
  simp only [Enc.Four, ← a1, ← a2, ← a5, ← h.y]
  exact ⟨fun ⟨b1, b2, b3, b4, b5⟩ => ⟨e.dP _ _ _ _, e.dP _ _ _ _, e.dP _ _ _ _, (e.dv _).1, (e.dv _).2, e.dz _, b1, b2, b3, b4, b5⟩,
    fun c => ⟨c.c1, c.c2, c.c2', c.c3, c.c4⟩⟩
end Seven
end LoggedLedger
