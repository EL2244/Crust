import Join.NodesNest
import Join.ApprovalKind
import Join.MessageTailTests
/-! The verifier of the approval (three coins, hashed tail) is hash-linear: one form on bits, one product. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car Seven
variable {C : Car} {B Cp V Gk Gm : Type} [Field B] [Algebra F2 B] [Algebra F2 C.K] [Algebra B C.K] [IsScalarTower F2 B C.K]
  [Fintype B] [Fintype Cp] [Fintype V] [Fintype Gm] {ga : Gm → (Gk → C.K) → C.K}
/-- The approval's first two tests: x gives e, f, v by additive forms and constants, t and H give the tail; gate j is a product. -/
noncomputable def tailLin {Rc S : Type} [Fintype S] (o : S ↪ C.K) (x : Rc → Fin 3 → S → ((V → B) →ₗ[F2] C.K) × C.K)
    (t : Fin 2 → S → (V → B) →ₗ[B] C.K) (H : (V → B) →ₗ[B] C.K[X]) (dH : ∀ s, (H s).natDegree ≤ 2 * Fintype.card S - 2)
    (z : Rc → (S ⊕ S ⊕ S → C.K) × C.K) (j : Gm) (n n' : Gk) (ne : n' ≠ n) (hj : ∀ v, ga j v = v n * v n') :
    HLin ga fun r s => ApprovalProof.tests o (fun σ => (x r 0 σ).1 s + (x r 0 σ).2) (fun σ => (x r 1 σ).1 s + (x r 1 σ).2)
      (fun σ => (x r 2 σ).1 s + (x r 2 σ).2) ((t 0 · s), (t 1 · s), H s) (z r) where
  Bf := Unit
  Ve := Unit
  Cn := Bool
  ub b _ := cond b 1 0
  a r b := cond b (∑ p, (z r).1 p • p.elim (t 0) (Sum.elim (t 1) fun σ => evB (o σ) H),
    -∑ p, (z r).1 p * (p.elim (x r 0) (Sum.elim (x r 1) (x r 2))).2) (-evB (z r).2 H, 0)
  γ r _ := -∑ p, (z r).1 p • (p.elim (x r 0) (Sum.elim (x r 1) (x r 2))).1
  va r _ m := (evB (z r).2 ((Lagrange.interpolate univ o).restrictScalars B ∘ₗ LinearMap.pi (t (if m = n then 0 else 1))), 0)
  g _ b _ i := cond b 0 (if i = j then 1 else 0)
  iff r s := by
    simp only [Bool.forall_bool, ApprovalProof.tests, dH, true_and, Af.ev, cond_true, cond_false, Fintype.sum_unique, zero_mul, add_zero,
      sum_const_zero, ite_mul, one_mul, sum_ite_eq', mem_univ, if_true, hj, if_neg ne, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, smul_eq_mul, evB_eq, Fintype.sum_sum_type, ApprovalProof.brk, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply,
      LinearMap.add_apply, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    refine and_comm.trans (and_congr ?_ (neg_add_eq_zero.trans eq_comm))
    constructor <;> intro h <;> linear_combination h

namespace Ap
variable (Z : Ap C B C.K) (ga) in
/-- Where the hashed messages stand among the symbols V. Weights read neither ports nor messages. -/
structure Enc (V Q : Type) where
  R : Z.H → (V → B) →ₗ[B] B[X]
  W : Z.U → (V → B) →ₗ[B] B[X]
  y : Z.P → (V → B) →ₗ[B] C.K
  /-- the public shift of the parts -/
  y0 : C.Rec → Z.P → C.K
  col : Q → Z.H ⊕ ApprovalProof.Rw Z.D Z.U → V
  deg : ∀ s, ApprovalProof.Low Z.d (R · s) ∧ ApprovalProof.Low (Z.d + Fintype.card Z.I) (W · s)
  same : ∀ hd q r y, (Z.n hd q).a r y = (Z.n hd default).a r 0
  es : C.Chal → Q → Z.St
  es_eq : ∀ ρ a, a ∈ (Z.draw (Z.c3 ρ)).1.1 ↔ ∃ q, es ρ q = a
  /-- the test on parts and tail (tailLin) -/
  A : C.Rec → (V → B) → Prop
  t : HLin ga A
variable {Z : Ap C B C.K} {Q : Type} [Fintype Q] (e : Z.Enc ga V Q)
def Enc.at (r : C.Rec) (q : Q) : B := Z.pt (e.es (r.st 2).ρ q, (Z.draw (Z.c3 (r.st 2).ρ)).2 (e.es (r.st 2).ρ q))
structure Enc.Reads (r : C.Rec) (s : V → B) (b : C.Body) : Prop where
  R : Z.mR (b.m 1) = (e.R · s)
  y : Z.my r.hd b.y (r.st 0).ρ (b.m 1) = fun p => e.y p s + e.y0 r p
  W : Z.mW r.hd b.y (r.st 0).ρ (b.m 1) (r.st 1).ρ (b.m 2) = (e.W · s)
  ok : e.A r s ↔ Z.ok r.hd b.y (r.st 0).ρ (r.st 1).ρ (b.m 1)
  col : ∀ q, Z.orc b.col (e.at r q) = (fun h => s (e.col q (.inl h)), fun i => s (e.col q (.inr i)))
/-- The sum, and the fits of R and W at the opened points. -/
noncomputable def Enc.lin (r : C.Rec) : Z.U ⊕ Q × (Z.H ⊕ Z.U) → (V → B) →ₗ[B] B
  | .inl u => ∑ ω, leval (Z.x ω) ∘ₗ e.W u - Z.κ.coord u ∘ₗ ∑ p, Z.dl (Z.c2 (r.st 1).ρ) p • e.y p
  | .inr (q, .inl h) => leval (e.at r q) ∘ₗ e.R h - (LinearMap.proj (e.col q (.inl h)) +
      LinearMap.proj h ∘ₗ Z.Γ (Z.c1 (r.st 0).ρ).1 ∘ₗ LinearMap.funLeft B B fun i => e.col q (.inr i))
  | .inr (q, .inr u) => leval (e.at r q) ∘ₗ e.W u - (LinearMap.proj (e.col q (.inr (.inr (0, u)))) +
      Z.M.eval (e.at r q) • LinearMap.proj (e.col q (.inr (.inr (1, u)))) + ∑ i, (ApprovalProof.wt (Z.n r.hd default) Z.κ Z.x
        (Z.c1 (r.st 0).ρ).2 0 (Z.dl (Z.c2 (r.st 1).ρ)) i u).eval (e.at r q) • LinearMap.proj (e.col q (.inr (.inl i))))
noncomputable def Enc.rhs (r : C.Rec) : Z.U ⊕ Q × (Z.H ⊕ Z.U) → B :=
  Sum.elim (Z.κ.repr (∑ p, Z.dl (Z.c2 (r.st 1).ρ) p * e.y0 r p)) 0
noncomputable def Enc.hlin := e.t.and (HLin.linB ga e.lin e.rhs)
end Ap
end LoggedLedger
