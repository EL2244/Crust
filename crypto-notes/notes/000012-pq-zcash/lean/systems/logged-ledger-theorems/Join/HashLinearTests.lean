import Extraction.NodeChecksLinear
/-! Hash-linear tests, as data: affine conditions, forms on bits and gates on vectors, on symbols V; coefficients read from a record, shape fixed. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.NodeRounds
variable {B K : Type} [Field B] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [IsScalarTower F2 B K]
  {Gk Gm : Type} [Fintype Gm] (ga : Gm → (Gk → K) → K)
/-- An affine form of a condition. -/
abbrev Af (B K V : Type) [Field B] [Field K] [Algebra B K] := ((V → B) →ₗ[B] K) × K
def Af.ev {V : Type} (a : Af B K V) (s : V → B) : K := a.1 s + a.2
/-- P r is a list of conditions Cn. Forms on bits Bf enter with fixed weights ub; gates ga are weighed on vectors Ve
of affine forms. The index types and ub do not read the record. -/
structure HLin {Rc V : Type} (P : Rc → (V → B) → Prop) where
  (Bf Ve Cn : Type)
  [fB : Fintype Bf] [fV : Fintype Ve] [fC : Fintype Cn]
  ub : Cn → Bf → K
  a : Rc → Cn → Af B K V
  γ : Rc → Bf → (V → B) →ₗ[F2] K
  va : Rc → Ve → Gk → Af B K V
  g : Rc → Cn → Ve → Gm → K
  iff : ∀ r s, (∀ e, (a r e).ev s + ∑ φ, ub e φ * γ r φ s + ∑ w, ∑ j, g r e w j * ga j (fun n => (va r w n).ev s) = 0) ↔ P r s
attribute [instance] HLin.fB HLin.fV HLin.fC

namespace HLin
variable {Rc Rc' V V' : Type}
/-- Affine conditions only. -/
def lin {Cn : Type} [Fintype Cn] (a : Rc → Cn → Af B K V) : HLin ga fun r s => ∀ e, (a r e).ev s = 0 where
  Bf := Empty
  Ve := Empty
  Cn := Cn
  ub := 0
  a := a
  γ := 0
  va := 0
  g := 0
  iff _ _ := by simp
variable {ga}
def congr {P Q : Rc → (V → B) → Prop} (t : HLin ga P) (h : ∀ r s, P r s ↔ Q r s) : HLin ga Q :=
  { t with iff := fun r s => (t.iff r s).trans (h r s) }
/-- Other records, and symbols placed by a map that may read the record. -/
def comap {P : Rc → (V → B) → Prop} (t : HLin ga P) (f : Rc' → Rc) (ι : Rc' → V → V') :
    HLin ga fun r (s : V' → B) => P (f r) (s ∘ ι r) where
  Bf := t.Bf
  Ve := t.Ve
  Cn := t.Cn
  ub := t.ub
  a r e := ((t.a (f r) e).1 ∘ₗ LinearMap.funLeft B B (ι r), (t.a (f r) e).2)
  γ r φ := t.γ (f r) φ ∘ₗ LinearMap.funLeft F2 B (ι r)
  va r w n := ((t.va (f r) w n).1 ∘ₗ LinearMap.funLeft B B (ι r), (t.va (f r) w n).2)
  g r := t.g (f r)
  iff r s := t.iff (f r) (s ∘ ι r)
noncomputable def all {ι : Type} [Fintype ι] {P : ι → Rc → (V → B) → Prop} (t : ∀ i, HLin ga (P i)) :
    HLin ga fun r s => ∀ i, P i r s where
  Bf := Σ i, (t i).Bf
  Ve := Σ i, (t i).Ve
  Cn := Σ i, (t i).Cn
  ub e φ := Pi.single (M := fun i => (t i).Bf → K) e.1 ((t e.1).ub e.2) φ.1 φ.2
  a r e := (t e.1).a r e.2
  γ r φ := (t φ.1).γ r φ.2
  va r w := (t w.1).va r w.2
  g r e w := Pi.single (M := fun i => (t i).Ve → Gm → K) e.1 ((t e.1).g r e.2) w.1 w.2
  iff r s := by
    rw [Sigma.forall]
    refine forall_congr' fun i => Iff.trans (forall_congr' fun e => ?_) ((t i).iff r s)
    rw [Fintype.sum_sigma, Fintype.sum_sigma, sum_eq_single i (fun j _ n => by simp [Pi.single_eq_of_ne n]) (by simp),
      sum_eq_single i (fun j _ n => by simp [Pi.single_eq_of_ne n]) (by simp)]
    simp
def and {P Q : Rc → (V → B) → Prop} (t : HLin ga P) (u : HLin ga Q) : HLin ga fun r s => P r s ∧ Q r s where
  Bf := t.Bf ⊕ u.Bf
  Ve := t.Ve ⊕ u.Ve
  Cn := t.Cn ⊕ u.Cn
  ub := Sum.elim (fun e => Sum.elim (t.ub e) 0) fun e => Sum.elim 0 (u.ub e)
  a r := Sum.elim (t.a r) (u.a r)
  γ r := Sum.elim (t.γ r) (u.γ r)
  va r := Sum.elim (t.va r) (u.va r)
  g r := Sum.elim (fun e => Sum.elim (t.g r e) 0) fun e => Sum.elim 0 (u.g r e)
  iff r s := by simp [← t.iff, ← u.iff]
variable (ga)
/-- A test of the record alone is a constant 0 or 1. -/
noncomputable def pure (q : Rc → Prop) : HLin ga fun r (_ : V → B) => q r :=
  (lin ga fun r (_ : Unit) => (0, if q r then 0 else 1)).congr fun r s => by simp [Af.ev]
/-- B-linear forms with values in B that must agree with constants. -/
noncomputable def linB {Cn : Type} [Fintype Cn] (a : Rc → Cn → (V → B) →ₗ[B] B) (c : Rc → Cn → B) :
    HLin ga fun r s => ∀ e, a r e s = c r e :=
  (lin ga fun r e => (Algebra.linearMap B K ∘ₗ a r e, -algebraMap B K (c r e))).congr fun r s => by
    simp [Af.ev, add_neg_eq_zero, (algebraMap B K).injective.eq_iff]
/-- A symbol is another symbol or a constant: weights 0 and 1. -/
noncomputable def ties {Cn : Type} [Fintype Cn] (x : Rc → Cn → V) (y : Rc → Cn → V ⊕ B) :
    HLin ga fun r s => ∀ e, s (x r e) = (y r e).elim s id :=
  (linB ga (fun r e => LinearMap.proj (x r e) - (y r e).elim (fun v => LinearMap.proj v) 0) fun r e => (y r e).elim 0 id).congr
    fun r s => forall_congr' fun e => by cases y r e <;> simp [sub_eq_zero]
end HLin

section close
variable {J I A1 A2 T2 E σ Q : Type} [Fintype B] [Fintype K] [Fintype J] [Fintype I] [Fintype A1] [Fintype A2] [Fintype T2]
  [Fintype E] (S : Sys F2 B K J I A1 A2 T2 E σ Q) {Rt Cp H Ca Rc : Type} [Fintype Rt] [Fintype Cp] [Fintype H] [Fintype Ca]
/-- The gates of S as functions. -/
noncomputable def gates (j : Fin S.m) (v : Fin S.k → K) : K := MvPolynomial.eval v (S.gate j)
variable {S} {P : Rc → (Ca × Bool × Rt → B) → Prop} (t : HLin (gates S) P)
noncomputable def Af.aff (H : Type) (a : Af B K (Ca × Bool × Rt)) : Aff K Ca Rt H := (fun v => a.1 (Pi.single v 1), 0, a.2)
/-- The shape and the coefficients of a hash-linear test. -/
def HLin.shape (prev : Ca → Option Ca) (x0 : Ca) : Shape S Ca t.Bf t.Ve t.Cn := ⟨prev, x0, t.ub, 0⟩
noncomputable def HLin.coef (H : Type) (r : Rc) : Coef S Rt H Ca t.Bf t.Ve t.Cn :=
  ⟨fun e => (t.a r e).aff H, fun φ v j => t.γ r φ (Pi.single v (S.β j)), fun w n => (t.va r w n).aff H, t.g r⟩
theorem HLin.test (p : St B K Rt Cp → St B K Rt Cp) (hw : H → Rt → K) (prev x0 r bl st sel) :
    Test p hw (t.shape prev x0) (t.coef H r) bl st sel 0 ↔ P r (sym p bl st) := by
  have a : ∀ a : Af B K (Ca × Bool × Rt), aff p hw bl st sel (a.aff H) = a.ev (sym p bl st) := fun a => by
    simp only [aff, Af.aff, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Af.ev]
    rw [LinearMap.pi_apply_eq_sum_univ a.1 (sym p bl st)]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
  have b : ∀ φ, bits p (t.coef H r) bl st φ = t.γ r φ (sym p bl st) := fun φ => by
    conv_rhs => rw [← univ_sum_single (sym p bl st), map_sum]
    refine sum_congr rfl fun v _ => ?_
    conv_rhs => rw [← S.β.sum_repr (sym p bl st v), ← LinearMap.single_apply F2 (fun _ => B), map_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, map_smul, Algebra.smul_def, mul_comm]; rfl
  have v : ∀ w, vec p hw (t.shape prev x0) (t.coef H r) bl st sel w = fun n => (t.va r w n).ev (sym p bl st) :=
    fun w => funext fun n => by simp [vec, HLin.shape, HLin.coef, a]
  rw [← t.iff, Test]
  simp only [v, b]
  simp only [HLin.shape, HLin.coef, a, gates, Pi.zero_apply]
end close
end LoggedLedger
