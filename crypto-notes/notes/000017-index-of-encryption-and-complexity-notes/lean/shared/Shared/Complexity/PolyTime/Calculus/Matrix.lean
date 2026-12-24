import Shared.Complexity.PolyTime.Calculus.MoreNumbers
import Shared.Complexity.PolyTime.Tactic

/-! Groups and fields that may be too large to list, matrices, and bijections. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {R ι κ μ : α → Type} [∀ a, Coded (R a)]
  [∀ a, Coded (ι a)] [∀ a, Coded (κ a)] [∀ a, Coded (μ a)]

attribute [polytime] PTime.listSumInt PTime.sumInt PTime.finAdd PTime.finSub PTime.powConstInt

/-! ## Negation and inversion -/

/-- Negation is computed in polynomial time. -/
structure PNeg (e : α → Tree) (R : α → Type) [∀ a, Coded (R a)] [∀ a, AddCommGroup (R a)] : Prop where
  neg : PTime (ext e R) fun p => -p.2

section Group
variable [∀ a, AddCommGroup (R a)] {f g : ∀ a, R a}
theorem PNeg.pull (h : PNeg e R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PNeg e' fun a => R (φ a) :=
  ⟨h.neg.pull _ (hφ.ext_map _)⟩
theorem PNeg.const (R : Type) [Coded R] [Finite R] [AddCommGroup R] : PNeg e fun _ => R := ⟨.of_finite fun x : R => -x⟩
@[polytime] theorem PTime.neg' (h : PNeg e R) (hf : PTime e f) : PTime e fun a => -f a :=
  PTime.subst (f := fun a (x : R a) => -x) h.neg hf
@[polytime] theorem PTime.sub' (h : PAdd e R) (h' : PNeg e R) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a - g a := (PTime.add h hf (.neg' h' hg)).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem PNeg.pi [∀ a, Finite (ι a)] (hι : Listed e ι) (h : PNeg e R) : PNeg e fun a => ι a → R a :=
  ⟨.lam (by ptime) (.neg' (f := fun p : Σ p : Σ a, ι a → R a, ι p.1 => p.1.2 p.2) (by ptime) (by ptime))⟩
@[ptime] theorem PNeg.prod [∀ a, AddCommGroup (ι a)] (hι : PNeg e ι) (h : PNeg e R) : PNeg e fun a => ι a × R a :=
  ⟨.pair (.neg' (by ptime) PTime.var.fst) (.neg' (by ptime) PTime.var.snd)⟩
@[polytime] theorem PNeg.of_listed [∀ a, Finite (R a)] (hR : Listed e R) (h : PAdd e R) : PNeg e R :=
  ⟨.of_unique (p := fun (p : Σ a, R a) x => x + p.2 = 0) (by ptime) (by ptime) fun _ _ => eq_neg_iff_add_eq_zero.symm⟩
end Group

/-- A family of fields, possibly of exponential size, whose elements have short codes and whose operations are computed
in polynomial time. -/
structure PField (e : α → Tree) (R : α → Type) [∀ a, Coded (R a)] [∀ a, Field (R a)] : Prop where
  add : PAdd e R
  mul : PMul e R
  neg : PNeg e R
  inv : PTime (ext e R) fun p => p.2⁻¹

section Field
variable [∀ a, Field (R a)] {f g : ∀ a, R a}
theorem PField.pull (h : PField e R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PField e' fun a => R (φ a) :=
  ⟨h.add.pull φ hφ, h.mul.pull φ hφ, h.neg.pull φ hφ, h.inv.pull _ (hφ.ext_map _)⟩
theorem PField.const (R : Type) [Coded R] [Finite R] [Field R] : PField e fun _ => R :=
  ⟨.const R, .const R, .const R, .of_finite fun x : R => x⁻¹⟩
@[polytime] theorem PField.of_listed [∀ a, Finite (R a)] (hR : Listed e R) (h : PAdd e R) (h' : PMul e R) : PField e R :=
  ⟨h, h', .of_listed hR h, by ptime⟩
@[polytime] theorem PTime.inv' (h : PField e R) (hf : PTime e f) : PTime e fun a => (f a)⁻¹ :=
  PTime.subst (f := fun a (x : R a) => x⁻¹) h.inv hf
@[ptime] theorem PTime.divField (h : PField e R) (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a / g a :=
  (PTime.mul h.mul hf (.inv' h hg)).congr fun _ => div_eq_mul_inv ..
end Field

/-! ## Matrices -/
section Shape
variable [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] {M : ∀ a, Matrix (ι a) (κ a) (R a)}

@[ptime] theorem PTime.matrixOf {f : ∀ a, ι a → κ a → R a} (h : PTime e f) : PTime e fun a => Matrix.of (f a) := h
/-- A matrix as a table of rows. -/
theorem PTime.rows (h : PTime e M) : PTime e (β := fun a => ι a → κ a → R a) fun a i j => M a i j := h
@[ptime] protected theorem PTime.transpose (hκ : Listed e κ) (h : PTime e M) : PTime e fun a => (M a).transpose :=
  have := h.rows.listed
  PTime.matrixOf (f := fun a j i => M a i j) (by polytime)
@[ptime] protected theorem PTime.submatrix {ι' κ' : α → Type} [∀ a, Coded (ι' a)] [∀ a, Coded (κ' a)] [∀ a, Finite (ι' a)]
    [∀ a, Finite (κ' a)] {r : ∀ a, ι' a → ι a} {c : ∀ a, κ' a → κ a} (h : PTime e M) (hr : PTime e r) (hc : PTime e c) :
    PTime e fun a => (M a).submatrix (r a) (c a) :=
  have := hr.listed
  have := hc.listed
  PTime.matrixOf (f := fun a i j => M a (r a i) (c a j)) (by polytime)
@[ptime] theorem Bounded.matrix (hι : Listed e ι) (hκ : Listed e κ) (h : Bounded e R) :
    Bounded e fun a => Matrix (ι a) (κ a) (R a) := show Bounded e fun a => ι a → κ a → R a by ptime
@[ptime] theorem PAdd.matrix [∀ a, AddCommMonoid (R a)] (hι : Listed e ι) (hκ : Listed e κ) (h : PAdd e R) :
    PAdd e fun a => Matrix (ι a) (κ a) (R a) := show PAdd e fun a => ι a → κ a → R a by ptime
@[ptime] theorem PNeg.matrix [∀ a, AddCommGroup (R a)] (hι : Listed e ι) (hκ : Listed e κ) (h : PNeg e R) :
    PNeg e fun a => Matrix (ι a) (κ a) (R a) := PNeg.pi hι (.pi hκ h)
end Shape

section Ring
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] [∀ a, Fintype (μ a)] [∀ a, CommRing (R a)]
  {M : ∀ a, Matrix (ι a) (κ a) (R a)} {x y : ∀ a, ι a → R a}

@[ptime] protected theorem PTime.dotProduct (h : PAdd e R) (h' : PMul e R) (hx : PTime e x) (hy : PTime e y) :
    PTime e fun a => dotProduct (x a) (y a) :=
  have := hx.listed
  show PTime e fun a => ∑ i, x a i * y a i by ptime
@[ptime] protected theorem PTime.mulVec {z : ∀ a, κ a → R a} (h : PAdd e R) (h' : PMul e R) (hM : PTime e M)
    (hz : PTime e z) : PTime e fun a => (M a).mulVec (z a) :=
  have := hM.rows.listed
  have := hz.listed
  show PTime e fun a i => ∑ j, M a i j * z a j by polytime
@[ptime] protected theorem PTime.vecMul (h : PAdd e R) (h' : PMul e R) (hκ : Listed e κ) (hx : PTime e x)
    (hM : PTime e M) : PTime e fun a => Matrix.vecMul (x a) (M a) :=
  have := hx.listed
  show PTime e fun a j => ∑ i, x a i * M a i j by polytime
@[ptime] theorem PTime.matrixMul {N : ∀ a, Matrix (κ a) (μ a) (R a)} (h : PAdd e R) (h' : PMul e R) (hμ : Listed e μ)
    (hM : PTime e M) (hN : PTime e N) : PTime e fun a => M a * N a :=
  have := hM.rows.listed
  have := hN.rows.listed
  PTime.matrixOf (f := fun a i k => ∑ j, M a i j * N a j k) (by polytime)
@[ptime] protected theorem PTime.diagonal [∀ a, DecidableEq (ι a)] (h : PAdd e R) (hx : PTime e x) :
    PTime e fun a => Matrix.diagonal (x a) :=
  have := hx.listed
  PTime.matrixOf (f := fun a i j => if i = j then x a i else 0) (by ptime)
@[ptime] theorem PTime.matrixOne [∀ a, DecidableEq (ι a)] (h : PAdd e R) (h' : PMul e R) (hι : Listed e ι) :
    PTime e fun a => (1 : Matrix (ι a) (ι a) (R a)) := PTime.diagonal (x := fun _ _ => 1) h (by ptime)
@[ptime] theorem PTime.matrixSmul {c : ∀ a, R a} (h : PMul e R) (hκ : Listed e κ) (hc : PTime e c) (hM : PTime e M) :
    PTime e fun a => c a • M a :=
  have := hM.rows.listed
  PTime.matrixOf (f := fun a i j => c a * M a i j) (by polytime)
@[ptime] theorem PTime.matrixPow [∀ a, DecidableEq (ι a)] {A : ∀ a, Matrix (ι a) (ι a) (R a)} {n : α → ℕ} (h : PAdd e R)
    (h' : PMul e R) (hA : PTime e A) (hn : PTime e n) : PTime e fun a => A a ^ n a :=
  have hι := hA.rows.listed
  .recurrence (σ := fun a i => A a ^ i) (f := fun a _ X => X * A a) (.matrix hι hι h.bounded) (fun _ _ _ => pow_succ ..) hn
    ((PTime.matrixOne h h' hι).congr fun _ => pow_zero _) (by polytime)
@[ptime] protected theorem PTime.trace {A : ∀ a, Matrix (ι a) (ι a) (R a)} (h : PAdd e R) (hA : PTime e A) :
    PTime e fun a => (A a).trace :=
  have := hA.rows.listed
  show PTime e fun a => ∑ i, A a i i by polytime
end Ring

/-! ## Bijections and permutations -/
section Equiv
variable [∀ a, Finite (ι a)] {σ : ∀ a, ι a ≃ κ a} {π ρ : ∀ a, Equiv.Perm (ι a)}

@[ptime] theorem PTime.equivCoe (h : PTime e σ) : PTime e (β := fun a => ι a → κ a) fun a => ⇑(σ a) := h
/-- A bijection is computed when its table is. -/
theorem PTime.equiv (h : PTime e fun a i => σ a i) : PTime e σ := h
@[ptime] theorem PTime.equivRefl (h : Listed e ι) : PTime e fun a => Equiv.refl (ι a) := .equiv (.lam h .var)
@[ptime] theorem PTime.permOne (h : Listed e ι) : PTime e fun a => (1 : Equiv.Perm (ι a)) := .equivRefl h
@[ptime] theorem PTime.equivSymm [∀ a, Finite (κ a)] (h : PTime e σ) : PTime e fun a => (σ a).symm :=
  .equiv (.equiv_symm (h.equivCoe.listed.of_surjective h.equivCoe.unlam fun a => (σ a).surjective) h.equivCoe)
@[ptime] theorem PTime.equivTrans [∀ a, Finite (κ a)] {τ : ∀ a, κ a ≃ μ a} (h : PTime e σ) (h' : PTime e τ) :
    PTime e fun a => (σ a).trans (τ a) :=
  have := h.equivCoe.listed
  .equiv (show PTime e fun a i => τ a (σ a i) by polytime)
@[ptime] theorem PTime.permMul (h : PTime e π) (h' : PTime e ρ) : PTime e fun a => π a * ρ a := h'.equivTrans h
@[ptime] theorem PTime.permInv (h : PTime e π) : PTime e fun a => (π a)⁻¹ := h.equivSymm
@[ptime] protected theorem PTime.swap [∀ a, DecidableEq (ι a)] {i j : ∀ a, ι a} (h : Listed e ι) (hi : PTime e i)
    (hj : PTime e j) : PTime e fun a => Equiv.swap (i a) (j a) :=
  .equiv (PTime.congr (f := fun a k => if k = i a then j a else if k = j a then i a else k) (by ptime)
    fun _ => funext (Equiv.swap_apply_def _ _))
@[ptime] theorem Bounded.equiv (hι : Listed e ι) (h : Bounded e κ) : Bounded e fun a => ι a ≃ κ a :=
  Bounded.of_codes (β := fun a => ι a → κ a) (by ptime) (fun _ σ => σ) fun _ _ => rfl
@[ptime] theorem PTime.permProd {l : ∀ a, List (Equiv.Perm (ι a))} (h : Listed e ι) (hl : PTime e l) :
    PTime e fun a => (l a).prod :=
  (PTime.foldl (f := fun _ x y => x * y) (.equiv h h.bounded) hl (.permOne h) (by ptime)).congr fun _ => List.prod_eq_foldl
@[ptime] theorem PTime.permPow {n : α → ℕ} (h : PTime e π) (hn : PTime e n) : PTime e fun a => π a ^ n a :=
  (PTime.permProd h.equivCoe.listed (hn.replicate h)).congr fun _ => (List.prod_replicate ..).symm
end Equiv

end Complexity
