import Shared.Quantum.Entropy.Basic

/-! # Subsystems given by functions on the basis

Let the basis state `x` consist of a part `f x` that is kept and a part `g x` that is discarded. The state of the first part is
`reduce f g ρ`. This one operation covers partial traces over any registers, reordering of registers, and measurement in the
computational basis: a register that occurs in both `f` and `g` has been measured. The entropy of the result depends only on
which basis states `f` and `g` tell apart. -/

noncomputable section
namespace Shared.Quantum
open Matrix Finset
open scoped ComplexOrder
variable {Ω Ω' A B E F : Type} [Fintype Ω]

open Classical in
/-- Apply |x⟩ ↦ |f x⟩|g x⟩ to `ρ`, and discard the second register. -/
def reduce (f : Ω → A) (g : Ω → E) (ρ : Op Ω) : Op A :=
  of fun a b => ∑ x, ∑ y, if f x = a ∧ f y = b ∧ g x = g y then ρ x y else 0

theorem reduce_apply [DecidableEq A] [DecidableEq E] (f : Ω → A) (g : Ω → E) (ρ : Op Ω) (a b : A) :
    reduce f g ρ a b = ∑ x, ∑ y, if f x = a ∧ f y = b ∧ g x = g y then ρ x y else 0 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr

theorem reduce_congr (f : Ω → A) {g : Ω → E} {g' : Ω → F} (h : ∀ x y, g x = g y ↔ g' x = g' y) (ρ : Op Ω) :
    reduce f g ρ = reduce f g' ρ := by
  classical
  ext a b
  rw [reduce_apply, reduce_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => if_congr (by rw [h]) rfl rfl

theorem sum_mul_reduce [Fintype A] [DecidableEq E] (f : Ω → A) (g : Ω → E) (ρ : Op Ω) (M : A → A → ℂ) :
    ∑ a, ∑ b, M a b * reduce f g ρ a b = ∑ x, ∑ y, if g x = g y then M (f x) (f y) * ρ x y else 0 := by
  classical
  simp only [reduce_apply, mul_sum]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ => ?_)
  rw [sum_eq_single (f x, f y) (fun p _ hp => ?_) (by simp)]
  · simp
  · rw [ite_eq_right fun h => hp (Prod.ext h.1.symm h.2.1.symm), mul_zero]

/-- A subsystem of a subsystem. -/
theorem reduce_reduce [Fintype A] (f' : A → B) (g' : A → F) (f : Ω → A) (g : Ω → E) (ρ : Op Ω) :
    reduce f' g' (reduce f g ρ) = reduce (fun x => f' (f x)) (fun x => (g' (f x), g x)) ρ := by
  classical
  ext c d
  have := sum_mul_reduce f g ρ fun a b => if f' a = c ∧ f' b = d ∧ g' a = g' b then 1 else 0
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [reduce_apply, this, reduce_apply]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by by_cases h : g x = g y <;> simp [h]

theorem reduce_submatrix [Fintype Ω'] (f : Ω' → A) (g : Ω' → E) (ρ : Op Ω) (e : Ω' ≃ Ω) :
    reduce f g (ρ.submatrix e e) = reduce (fun x => f (e.symm x)) (fun x => g (e.symm x)) ρ := by
  classical
  ext a b
  rw [reduce_apply, reduce_apply]
  exact Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => by simp

theorem traceRight_eq_reduce [Fintype A] [Fintype B] (ρ : Op (A × B)) : traceRight ρ = reduce Prod.fst Prod.snd ρ := by
  classical
  ext a b
  simp [reduce_apply, traceRight_apply, Fintype.sum_prod_type, ite_and]

theorem traceLeft_eq_reduce [Fintype A] [Fintype B] (ρ : Op (A × B)) : traceLeft ρ = reduce Prod.snd Prod.fst ρ := by
  rw [traceLeft_eq_traceRight, traceRight_eq_reduce]
  exact reduce_submatrix _ _ ρ (Equiv.prodComm B A)

/-- Keeping everything and discarding a copy of `g` is a measurement of `g`. -/
theorem reduce_id_apply [DecidableEq E] (g : Ω → E) (ρ : Op Ω) (x y : Ω) :
    reduce (fun x => x) g ρ x y = if g x = g y then ρ x y else 0 := by
  classical simp [reduce_apply, ite_and]

/-- A register `g` is classical in `ρ` if there are no entries between its different values. Then it may be measured. -/
theorem reduce_id_eq_self {g : Ω → E} {ρ : Op Ω} (h : ∀ x y, g x ≠ g y → ρ x y = 0) : reduce (fun x => x) g ρ = ρ := by
  classical
  ext x y
  rw [reduce_id_apply]
  exact ite_eq_left_iff.2 fun hg => (h x y hg).symm

theorem reduce_id_fst [Fintype A] [DecidableEq A] [Fintype B] (ρ : Op (A × B)) :
    reduce (fun x => x) Prod.fst ρ = controlled (branch ρ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b <;> simp [reduce_id_apply, controlled_apply, branch_apply, h]

/-! ## Kraus operators -/

variable [DecidableEq A] [Fintype E]

/-- The Kraus operator for the discarded value `e`. -/
def reduceKraus [DecidableEq E] (f : Ω → A) (g : Ω → E) (e : E) : Matrix A Ω ℂ := of fun a x => if f x = a ∧ g x = e then 1 else 0

theorem reduce_eq_sum [DecidableEq E] (f : Ω → A) (g : Ω → E) (ρ : Op Ω) :
    reduce f g ρ = ∑ e, reduceKraus f g e * ρ * (reduceKraus f g e)ᴴ := by
  ext a b
  simp only [reduce_apply, Matrix.sum_apply, Matrix.mul_assoc, mul_apply, mul_sum]
  refine Eq.symm (sum_comm.trans (sum_congr rfl fun x _ => sum_comm.trans (sum_congr rfl fun y _ => ?_)))
  rw [sum_eq_single (g x) (fun e _ he => by simp [reduceKraus, he.symm]) (by simp)]
  by_cases h₁ : f x = a <;> by_cases h₂ : f y = b ∧ g x = g y <;> simp [reduceKraus, h₁, h₂, eq_comm (a := g y)]

variable [Fintype A]

omit [Fintype Ω] in
theorem sum_reduceKraus [DecidableEq Ω] [DecidableEq E] {f : Ω → A} {g : Ω → E} (h : ∀ x y, f x = f y → g x = g y → x = y) :
    ∑ e, (reduceKraus f g e)ᴴ * reduceKraus f g e = 1 := by
  ext x y
  rw [Matrix.sum_apply, sum_eq_single (g y) (fun e _ he => by simp [mul_apply, reduceKraus, he.symm]) (by simp), mul_apply,
    sum_eq_single (f y) (fun a _ ha => by simp [reduceKraus, ha.symm]) (by simp)]
  by_cases e : x = y
  · subst e; simp [reduceKraus]
  · have : ¬(f x = f y ∧ g x = g y) := fun both => e (h x y both.1 both.2)
    simp [reduceKraus, this, e]

theorem posSemidef_reduce {ρ : Op Ω} (h : ρ.PosSemidef) (f : Ω → A) (g : Ω → E) : (reduce f g ρ).PosSemidef := by
  classical
  rw [reduce_eq_sum]
  exact posSemidef_sum _ fun e _ => h.mul_mul_conjTranspose_same _

theorem IsDensity.reduce {ρ : Op Ω} (hρ : IsDensity ρ) {f : Ω → A} {g : Ω → E} (h : ∀ x y, f x = f y → g x = g y → x = y) :
    IsDensity (reduce f g ρ) := by
  classical
  refine ⟨posSemidef_reduce hρ.posSemidef f g, ?_⟩
  rw [reduce_eq_sum, trace_sum, sum_congr rfl fun e _ => trace_mul_cycle _ _ _, ← trace_sum, ← Finset.sum_mul,
    sum_reduceKraus h, one_mul, hρ.trace_eq_one]

/-! ## Entropy -/

attribute [local irreducible] vonNeumannEntropy reduce
variable [Fintype B] [DecidableEq B] [Fintype F] {ρ : Op Ω}

private theorem entropy_reduce_comp (hρ : ρ.PosSemidef) (f : Ω → A) (g : Ω → E) {j : A → B} (hj : j.Injective) :
    vonNeumannEntropy (reduce (fun x => j (f x)) g ρ) = vonNeumannEntropy (reduce f g ρ) := by
  have K : reduceKraus j (fun _ => ()) () = basisMap j := by ext; simp [reduceKraus, basisMap_apply, eq_comm]
  rw [reduce_congr _ (g' := fun x => ((), g x)) (by simp), ← reduce_reduce j (fun _ => ()) f g, reduce_eq_sum j,
    Fintype.sum_unique, K, (isIsometry_basisMap hj).vonNeumannEntropy_conj (posSemidef_reduce hρ f g).1]

omit [Fintype F] in
/-- The entropy of a subsystem does not depend on how its basis, or that of the discarded part, is labelled. -/
theorem vonNeumannEntropy_reduce_congr (hρ : ρ.PosSemidef) {f : Ω → A} {f' : Ω → B} {g : Ω → E} {g' : Ω → F}
    (hf : ∀ x y, f x = f y ↔ f' x = f' y) (hg : ∀ x y, g x = g y ↔ g' x = g' y) :
    vonNeumannEntropy (reduce f g ρ) = vonNeumannEntropy (reduce f' g' ρ) := by
  classical
  -- Both subsystems embed the one whose basis is the range of `f`.
  let r (x : Ω) : {a // ∃ x, f x = a} := ⟨f x, x, rfl⟩
  let j (a : {a // ∃ x, f x = a}) : B := f' a.2.choose
  have hj : j.Injective := fun a b h => Subtype.ext (by rw [← a.2.choose_spec, ← b.2.choose_spec]; exact (hf _ _).2 h)
  have e : f' = fun x => j (r x) := funext fun x => (hf _ _).1 (r x).2.choose_spec.symm
  rw [← reduce_congr f' hg, e, entropy_reduce_comp hρ r g hj]
  exact entropy_reduce_comp (j := Subtype.val) hρ r g Subtype.val_injective

/-- In a pure state, the part that is kept and the part that is discarded have the same entropy. -/
theorem vonNeumannEntropy_reduce_ketbra (f : Ω → A) (g : Ω → B) (ψ : Ket Ω) :
    vonNeumannEntropy (reduce f g (ketbra ψ ψ)) = vonNeumannEntropy (reduce g f (ketbra ψ ψ)) := by
  let M : Matrix A B ℂ := of fun a b => (reduceKraus f g b *ᵥ ψ) a
  have h₁ : reduce f g (ketbra ψ ψ) = M * Mᴴ := by
    simp only [reduce_eq_sum, conj_ketbra]; ext; rw [Matrix.sum_apply]; rfl
  have swap (a b) : (reduceKraus g f a *ᵥ ψ) b = M a b := by simp [M, reduceKraus, mulVec, dotProduct, and_comm]
  have h₂ : reduce g f (ketbra ψ ψ) = (Mᴴ * M)ᵀ := by
    simp only [reduce_eq_sum, conj_ketbra]; ext; simp [Matrix.sum_apply, ketbra_apply, swap, mul_apply, mul_comm]
  rw [h₁, h₂, vonNeumannEntropy_transpose (isHermitian_conjTranspose_mul_self M), vonNeumannEntropy_mul_conjTranspose]

/-- The two halves of a pure state have the same entropy. -/
theorem vonNeumannEntropy_traceRight_ketbra (ψ : Ket (A × B)) :
    vonNeumannEntropy (traceRight (ketbra ψ ψ)) = vonNeumannEntropy (traceLeft (ketbra ψ ψ)) := by
  rw [traceRight_eq_reduce, traceLeft_eq_reduce, vonNeumannEntropy_reduce_ketbra]

end Shared.Quantum
