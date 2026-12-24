import Mathlib
import Foundations.Circuit.Boolean
import Foundations.Extra

/-! A map between abelian groups is affine (`IsAddAffine`) if it is an additive map plus a constant. Such maps are
closed under composition, finite sums, case distinctions, tuples and projections. An affine map from n bits to m
bits has a circuit of size m(n + 1) (`IsAddAffine.hasCirc`). -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift

variable {A M N : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N]

/-- `f` is the sum of an additive map and a constant. Over `F2`, every additive map is linear. -/
@[fun_prop] def IsAddAffine (f : A → M) : Prop := ∀ x y, f (x + y) + f 0 = f x + f y

namespace IsAddAffine

variable {f g : A → M}

/-- The additive part of `f`. -/
def linear (h : IsAddAffine f) : A →+ M :=
  .mk' (fun x => f x - f 0) fun x y => by rw [eq_sub_of_add_eq (h x y)]; abel

/-- An affine map is its additive part plus its value at zero. -/
theorem apply_eq (h : IsAddAffine f) (x : A) : f x = h.linear x + f 0 := (sub_add_cancel _ _).symm

theorem congr (h : IsAddAffine f) (e : ∀ x, g x = f x) : IsAddAffine g := funext e ▸ h

theorem of_additive (h : ∀ x y, f (x + y) = f x + f y) : IsAddAffine f := fun x y => by
  rw [h, show f 0 = 0 from map_zero (AddMonoidHom.mk' f h), add_zero]

@[fun_prop] theorem id : IsAddAffine fun x : A => x := of_additive fun _ _ => rfl
@[fun_prop] theorem const (c : M) : IsAddAffine fun _ : A => c := fun _ _ => rfl

@[fun_prop] theorem comp {g : M → N} (hg : IsAddAffine g) (hf : IsAddAffine f) : IsAddAffine fun x => g (f x) :=
  fun x y => by
    simp only [hg.apply_eq (f _)]
    rw [add_add_add_comm, ← map_add, hf, map_add, add_add_add_comm]

/-- Composing with any kind of additive map (a linear map, a ring homomorphism) keeps a map affine. -/
theorem map {F : Type} [FunLike F M N] [AddHomClass F M N] (L : F) (h : IsAddAffine f) :
    IsAddAffine fun x => L (f x) := (of_additive (map_add L)).comp h

@[fun_prop] theorem add (hf : IsAddAffine f) (hg : IsAddAffine g) : IsAddAffine fun x => f x + g x := fun x y => by
  rw [add_add_add_comm, hf, hg, add_add_add_comm]

theorem sum_mem {ι : Type} (s : Finset ι) {f : ι → A → M} (h : ∀ i ∈ s, IsAddAffine (f i)) :
    IsAddAffine fun x => ∑ i ∈ s, f i x := fun x y => by
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi x y

@[fun_prop] theorem sum {ι : Type} (s : Finset ι) {f : ι → A → M} (h : ∀ i, IsAddAffine (f i)) :
    IsAddAffine fun x => ∑ i ∈ s, f i x := sum_mem s fun i _ => h i

@[fun_prop] theorem ite (c : Prop) [Decidable c] (hf : IsAddAffine f) (hg : IsAddAffine g) :
    IsAddAffine fun x => if c then f x else g x := by
  split_ifs
  exacts [hf, hg]

theorem dite (c : Prop) [Decidable c] {f : c → A → M} {g : ¬c → A → M} (hf : ∀ h, IsAddAffine (f h))
    (hg : ∀ h, IsAddAffine (g h)) : IsAddAffine fun x => if h : c then f h x else g h x := by
  split_ifs
  exacts [hf _, hg _]

section Products
variable {ι : Type} {δ : ι → Type} [∀ i, AddCommGroup (δ i)]

@[fun_prop] theorem apply (i : ι) : IsAddAffine fun x : ∀ i, δ i => x i := of_additive fun _ _ => rfl
@[fun_prop] theorem pi {f : A → ∀ i, δ i} (h : ∀ i, IsAddAffine fun x => f x i) : IsAddAffine fun x i => f x i :=
  fun x y => funext fun i => h i x y
theorem eval {f : A → ∀ i, δ i} (h : IsAddAffine f) (i : ι) : IsAddAffine fun x => f x i := (apply i).comp h
@[fun_prop] theorem fst {f : A → M × N} (h : IsAddAffine f) : IsAddAffine fun x => (f x).1 :=
  fun x y => congrArg Prod.fst (h x y)
@[fun_prop] theorem snd {f : A → M × N} (h : IsAddAffine f) : IsAddAffine fun x => (f x).2 :=
  fun x y => congrArg Prod.snd (h x y)
@[fun_prop] theorem prodMk {g : A → N} (hf : IsAddAffine f) (hg : IsAddAffine g) : IsAddAffine fun x => (f x, g x) :=
  fun x y => Prod.ext (hf x y) (hg x y)

end Products

@[fun_prop] theorem const_smul {R : Type} [DistribSMul R M] (c : R) (h : IsAddAffine f) :
    IsAddAffine fun x => c • f x := (of_additive (smul_add c)).comp h

section Ring
variable {R : Type} [Ring R] {f : A → R}

@[fun_prop] theorem mul_const (h : IsAddAffine f) (c : R) : IsAddAffine fun x => f x * c :=
  (of_additive (f := (· * c)) fun a b => add_mul a b c).comp h

end Ring

section Polynomials
open MvPolynomial
variable {σ R : Type} [CommRing R] {f : A → R}

@[fun_prop] theorem C (h : IsAddAffine f) : IsAddAffine fun x => (MvPolynomial.C (f x) : MvPolynomial σ R) := h.map _
end Polynomials

section Bits
variable [Bits A] [LinearBits A] [Bits M] [LinearBits M]

/-- Between spaces of strings, such a map is affine in the sense of Section 12.1: each output bit is a sum of input bits
and a constant. -/
theorem isAffine (h : IsAddAffine f) : IsAffine f :=
  funext h.apply_eq ▸ (IsAffine.of_additive h.linear.map_add).add (.const _)

/-- An affine map from n bits to m bits has a circuit of size m(n + 1). -/
theorem hasCirc (h : IsAddAffine f) : HasCirc f (len M * (len A + 1)) := h.isAffine.hasCirc

end Bits

end IsAddAffine

end Pke.IndependentFactors.Shift
