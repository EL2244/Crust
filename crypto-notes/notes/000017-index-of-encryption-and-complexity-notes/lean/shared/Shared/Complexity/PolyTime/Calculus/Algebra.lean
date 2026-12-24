import Shared.Complexity.Math.F2
import Shared.Complexity.PolyTime.Calculus.Types

/-! Arithmetic rules for families of bounded monoids and rings. -/

noncomputable section

namespace Complexity

universe u v

variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {β γ ι κ : α → Type} [∀ a, Coded (β a)]
  [∀ a, Coded (γ a)] [∀ a, Coded (ι a)] [∀ a, Coded (κ a)]

/-- The values are small, and zero and addition are polynomial-time computable. -/
structure PAdd (e : α → Tree) (β : α → Type) [∀ a, Coded (β a)] [∀ a, AddCommMonoid (β a)] : Prop where
  bounded : Bounded e β
  zero : PTime e fun a => (0 : β a)
  add : PTime (ext e fun a => β a × β a) fun p => p.2.1 + p.2.2

/-- The values are small, and one and multiplication are polynomial-time computable. -/
structure PMul (e : α → Tree) (β : α → Type) [∀ a, Coded (β a)] [∀ a, CommMonoid (β a)] : Prop where
  bounded : Bounded e β
  one : PTime e fun a => (1 : β a)
  mul : PTime (ext e fun a => β a × β a) fun p => p.2.1 * p.2.2

section Add
variable [∀ a, AddCommMonoid (β a)] [∀ a, AddCommMonoid (γ a)] {f g : ∀ a, β a}
theorem PAdd.pull (h : PAdd e β) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PAdd e' fun a => β (φ a) :=
  ⟨h.bounded.pull φ hφ, h.zero.pull φ hφ, h.add.pull _ (hφ.ext_map _)⟩
theorem PAdd.const (β : Type) [Coded β] [Finite β] [AddCommMonoid β] : PAdd e fun _ => β :=
  ⟨.const β, .const _, .of_finite fun p : β × β => p.1 + p.2⟩
@[ptime] theorem PTime.zero (h : PAdd e β) : PTime e fun a => (0 : β a) := h.zero
@[ptime] theorem PTime.add (h : PAdd e β) (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a + g a :=
  PTime.subst (f := fun a (p : β a × β a) => p.1 + p.2) h.add (hf.pair hg)
@[ptime] theorem PAdd.prod (h : PAdd e β) (h' : PAdd e γ) : PAdd e fun a => β a × γ a :=
  ⟨h.bounded.prod h'.bounded, h.zero.pair h'.zero,
    show PTime (ext e fun a => (β a × γ a) × β a × γ a) fun p => (p.2.1.1 + p.2.2.1, p.2.1.2 + p.2.2.2) by ptime⟩
@[ptime] theorem PAdd.pi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)]
    [∀ a i, AddCommMonoid (δ a i)] (h : Listed e ι) (h' : PAdd (ext e ι) fun p => δ p.1 p.2) :
    PAdd e fun a => ∀ i, δ a i := by
  refine ⟨.pi h h'.bounded, .lam h h'.zero, .lam (by ptime) (PTime.add ?_ (by ptime) (by ptime))⟩
  exact h'.pull _ (ptree_ext.ext_map ι)
@[ptime] theorem PAdd.zmod {n : α → ℕ} [∀ a, NeZero (n a)] (hn : PTime e n) : PAdd e fun a => ZMod (n a) := by
  refine ⟨(Listed.zmod hn).bounded, .of_val ((PTime.const 0).congr fun _ => ZMod.val_zero), .of_val ?_⟩
  simp only [ZMod.val_add]
  ptime
/-- Summing the entries of a list. -/
@[ptime] theorem PTime.listSum {l : ∀ a, List (β a)} (h : PAdd e β) (hl : PTime e l) : PTime e fun a => (l a).sum :=
  (PTime.foldl (f := fun _ x y => x + y) h.bounded hl h.zero (by ptime)).congr fun _ => List.sum_eq_foldl
@[ptime] theorem PTime.nsmul {n : α → ℕ} (h : PAdd e β) (hn : PTime e n) (hf : PTime e f) :
    PTime e fun a => n a • f a := (listSum h (hn.replicate hf)).congr fun _ => (List.sum_replicate ..).symm
@[ptime] theorem PTime.sumNat {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → ℕ} (hs : PTime e s)
    (hf : PTime (ext e ι) fun p => f p.1 p.2) : PTime e fun a => ∑ i ∈ s a, f a i :=
  (hs.sorted.map hf).listSumNat.congr fun _ => (sum_map_sorted ..).symm
@[ptime] theorem PTime.sum {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → β a} (h : PAdd e β) (hs : PTime e s)
    (hf : PTime (ext e ι) fun p => f p.1 p.2) : PTime e fun a => ∑ i ∈ s a, f a i :=
  (listSum h (hs.sorted.map hf)).congr fun _ => (sum_map_sorted ..).symm
@[ptime] theorem PTime.piSingle [∀ a, Finite (ι a)] [∀ a, DecidableEq (ι a)] {i : ∀ a, ι a} (h : Listed e ι)
    (hβ : PAdd e β) (hi : PTime e i) (hf : PTime e f) : PTime e fun a => (Pi.single (i a) (f a) : ι a → β a) :=
  PTime.congr (f := fun a j => if j = i a then f a else 0) (by ptime) fun _ => funext (Pi.single_apply _ _)
end Add

section Mul
variable [∀ a, CommMonoid (β a)] {f g : ∀ a, β a}
theorem PMul.pull (h : PMul e β) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PMul e' fun a => β (φ a) :=
  ⟨h.bounded.pull φ hφ, h.one.pull φ hφ, h.mul.pull _ (hφ.ext_map _)⟩
theorem PMul.const (β : Type) [Coded β] [Finite β] [CommMonoid β] : PMul e fun _ => β :=
  ⟨.const β, .const _, .of_finite fun p : β × β => p.1 * p.2⟩
@[ptime] theorem PTime.one (h : PMul e β) : PTime e fun a => (1 : β a) := h.one
@[ptime] theorem PTime.mul (h : PMul e β) (hf : PTime e f) (hg : PTime e g) : PTime e fun a => f a * g a :=
  PTime.subst (f := fun a (p : β a × β a) => p.1 * p.2) h.mul (hf.pair hg)
@[ptime] theorem PMul.pi [∀ a, Finite (ι a)] {δ : ∀ a, ι a → Type} [∀ a i, Coded (δ a i)]
    [∀ a i, CommMonoid (δ a i)] (h : Listed e ι) (h' : PMul (ext e ι) fun p => δ p.1 p.2) :
    PMul e fun a => ∀ i, δ a i := by
  refine ⟨.pi h h'.bounded, .lam h h'.one, .lam (by ptime) (PTime.mul ?_ (by ptime) (by ptime))⟩
  exact h'.pull _ (ptree_ext.ext_map ι)
@[ptime] theorem PMul.zmod {n : α → ℕ} [∀ a, NeZero (n a)] (hn : PTime e n) : PMul e fun a => ZMod (n a) := by
  refine ⟨(Listed.zmod hn).bounded, .of_val ?_, .of_val ?_⟩
  · simp only [ZMod.val_one_eq_one_mod]
    ptime
  · simp only [ZMod.val_mul]
    ptime
/-- Multiplying the entries of a list. -/
@[ptime] theorem PTime.listProd {l : ∀ a, List (β a)} (h : PMul e β) (hl : PTime e l) : PTime e fun a => (l a).prod :=
  (PTime.foldl (f := fun _ x y => x * y) h.bounded hl h.one (by ptime)).congr fun _ => List.prod_eq_foldl
@[ptime] theorem PTime.pow {n : α → ℕ} (h : PMul e β) (hf : PTime e f) (hn : PTime e n) :
    PTime e fun a => f a ^ n a := (listProd h (hn.replicate hf)).congr fun _ => (List.prod_replicate ..).symm
@[ptime] theorem PTime.prod {s : ∀ a, Finset (ι a)} {f : ∀ a, ι a → β a} (h : PMul e β) (hs : PTime e s)
    (hf : PTime (ext e ι) fun p => f p.1 p.2) : PTime e fun a => ∏ i ∈ s a, f a i :=
  (listProd h (hs.sorted.map hf)).congr fun _ => (prod_map_sorted ..).symm
end Mul

section Ring
variable [∀ a, CommRing (β a)] {f g : ∀ a, β a} {n : α → ℕ}
@[ptime] theorem PTime.natCast (h : PAdd e β) (h' : PMul e β) (hn : PTime e n) : PTime e fun a => (n a : β a) :=
  (nsmul h hn h'.one).congr fun _ => (nsmul_one _).symm
/-- In listed rings, negation, subtraction and inverses are found by search. -/
@[ptime] theorem PTime.neg [∀ a, Finite (β a)] (hβ : Listed e β) (h : PAdd e β) (hf : PTime e f) :
    PTime e fun a => -f a :=
  of_unique (p := fun a x => x + f a = 0) hβ (by ptime) fun _ _ => eq_neg_iff_add_eq_zero.symm
@[ptime] theorem PTime.sub [∀ a, Finite (β a)] (hβ : Listed e β) (h : PAdd e β) (hf : PTime e f) (hg : PTime e g) :
    PTime e fun a => f a - g a := (add h hf (neg hβ h hg)).congr fun _ => sub_eq_add_neg ..
@[ptime] theorem PTime.ringInverse [∀ a, Finite (β a)] (hβ : Listed e β) (h : PAdd e β) (h' : PMul e β)
    (hf : PTime e f) : PTime e fun a => Ring.inverse (f a) := by
  refine of_unique (p := fun a x => x * f a = 1 ∨ x = 0 ∧ ¬∃ y, f a * y = 1) hβ (by ptime) fun a x => ?_
  rw [← isUnit_iff_exists_inv]
  by_cases hu : IsUnit (f a)
  · simpa [hu] using (Ring.eq_mul_inverse_iff_mul_eq x 1 (f a) hu).symm
  · have : x * f a ≠ 1 := fun h => hu (IsUnit.of_mul_eq_one_right _ h)
    simp [hu, this]
@[ptime] theorem PTime.smulPi [∀ a, Finite (κ a)] {v : ∀ a, κ a → β a} (h : PMul e β) (hf : PTime e f)
    (hv : PTime e v) : PTime e fun a => f a • v a :=
  have := hv.listed
  show PTime e fun a k => f a * v a k by ptime
end Ring

@[ptime] theorem PTime.inv [∀ a, Field (β a)] [∀ a, Finite (β a)] {f : ∀ a, β a} (hβ : Listed e β) (h : PAdd e β)
    (h' : PMul e β) (hf : PTime e f) : PTime e fun a => (f a)⁻¹ :=
  (ringInverse hβ h h' hf).congr fun _ => (Ring.inverse_eq_inv _).symm

@[ptime] theorem PTime.smul [∀ a, AddCommGroup (β a)] [∀ a, Module F2 (β a)] (h : PAdd e β) {c : α → F2}
    {x : ∀ a, β a} (hc : PTime e c) (hx : PTime e x) : PTime e fun a => c a • x a :=
  (PTime.ite (.eq hc (.const 1)) hx h.zero).congr fun a => by
    rcases F2.eq_zero_or_one (c a) with hc | hc <;> simp [hc]

/-! ## Listed rings, and units in them -/

/-- A family of listed rings with computed operations. -/
structure PRing (e : α → Tree) (R : α → Type) [∀ a, Coded (R a)] [∀ a, Finite (R a)] [∀ a, CommRing (R a)] :
    Prop where
  listed : Listed e R
  add : PAdd e R
  mul : PMul e R

variable {R : α → Type} [∀ a, Coded (R a)] [∀ a, Finite (R a)] [∀ a, CommRing (R a)]

theorem PRing.pull (h : PRing e R) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PRing e' fun a => R (φ a) :=
  ⟨h.listed.pull φ hφ, h.add.pull φ hφ, h.mul.pull φ hφ⟩
@[ptime] theorem PRing.zmod {n : α → ℕ} [∀ a, NeZero (n a)] (hn : PTime e n) : PRing e fun a => ZMod (n a) :=
  ⟨.zmod hn, .zmod hn, .zmod hn⟩
@[ptime] theorem PTime.intCast {x : α → ℤ} (h : PRing e R) (hx : PTime e x) : PTime e fun a => (x a : R a) := by
  obtain ⟨listed, add, mul⟩ := h
  have h : PTime e fun a => (((x a).toNat : R a) - ((-x a).toNat : R a)) := by ptime
  refine h.congr fun a => ?_
  conv_lhs => rw [← Int.toNat_sub_toNat_neg (x a), Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

instance {M : Type} [Monoid M] [Coded M] : Coded Mˣ := .comap Units.val Units.val_injective

@[ptime] theorem Listed.units [∀ a, Finite (R a)ˣ] (h : PRing e R) : Listed e fun a => (R a)ˣ := by
  classical
  obtain ⟨listed, add, mul⟩ := h
  refine .of_range (φ := fun _ => Units.val) (l := fun a => (allOf (R a)).filter fun x => decide (∃ y, x * y = 1))
    (fun _ _ => rfl) (by ptime) fun a x => ?_
  simp only [List.mem_filter, mem_allOf, true_and, decide_eq_true_eq, ← isUnit_iff_exists_inv, IsUnit]
omit [∀ a, Finite (R a)] in
@[ptime] theorem PTime.unitsVal {u : ∀ a, (R a)ˣ} (hu : PTime e u) : PTime e fun a => (u a : R a) := hu
@[ptime] theorem PTime.unitsInv {u : ∀ a, (R a)ˣ} (h : PRing e R) (hu : PTime e u) : PTime e fun a => (u a)⁻¹ :=
  PTree.congr (PTime.ringInverse h.listed h.add h.mul hu.unitsVal) fun a => congrArg enc (Ring.inverse_unit (u a)).symm

end Complexity
