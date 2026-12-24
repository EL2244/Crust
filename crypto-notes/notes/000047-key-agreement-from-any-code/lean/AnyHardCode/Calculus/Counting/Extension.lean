import AnyHardCode.Calculus.Trees
import Shared.Complexity.PolyTime.Search.Field

/-! # Shares in a larger field

Counting uses shares in a field `K` with more elements than there are things to count. Writing them in unary would cost too
much, so each share is written coordinate by coordinate over the small field. This file lifts the rules that we need. -/

noncomputable section
namespace AnyHardCode
open Complexity

/-- A finite extension of `F`, with a basis. -/
structure Extension (F : Type) [Field F] [Fintype F] [Coded F] : Type 1 where
  K : Type
  [field : Field K] [fintype : Fintype K] [coded : Coded K] [algebra : Algebra F K]
  dim : ℕ
  basis : Module.Basis (Fin dim) F K

attribute [instance] Extension.field Extension.fintype Extension.coded Extension.algebra

namespace Extension

/-- One coordinate. -/
@[simp] def coord {F : Type} [Field F] [Fintype F] [Coded F] (E : Extension F) (k : E.K) (b : Fin E.dim) : F := E.basis.repr k b

section
variable {α : Type} {α' : Type} {e : α → Tree} {e' : α' → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)]
  [∀ a, Coded (F a)] {E : ∀ a, Extension (F a)}

/-- The large field is listed, and its operations and coordinates take polynomial time. -/
structure Efficient (e : α → Tree) (E : ∀ a, Extension (F a)) : Prop where
  ring : PRing e fun a => (E a).K
  dim : PTime e fun a => (E a).dim
  coords : PTime (ext e fun a => (E a).K) fun p => (E p.1).coord p.2

theorem Efficient.pull (h : Efficient e E) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Efficient e' fun a => E (φ a) :=
  ⟨h.ring.pull φ hφ, h.dim.pull φ hφ,
    (h.coords.pull (fun p : Σ a, (E (φ a)).K => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => (E a).K) :)⟩

attribute [ptime] Efficient.ring Efficient.dim

@[ptime] theorem Efficient.listed (h : Efficient e E) : Listed e fun a => (E a).K := h.ring.listed
@[ptime] theorem Efficient.add (h : Efficient e E) : PAdd e fun a => (E a).K := h.ring.add
@[ptime] theorem Efficient.mul (h : Efficient e E) : PMul e fun a => (E a).K := h.ring.mul

/-- An extension of polynomial size can be found in polynomial time. -/
theorem exists_efficient {k : α → ℕ} (hF : PRing e F) (hk : PTime e k) (pos : ∀ a, 0 < k a)
    (small : PBound e fun a => Fintype.card (F a) ^ k a) : ∃ E : ∀ a, Extension (F a), Efficient e E ∧ ∀ a, (E a).dim = k a :=
  let ⟨K⟩ := ComputedExtension.of_small (.of_listed hF.listed hF.add hF.mul) hF.listed hk pos small
  ⟨fun a => ⟨K.L a, k a, .ofEquivFun (K.coordinates a)⟩,
    ⟨⟨K.listed hF.listed hk small, K.pfield.add, K.pfield.mul⟩, hk, K.ptime_iff.1 .var⟩, fun _ => rfl⟩

variable {k : ∀ a, (E a).K} {b : ∀ a, Fin (E a).dim}

@[ptime] theorem Efficient.coord (h : Efficient e E) (hk : PTime e k) (hb : PTime e b) :
    PTime e fun a => (E a).coord (k a) (b a) :=
  .app (fun a => (E a).coord (k a)) b (h.coords.pull (fun a => ⟨a, k a⟩) hk.ptree_ext) hb

/-- To find an element from its coordinates, try all elements. -/
theorem Efficient.of_coords (h : Efficient e E) (hk : PTime e fun a b => (E a).coord (k a) b) : PTime e k :=
  .of_unique (p := fun a x => (E a).coord x = (E a).coord (k a)) h.listed (.eq h.coords hk.weaken) fun a _ =>
    (E a).basis.equivFun.injective.eq_iff

theorem Efficient.basis (hF : PRing e F) (h : Efficient e E) (hb : PTime e b) : PTime e fun a => (E a).basis (b a) :=
  h.of_coords (by simp only [Extension.coord, Module.Basis.repr_self_apply]; by_parts)

@[ptime] theorem Efficient.smul {s : ∀ a, F a} (hF : PRing e F) (h : Efficient e E) (hs : PTime e s) (hk : PTime e k) :
    PTime e fun a => s a • k a :=
  h.of_coords (.congr (f := fun a b => s a * (E a).coord (k a) b) (by by_parts) (by simp))

end

variable {F : Type} [Field F] [Fintype F] [Coded F] {ι ι' κ τ σ : Type} [Fintype ι] [Coded ι] [Fintype ι']
  [Coded ι'] [Fintype κ] [Coded κ] [Fintype τ] [Coded τ] [Fintype σ] [Coded σ]

/-- The shares in the large field, from their coordinates. -/
def shares {ι : Type} [Fintype ι] [Coded ι] (E : Extension F) (c : ι × Fin E.dim → F) (i : ι) : E.K := ∑ b, c (i, b) • E.basis b

@[simp] theorem repr_shares (E : Extension F) (c : ι × Fin E.dim → F) (i : ι) (b : Fin E.dim) :
    E.basis.repr (E.shares c i) b = c (i, b) :=
  congrFun (E.basis.repr_sum_self _) b

efficient shares by exact hE.of_coords (by simp only [coord, Module.Basis.repr_sum_self]; by_parts)

/-- A gate on coordinates, in which all the coordinates of share `i` carry `A i`. -/
@[efficient] abbrev line (E : Extension F) (Ξ : Gate F (ι × Fin E.dim)) (A : ι → Line F) : Line F := gate Ξ fun p => A p.1

/-- The gate that is given by linear equations over the large field. -/
@[efficient] def equations (E : Extension F) (f : E.K → (ι → E.K) → κ → E.K) (linear : Gate.IsLinear f) :
    Gate F (ι × Fin E.dim) :=
  .ofEquations (fun s c (k : κ × Fin E.dim) => E.coord (f (s • 1) (fun i => E.shares c i) k.1) k.2) fun a s c s' c' k => by
    have shares (i) : E.shares (fun p => a * c p + c' p) i = algebraMap F E.K a * E.shares c i + E.shares c' i :=
      E.basis.ext_elem (by simp [← Algebra.smul_def])
    simp only [shares, ← Algebra.algebraMap_eq_smul_one, map_add, map_mul]
    rw [linear, ← Algebra.smul_def]
    simp

@[simp] theorem shares_equations {E : Extension F} {f : E.K → (ι → E.K) → κ → E.K} {linear : Gate.IsLinear f} {s : F}
    {c : ι × Fin E.dim → F} : (E.equations f linear).Shares s c ↔ ∀ k, f (algebraMap F E.K s) (E.shares c) k = 0 := by
  simp only [equations, Gate.shares_ofEquations, Prod.forall, Algebra.algebraMap_eq_smul_one]
  exact forall_congr' fun _ => E.basis.forall_coord_eq_zero_iff

/-- The gate `Ξ` with further shares, which are the linear functions `f` of the old ones. -/
@[efficient] def extend (E : Extension F) (Ξ : Gate F (ι × Fin E.dim)) (f : (ι → E.K) → κ → E.K)
    (linear : Gate.IsLinear fun (_ : E.K) => f) : Gate F ((ι ⊕ κ) × Fin E.dim) :=
  Ξ.preimage (fun _ c p => c (.inl p.1, p.2)) (fun _ _ _ _ _ _ => rfl) ⊓
  E.equations (fun _ c k => c (.inr k) - f (fun i => c (.inl i)) k) fun a s c s' c' k => by
    linear_combination -linear a s (fun i => c (.inl i)) s' (fun i => c' (.inl i)) k

theorem shares_extend {E : Extension F} {Ξ : Gate F (ι × Fin E.dim)} {f : (ι → E.K) → κ → E.K} {linear} {s : F}
    {c : (ι ⊕ κ) × Fin E.dim → F} : (E.extend Ξ f linear).Shares s c ↔
      (Ξ.Shares s fun p => c (.inl p.1, p.2)) ∧ ∀ k, E.shares c (.inr k) = f (fun i => E.shares c (.inl i)) k := by
  simp [extend, sub_eq_zero]

open Classical in
/-- The further shares come for free if they carry the true line. -/
@[efficient] def annotate (E : Extension F) (Ξ : Gate F (ι × Fin E.dim)) (A : ι → Line F) (f : (ι → E.K) → κ → E.K)
    (linear : Gate.IsLinear fun (_ : E.K) => f) : E.line Ξ A ⊢ E.line (E.extend Ξ f linear) (Sum.elim A fun _ => .blank F) :=
  AnyHardCode.annotate (κ := κ × Fin E.dim) Ξ
    ((E.extend Ξ f linear).preimage (fun _ c p => c (p.1.elim (fun i => .inl (i, p.2)) fun k => .inr (k, p.2)))
      fun _ _ _ _ _ _ => rfl)
    (fun p => A p.1) (fun s c h => ⟨fun p => E.coord (f (E.shares c) p.1) p.2, Gate.shares_preimage.2 <|
      shares_extend.2 ⟨h, fun k => E.basis.sum_repr (f (E.shares c) k)⟩⟩) ≫
  AnyHardCode.linear _ _ (fun p : (ι ⊕ κ) × Fin E.dim => p.1.elim (fun i => .inl (i, p.2)) fun k => .inr (k, p.2)) (fun p => p)
    (fun _ => 1) (fun p => .ofEq (by rcases p with ⟨_ | _, _⟩ <;> rfl)) fun s c h => by simpa using h

/-- Coordinate `b` of `x` times a product is a bilinear form in the coordinates of the factors, with these coefficients. -/
def weight (E : Extension F) (x : E.K) (j j' b : Fin E.dim) : F := E.coord (x * (E.basis j * E.basis j')) b

efficient weight by exact hE.coord (.mul hE.mul hx (.mul hE.mul (hE.basis fieldF hj) (hE.basis fieldF hj'))) hb

theorem repr_product (E : Extension F) (x : E.K) (c : ι × Fin E.dim → F) (c' : ι' × Fin E.dim → F) (i i' b) :
    E.basis.repr (x * (E.shares c i * E.shares c' i')) b = ∑ j, ∑ j', E.weight x j j' b * (c (i, j) * c' (i', j')) := by
  simp only [shares, Finset.sum_mul_sum, smul_mul_smul_comm]
  simp [weight, Finset.mul_sum, mul_comm (c _ * c' _)]

open Classical in
/-- **Products, and then sums of them.** The product `t` of the shares `l t` and `r t` is first placed on the line `C t`. Each
term `u` then moves a multiple of the product `source u` to the input `target u`. -/
@[efficient] def quadratic [DecidableEq κ] (E : Extension F) (Ξ : Gate F (ι × Fin E.dim)) (Ξ' : Gate F (ι' × Fin E.dim))
    (Θ : Gate F (κ × Fin E.dim)) (A : ι → Line F) (A' : ι' → Line F) (C : τ → Line F) (B : κ → Line F) (l : τ → ι) (r : τ → ι')
    (source : σ → τ) (target : σ → κ) (coef : σ → E.K) (d : ∀ t, A (l t) ⋏ A' (r t) ⊢ C t)
    (d' : ∀ u, C (source u) ⊢ B (target u))
    (maps : ∀ s c s' c' c'', Ξ.Shares s c → Ξ'.Shares s' c' → (∀ k, E.shares c'' k =
      ∑ u, if target u = k then coef u * (E.shares c (l (source u)) * E.shares c' (r (source u))) else 0) →
        Θ.Shares (s * s') c'') :
    E.line Ξ A ⋏ E.line Ξ' A' ⊢ E.line Θ B :=
  let J := Fin E.dim × Fin E.dim
  let weight (v : σ × J × Fin E.dim) : F := E.weight (coef v.1) v.2.1.1 v.2.1.2 v.2.2
  let terms : Gate F (τ × J) := Θ.sumsOf (fun v : σ × J × Fin E.dim => (source v.1, v.2.1)) (fun v => (target v.1, v.2.2)) weight
  products Ξ Ξ' terms (fun p => A p.1) (fun p => A' p.1) (fun t => (l t.1, t.2.1)) (fun t => (r t.1, t.2.2))
    (fun s c s' c' h h' => Gate.shares_sumsOf.2 <| maps s c s' c' _ h h' fun k => E.basis.ext_elem fun b => by
      simp [weight, apply_ite (E.basis.repr · b), repr_product, Fintype.sum_prod_type, J, ite_and]) ≫
  (inGate terms fun t => d t.1) ≫
  AnyHardCode.linear terms Θ (fun v : σ × J × Fin E.dim => (source v.1, v.2.1)) (fun v => (target v.1, v.2.2)) weight
    (fun v => d' v.1) fun _ _ => Gate.shares_sumsOf.1

end Extension

end AnyHardCode
