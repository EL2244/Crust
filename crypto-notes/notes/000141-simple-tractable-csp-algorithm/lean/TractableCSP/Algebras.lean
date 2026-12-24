import TractableCSP.Definitions

/-!
# Algebras, terms and quotients (Sections 5.1 and 5.2)

An algebra is a type with one idempotent operation w of arity ℓ. It is thereby a first-order structure, and its terms and
subalgebras are Mathlib's. The file ends with the notions in the four propositions: absorbing subalgebras, subdirectly
complete and affine algebras, and invertible terms.
-/

namespace TractableCSP
open Function

/-- An algebra: a set with an idempotent operation of arity ℓ. -/
class Alg (ℓ : outParam ℕ) (A : Type) where
  w : (Fin ℓ → A) → A
  w_const : ∀ a, w (fun _ => a) = a

export Alg (w w_const)
attribute [simp] w_const

variable {ℓ : ℕ} {A B S X J : Type} [Alg ℓ A] [Alg ℓ B] [Alg ℓ S]

theorem w_eq_of_const {x : Fin ℓ → A} {a : A} (h : ∀ i, x i = a) : w x = a := by
  rw [funext h, w_const]

/-- A Taylor algebra. -/
abbrev TaylorAlg (A : Type) [Alg ℓ A] : Prop := IsTaylor (w : (Fin ℓ → A) → A)

/-- The only symbol is w, and its arity is ℓ. -/
inductive OperationSymbol (ℓ : ℕ) : ℕ → Type
  | w : OperationSymbol ℓ ℓ

/-- The signature of an algebra has that function symbol, and no relation symbols. -/
def signature (ℓ : ℕ) : FirstOrder.Language := ⟨OperationSymbol ℓ, fun _ => Empty⟩

instance : (signature ℓ).Structure A where
  funMap | .w => w
  RelMap := nofun

@[simp] theorem funMap_w (x : Fin ℓ → A) : FirstOrder.Language.Structure.funMap (L := signature ℓ) .w x = w x := rfl

/-! ## Products, subalgebras and homomorphisms -/

instance Alg.pi {A : J → Type} [∀ j, Alg ℓ (A j)] : Alg ℓ (∀ j, A j) :=
  ⟨fun x j => w fun i => x i j, fun _ => funext fun _ => w_const _⟩

@[simp] theorem w_apply {A : J → Type} [∀ j, Alg ℓ (A j)] (x : Fin ℓ → ∀ j, A j) (j : J) :
    w x j = w fun i => x i j := rfl

/-- The set is closed under w, so it is a subalgebra or is empty. -/
def Closed (C : Set A) : Prop := (signature ℓ).ClosedUnder .w C

theorem closed_singleton (a : A) : Closed ({a} : Set A) := fun _ => w_eq_of_const

/-- A closed set, to be used as an algebra in its own right. -/
abbrev Subalg (A : Type) [Alg ℓ A] := (signature ℓ).Substructure A

def Subalg.of (C : Set A) (closed : Closed C) : Subalg A := ⟨C, fun | .w => closed⟩

theorem Subalg.of_ne_top {C : Set A} {closed : Closed C} : C ≠ Set.univ → Subalg.of C closed ≠ ⊤ :=
  mt (congrArg SetLike.coe)

instance (C : Subalg A) : Alg ℓ C :=
  ⟨fun x => ⟨w fun i => x i, C.fun_mem .w (fun i => x i) fun i => (x i).2⟩, fun _ => Subtype.ext (w_const _)⟩

/-- The map commutes with w. -/
def IsHom (h : A → B) : Prop := ∀ x : Fin ℓ → A, h (w x) = w fun i => h (x i)

/-- The fibers of a homomorphism are closed, by idempotence. -/
theorem IsHom.closed_fiber {h : A → B} (hom : IsHom h) (b : B) : Closed {a | h a = b} :=
  fun x hx => (hom x).trans (w_eq_of_const hx)

/-- The fibers of a map onto a set with at least two elements are proper. -/
theorem fiber_ne_univ {D E : Type} [Nontrivial E] {π : D → E} (onto : Surjective π) (b : E) : {a | π a = b} ≠ Set.univ := by
  obtain ⟨a, other⟩ := onto.exists.1 (exists_ne b)
  exact fun everything => other (Set.eq_univ_iff_forall.1 everything a)

/-- S is a quotient of A. -/
def HasQuotient (A S : Type) [Alg ℓ A] [Alg ℓ S] : Prop := ∃ π : A → S, IsHom π ∧ Surjective π

/-- The identities of a Taylor operation survive when maps are applied to its arguments and to its value. -/
theorem IsTaylor.comp {D E : Type} {f : (Fin ℓ → D) → D} (taylor : IsTaylor f) (before : E → D) (after : D → E) :
    IsTaylor fun x => after (f fun i => before (x i)) := by
  refine ⟨taylor.1, fun i => ?_⟩
  obtain ⟨left, right, hl, hr, identity⟩ := taylor.2 i
  exact ⟨left, right, hl, hr, fun x y => by simp only [apply_ite before, identity]⟩

theorem IsTaylor.subalg (taylor : TaylorAlg A) (C : Subalg A) : TaylorAlg C := by
  refine ⟨taylor.1, fun i => ?_⟩
  obtain ⟨left, right, hl, hr, identity⟩ := taylor.2 i
  refine ⟨left, right, hl, hr, fun x y => Subtype.ext ?_⟩
  show w (fun _ => Subtype.val _) = w fun _ => Subtype.val _
  simp only [apply_ite Subtype.val, identity]

theorem IsTaylor.quotient (taylor : TaylorAlg A) (quotient : HasQuotient A S) : TaylorAlg S := by
  obtain ⟨π, hom, onto⟩ := quotient
  simpa only [hom _, surjInv_eq] using taylor.comp (surjInv onto) π

/-! ## Terms -/

/-- The terms whose formal variables form the type X. The value of t at x is `t.realize x`. -/
abbrev Term (ℓ : ℕ) (X : Type) := (signature ℓ).Term X

theorem Closed.realize {C : Set A} (closed : Closed C) (t : Term ℓ X) {x : X → A} (mem : ∀ i, x i ∈ C) : t.realize x ∈ C :=
  t.realize_mem (S := Subalg.of C closed) x mem

open FirstOrder.Language in
theorem IsHom.realize {h : A → B} (hom : IsHom h) (t : Term ℓ X) (x : X → A) :
    h (t.realize x) = t.realize fun i => h (x i) :=
  (HomClass.realize_term (⟨h, fun | .w => hom, nofun⟩ : (signature ℓ).Hom A B) (t := t) (v := x)).symm

namespace Term
export FirstOrder.Language.Term (var realize_var realize_subst realize_relabel)

/-- The term w(t₁, …, t_ℓ). -/
def app (t : Fin ℓ → Term ℓ X) : Term ℓ X := .func .w t

@[simp] theorem realize_app (t : Fin ℓ → Term ℓ X) (x : X → A) : (app t).realize x = w fun i => (t i).realize x := rfl

@[simp] theorem realize_const (t : Term ℓ X) (a : A) : t.realize (fun _ => a) = a :=
  (closed_singleton a).realize t fun _ => rfl

@[simp] theorem realize_apply {A : J → Type} [∀ j, Alg ℓ (A j)] (t : Term ℓ X) (x : X → ∀ j, A j) (j : J) :
    t.realize x j = t.realize fun i => x i j :=
  IsHom.realize (h := fun y : ∀ j, A j => y j) (fun _ => rfl) t x

/-- The map x ↦ t(x, c), for a term whose first argument is the variable `none`. -/
def unary (t : Term ℓ (Option X)) (c : X → A) (x : A) : A := t.realize (Option.elim · x c)

/-- The term s(t(x, z), z). -/
def comp (s t : Term ℓ (Option X)) : Term ℓ (Option X) := s.subst (Option.elim · t fun i => .var (some i))

@[simp] theorem unary_comp (s t : Term ℓ (Option X)) (c : X → A) : (s.comp t).unary c = s.unary c ∘ t.unary c := by
  funext x
  simp only [unary, comp, realize_subst, Function.comp]
  exact congrArg s.realize (funext fun i => by cases i <;> rfl)

/-- The n-fold iterate of a term in its first argument. -/
def iterate (t : Term ℓ (Option X)) : ℕ → Term ℓ (Option X)
  | 0 => .var none
  | n + 1 => (t.iterate n).comp t

@[simp] theorem unary_iterate (t : Term ℓ (Option X)) (n : ℕ) (c : X → A) : (t.iterate n).unary c = (t.unary c)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, unary_comp, ih, iterate_succ]

end Term

/-- The values of the terms at x are the subalgebra that the entries of x generate. -/
theorem closed_range_realize (x : X → A) : Closed (Set.range fun t : Term ℓ X => t.realize x) := fun y mem => by
  choose t ht using mem
  exact ⟨.app t, congrArg w (funext ht)⟩

/-! ## The three cases (Definition 5.4), and invertible terms (Definition 5.7) -/

/-- C is closed, and t takes a value in C whenever at most one of its arguments lies outside C. -/
structure Absorbing (t : Term ℓ X) (C : Set A) : Prop where
  closed : Closed C
  absorbs : ∀ x : X → A, {i | x i ∉ C}.Subsingleton → t.realize x ∈ C

/-- Some proper subalgebra of A is absorbing with respect to t. -/
def HasAbsorbing (A : Type) [Alg ℓ A] (t : Term ℓ X) : Prop := ∃ C : Set A, Absorbing t C ∧ C.Nonempty ∧ C ≠ Set.univ

/-- On R, each of the coordinates i and j determines the other. If R is subdirect, this says that its projection onto
them is the graph of a permutation. -/
def Redundant (R : Set (J → S)) (i j : J) : Prop := ∀ x ∈ R, ∀ y ∈ R, x i = y i ↔ x j = y j

/-- No proper subalgebra of a power of S is subdirect and irredundant. -/
def SubdirectlyComplete (S : Type) [Alg ℓ S] : Prop :=
  ∀ (J : Type) [Finite J] (R : Set (J → S)), Closed R → R.Nonempty → (∀ j s, ∃ x ∈ R, x j = s) →
    (∀ i j, Redundant R i j → i = j) → R = Set.univ

/-- The abelian group S is a vector space over the integers modulo p, the operation w is linear, and some term defines
x - y + z. -/
structure IsAffine (p : ℕ) (S : Type) [Alg ℓ S] [AddCommGroup S] : Prop where
  prime : p.Prime
  exponent : ∀ x : S, p • x = 0
  linear : ∀ x y : Fin ℓ → S, w (fun i => x i + y i) = w x + w y
  difference : ∃ m : Term ℓ (Fin 3), ∀ x : Fin 3 → S, m.realize x = x 0 - x 1 + x 2

/-- The map x ↦ t(x, c) is injective for all c, and so is a permutation if A is finite. -/
def Invertible (t : Term ℓ (Option X)) (A : Type) [Alg ℓ A] : Prop := ∀ c : X → A, Injective (t.unary c)

/-- Every term that is invertible on S is invertible on A. -/
def Invertibility (S A : Type) [Alg ℓ S] [Alg ℓ A] : Prop :=
  ∀ (X : Type) [Finite X] (t : Term ℓ (Option X)), Invertible t S → Invertible t A

/-! ## The constants (5.1) -/

/-- The paper's N, which bounds the arity of a vote. -/
def voteArity (d ℓ : ℕ) : ℕ := max (ℓ ^ d) (3 * d)

/-- The paper's K, the level that the p-groups need. -/
def groupLevel (d r : ℕ) : ℕ := r * (2 ^ d * r) ^ (d * r)

end TractableCSP
