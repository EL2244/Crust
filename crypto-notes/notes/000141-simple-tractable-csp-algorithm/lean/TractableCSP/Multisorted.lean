import TractableCSP.Algebras
import TractableCSP.StableFamilies

/-!
# Multisorted instances (Definition 5.1)

Every variable has its own domain, which is an algebra, and the operations together preserve the constraints.
-/

noncomputable section
namespace TractableCSP
open Finset Classical

variable {ℓ d r j k : ℕ} {V : Type} {A B : V → Type} [∀ v, Alg ℓ (A v)] [∀ v, Alg ℓ (B v)]

/-- Finitely many constraints on the domains A v. Each is a closed set of assignments that depends only on a scope of at
most r variables. -/
structure Multisorted (r : ℕ) (A : V → Type) [∀ v, Alg ℓ (A v)] where
  Con : Type
  [finite : Finite Con]
  scope : Con → Finset V
  rel : Con → Set (∀ v, A v)
  scope_le : ∀ c, #(scope c) ≤ r
  depends : ∀ c {x y}, Agree (scope c) x y → x ∈ rel c → y ∈ rel c
  closed : ∀ c, Closed (rel c)

attribute [instance] Multisorted.finite

def Multisorted.Solvable (I : Multisorted r A) : Prop := ∃ x, ∀ c, x ∈ I.rel c

/-- A unary polymorphism of an instance (Definition 5.7). -/
def Multisorted.PreservedBy (I : Multisorted r A) (f : ∀ v, A v → A v) : Prop :=
  ∀ c, ∀ x ∈ I.rel c, (fun v => f v (x v)) ∈ I.rel c

/-- A stable family for I: it consists of partial solutions. -/
structure StableFor (d k : ℕ) (I : Multisorted r A) (Z : Family A) : Prop where
  stable : Stable d k Z
  satisfies : ∀ c, Z (I.scope c) ⊆ I.rel c

/-- The sets of the family are subalgebras, and every value of every variable occurs in it. -/
structure Subdirect (Z : Family A) : Prop where
  closed : ∀ T, Closed (Z T)
  onto : ∀ v a, ∃ z ∈ Z {v}, z v = a

variable {I : Multisorted r A} {Z : Family A}

theorem StableFor.lower (family : StableFor d k I Z) (le : j ≤ k) : StableFor d j I Z :=
  ⟨family.stable.lower le, family.satisfies⟩

theorem StableFor.subfamily {Z' : Family A} (family : StableFor d k I Z) (stable : Stable d j Z')
    (sub : ∀ T, Z' T ⊆ Z T) : StableFor d j I Z' :=
  ⟨stable, fun c => (sub _).trans (family.satisfies c)⟩

theorem Subdirect.through (subdirect : Subdirect Z) (stable : Stable d k Z) {U : Finset V} (size : #U ≤ k) {v : V}
    (hv : v ∈ U) (a : A v) : ∃ z ∈ Z U, z v = a := by
  obtain ⟨z, mem, rfl⟩ := subdirect.onto v a
  obtain ⟨y, mem, agree⟩ := stable.extend mem (singleton_subset_iff.2 hv) size
  exact ⟨y, mem, agree v (mem_singleton_self v)⟩

/-- The union Z of all stable families for I is closed under w, because w(Z, …, Z) is one of them. -/
theorem StableFor.exists_closed (family : StableFor d k I Z) : ∃ Z, StableFor d k I Z ∧ ∀ T, Closed (Z T) := by
  let union : Family A := fun T => {z | ∃ Z, StableFor d k I Z ∧ z ∈ Z T}
  have largest : StableFor d k I union :=
    ⟨.union (𝒵 := {Z | StableFor d k I Z}) (fun _ h => h.stable) family, fun c _ ⟨_, h, mem⟩ => h.satisfies c mem⟩
  have image : StableFor d k I (Family.combine (fun _ => w) fun _ => union) :=
    ⟨.combine family.stable.two_le (fun _ => largest.stable) _,
      fun c => Set.image_subset_iff.2 fun z mem => I.closed c z fun i => largest.satisfies c (mem i)⟩
  exact ⟨union, largest, fun T z mem => ⟨_, image, z, mem, rfl⟩⟩

/-- If every domain has one element, then the only assignment is a solution. -/
theorem StableFor.solvable_of_subsingleton [∀ v, Subsingleton (A v)] (family : StableFor d k I Z) (level : r ≤ k) :
    I.Solvable := by
  refine ⟨family.stable.nonempty.some, fun c => ?_⟩
  obtain ⟨y, mem⟩ := family.stable.exists_tuple ((I.scope_le c).trans level)
  exact I.depends c (fun _ _ => Subsingleton.elim _ _) (family.satisfies c mem)

/-! ## Restricting to subalgebras -/

/-- The instance restricted to the subalgebras C v. -/
def Multisorted.restrict (I : Multisorted r A) (C : ∀ v, Subalg (A v)) : Multisorted r fun v => C v where
  Con := I.Con
  scope := I.scope
  rel c := {x | (fun v => (x v).1) ∈ I.rel c}
  scope_le := I.scope_le
  depends c _ _ agree := I.depends c fun v hv => congrArg Subtype.val (agree v hv)
  closed c x := I.closed c fun i v => x i v

variable {C : ∀ v, Subalg (A v)}

theorem Multisorted.Solvable.of_restrict : (I.restrict C).Solvable → I.Solvable := fun ⟨_, solves⟩ => ⟨_, solves⟩

/-- A stable family whose values lie in the subalgebras is a stable family for the restricted instance. -/
theorem StableFor.restrict (family : StableFor d k I Z) (level : 1 ≤ k) (within : ∀ v, ∀ z ∈ Z {v}, z v ∈ C v) :
    ∃ Z', StableFor d k (I.restrict C) Z' := by
  -- Only the representatives have to change. Move them into the subalgebras by maps that fix these.
  have move (v : V) (a : A v) : ∃ b : C v, a ∈ C v → a = b := by
    obtain ⟨z, mem⟩ := family.stable.exists_tuple (U := {v}) level
    exact if h : a ∈ C v then ⟨⟨a, h⟩, fun _ => rfl⟩ else ⟨⟨_, within v z mem⟩, fun h' => (h h').elim⟩
  choose f fixes using move
  refine ⟨Z.map f, family.stable.map f, ?_⟩
  rintro c _ ⟨z, mem, rfl⟩
  exact I.depends c (fun v hv => fixes v _ (within v z (family.stable.value mem hv))) (family.satisfies c mem)

end TractableCSP
