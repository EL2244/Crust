import Mathlib

/-! # Local symmetries

The solver sees a code through the partial maps of points that it cannot tell from restrictions of symmetries. These
maps can be restricted, inverted and composed. They take the place of the paper's equivalence of tuples: `Holds F σ` says
that a list of the points of `F` is equivalent to its image under `σ`. -/

noncomputable section
namespace AnyHardCode
open Equiv Finset

/-- A set of partial injections that contains the identities and is closed under restriction, inverse and composition.
Each is given as a set of points together with a permutation, of which only the values on the set matter. -/
structure LocalMaps (Ω : Type) : Type where
  Holds : Finset Ω → Perm Ω → Prop
  one (F) : Holds F 1
  /-- With `σ` and `τ` it contains each restriction `π` of `τ σ⁻¹`. -/
  div {F F' σ τ π} : Holds F σ → Holds F τ → (∀ p, σ p ∈ F' → p ∈ F ∧ (π : Perm Ω) (σ p) = τ p) → Holds F' π

namespace LocalMaps
variable {Ω : Type} {L L' : LocalMaps Ω} {F F' : Finset Ω} {σ τ : Perm Ω} {p q : Ω}

instance : Preorder (LocalMaps Ω) where
  le L L' := ∀ ⦃F σ⦄, L.Holds F σ → L'.Holds F σ
  le_refl _ _ _ h := h
  le_trans _ _ _ f g _ _ h := g (f h)

theorem Holds.restrict (h : L.Holds F σ) (sub : ∀ p ∈ F', p ∈ F ∧ τ p = σ p) : L.Holds F' τ := L.div (L.one F) h sub

theorem Holds.inv (h : L.Holds F σ) (sub : ∀ p, σ p ∈ F' → p ∈ F) : L.Holds F' σ⁻¹ :=
  L.div h (L.one F) fun p hp => ⟨sub p hp, σ.symm_apply_apply p⟩

theorem Holds.comp (h : L.Holds F σ) (h' : L.Holds F' τ) (sub : ∀ p ∈ F, σ p ∈ F') : L.Holds F (τ * σ) := by
  classical
  exact L.div (h.inv (F' := F.image σ) (by simp)) (h'.restrict (τ := τ) (by simpa using sub)) fun q hq =>
    ⟨mem_image.2 ⟨_, hq, by simp⟩, by simp⟩

/-- All restrictions of `σ` belong to `L`. -/
def Contains (L : LocalMaps Ω) (σ : Perm Ω) : Prop := ∀ F, L.Holds F σ

/-- The maps of `L` that preserve the marks `χ`. -/
def mark {C : Type} (L : LocalMaps Ω) (χ : Ω → C) : LocalMaps Ω where
  Holds F σ := L.Holds F σ ∧ ∀ p ∈ F, χ (σ p) = χ p
  one F := ⟨L.one F, fun _ _ => rfl⟩
  div {F F' σ τ π} h h' sub := ⟨L.div h.1 h'.1 sub, σ.surjective.forall.2 fun p hp => by
    rw [(sub p hp).2, h.2 p (sub p hp).1, h'.2 p (sub p hp).1]⟩

theorem mark_le {C : Type} (L : LocalMaps Ω) (χ : Ω → C) : L.mark χ ≤ L := fun _ _ h => h.1

/-! ## Stability -/

section
variable [DecidableEq Ω]

/-- One bijection of all the points extends `σ` from `F` to any one further point. -/
def Extends (L : LocalMaps Ω) (F : Finset Ω) (σ : Perm Ω) : Prop :=
  ∃ ψ : Perm Ω, (∀ p ∈ F, ψ p = σ p) ∧ ∀ p, L.Holds (insert p F) ψ

/-- Every map on fewer than `k` points extends. This is a stable equivalence on tuples of at most `k` points. -/
def Stable (L : LocalMaps Ω) (k : ℕ) : Prop := ∀ ⦃F σ⦄, L.Holds F σ → #F < k → L.Extends F σ

end

/-! ## Classes -/

variable [Fintype Ω]

open Classical in
/-- The points that cannot be told from `p`. -/
def classOf (L : LocalMaps Ω) (p : Ω) : Finset Ω := {q | ∃ σ, L.Holds {p} σ ∧ σ p = q}

theorem mem_classOf : q ∈ L.classOf p ↔ ∃ σ, L.Holds {p} σ ∧ σ p = q := by simp [classOf]

theorem Holds.mem_classOf (h : L.Holds F σ) (hp : p ∈ F) : σ p ∈ L.classOf p :=
  LocalMaps.mem_classOf.2 ⟨σ, h.restrict (by simpa using hp), rfl⟩

theorem self_mem_classOf (L : LocalMaps Ω) (p : Ω) : p ∈ L.classOf p := mem_classOf.2 ⟨1, L.one _, rfl⟩

theorem classOf_eq (h : q ∈ L.classOf p) : L.classOf q = L.classOf p := by
  have sub {p q} (h : q ∈ L.classOf p) : L.classOf q ⊆ L.classOf p := fun r hr => by
    obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 h
    obtain ⟨τ, hτ, rfl⟩ := mem_classOf.1 hr
    exact mem_classOf.2 ⟨τ * σ, hσ.comp hτ (by simp), rfl⟩
  refine Subset.antisymm (sub h) (sub ?_)
  obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 h
  exact mem_classOf.2 ⟨σ⁻¹, hσ.inv (by simp), σ.symm_apply_apply p⟩

theorem classOf_mono (le : L' ≤ L) (p : Ω) : L'.classOf p ⊆ L.classOf p := fun _ h =>
  let ⟨σ, hσ, eq⟩ := mem_classOf.1 h
  mem_classOf.2 ⟨σ, le hσ, eq⟩

/-- After marking, the points of a class carry the same mark. -/
theorem mark_eq_of_mem_classOf {C : Type} {χ : Ω → C} (le : L' ≤ L.mark χ) (h : q ∈ L'.classOf p) : χ q = χ p := by
  obtain ⟨σ, hσ, rfl⟩ := mem_classOf.1 h
  exact (le hσ).2 p (mem_singleton_self p)

end LocalMaps

/-! ## Partial maps as data -/

section
variable {Ω : Type} [DecidableEq Ω] {F F' : Finset Ω} {f f' : Ω → Ω}

/-- The restriction of `f` to `F`, as a finite set of pairs, which the solver can write down. -/
def graphOn (F : Finset Ω) (f : Ω → Ω) : Finset (Ω × Ω) := F.image fun p => (p, f p)

theorem coe_graphOn : graphOn F f = Set.graphOn f F := coe_image

@[simp] theorem mem_graphOn {r : Ω × Ω} : r ∈ graphOn F f ↔ r.1 ∈ F ∧ f r.1 = r.2 := by
  rw [← mem_coe, coe_graphOn, Set.mem_graphOn, mem_coe]

@[simp] theorem card_graphOn : #(graphOn F f) = #F := card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

theorem graphOn_subset : graphOn F f ⊆ graphOn F' f' ↔ ∀ p ∈ F, p ∈ F' ∧ f p = f' p := by
  rw [graphOn, image_subset_iff]
  simp only [mem_graphOn, eq_comm]

theorem graphOn_eq : graphOn F f = graphOn F' f' ↔ F = F' ∧ ∀ p ∈ F, f p = f' p := by
  rw [Subset.antisymm_iff, graphOn_subset, graphOn_subset, Finset.ext_iff]
  grind

/-- Sets of at most `k` pairs of points. -/
abbrev FewPairs (Ω : Type) (k : ℕ) : Type := {R : Finset (Ω × Ω) // #R ≤ k}

instance {k : ℕ} : Inhabited (FewPairs Ω k) := ⟨∅, k.zero_le⟩

/-- The restriction of `f` to a set of at most `k` points. -/
abbrev FewPairs.of {k : ℕ} (F : Finset Ω) (f : Ω → Ω) (small : #F ≤ k) : FewPairs Ω k := ⟨graphOn F f, by simpa⟩

open Classical in
/-- What the solver sees of `L` when the code is masked by `ρ`: the maps on at most `k` points that seem to lead from the
code to its copy. -/
def LocalMaps.table [Fintype Ω] (L : LocalMaps Ω) (k : ℕ) (ρ : Perm Ω) : Finset (FewPairs Ω k) :=
  {R | ∃ F σ, L.Holds F σ ∧ R.1 = graphOn F fun p => ρ (σ p)}

theorem LocalMaps.mem_table [Fintype Ω] {L : LocalMaps Ω} {k : ℕ} {ρ : Perm Ω} {R : FewPairs Ω k} :
    R ∈ L.table k ρ ↔ ∃ F σ, L.Holds F σ ∧ R.1 = graphOn F fun p => ρ (σ p) := by simp [table]

end
end AnyHardCode
