import AnyHardCode.Advice.Algorithms.Sampling
import AnyHardCode.Calculus.Cosets
import AnyHardCode.Tactic.Efficient

/-! # Claims, and their products

The line `claim x E` says that the coset `E` contains a symmetry of the object `x`. The symmetries form a group, so claims can
be inverted and multiplied. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Equiv PermGroups
open scoped Pointwise

/-! ## Quotients and inverses of cosets -/

section
variable {G : Type} [Group G] {E E' E'' : Set G} {g h : G}

/-- To bound the quotients of two cosets, it is enough to bound those of their generators. -/
theorem mul_inv_mem_hull (maps : ∀ g ∈ E, ∀ h ∈ E', g * h⁻¹ ∈ E'') (hg : g ∈ hull E) (hh : h ∈ hull E') : g * h⁻¹ ∈ hull E'' :=
  hg {g | g * h⁻¹ ∈ hull E''} (fun _ ha _ hb _ hc => by simpa [mul_assoc] using isCoset_hull ha hb hc) fun g hg =>
    hh {h | g * h⁻¹ ∈ hull E''} (fun _ ha _ hb _ hc => by simpa [mul_assoc] using isCoset_hull hc hb ha) fun h hh =>
      subset_hull (maps g hg h hh)

theorem hull_inv (E : Set G) : hull E⁻¹ = (hull E)⁻¹ := by
  have inverse {E : Set G} {g : G} (mem : g ∈ hull E) : g⁻¹ ∈ hull E⁻¹ := by
    simpa using mul_inv_mem_hull (E := {1}) (E'' := E⁻¹) (by simp) (subset_hull rfl) mem
  exact Set.ext fun g => ⟨fun mem => by simpa using inverse mem, fun mem => by simpa using inverse mem⟩

end

@[ptime] theorem ptime_inverses {α : Type} {e : α → Tree} {V : α → Type} [∀ a, Coded (V a)] [∀ a, Fintype (V a)]
    [∀ a, DecidableEq (V a)] {E : ∀ a, Set (Perm (V a))} (hE : PTime e E) : PTime e fun a => (E a)⁻¹ := by
  classical
  have points := hE.points
  have listed : PTime e fun a => ((generators (E a)).image (·⁻¹) : Set (Perm (V a))) := by polytime
  refine (PTime.ite (.isCoset hE) listed.hull listed).congr fun a => ?_
  split_ifs with coset
  · simp [hull_inv, hull_generators, coset.hull_eq]
  · simp [coe_generators_of_not_isCoset coset]

/-! ## The lines -/

variable {V X : Type} [Fintype V] [DecidableEq V] [Coded V] [MulAction (Perm V) X] [Finite X] [Coded X]

open Classical in
/-- The claim that the coset `E` contains a symmetry of `x`. Any other set stands for the coset that it generates. -/
@[efficient] def claim (x : X) (E : Set (Perm V)) : Line F2 :=
  if E.Nonempty then literal F2 (groupOf E) x ((pick E)⁻¹ • x) else .clear F2

theorem claim_eq (x : X) {E : Set (Perm V)} (nonempty : E.Nonempty) : claim x E = literal F2 (groupOf E) x ((pick E)⁻¹ • x) :=
  ite_eq_left nonempty

/-- The claims of all the cosets in a finite set. -/
@[efficient] abbrev claims (x : X) (𝓔 : Finset (Set (Perm V))) : Line F2 := ⋀ E : 𝓔, claim x E.1

/-- One of them. -/
@[efficient] def Claim.ofMem (x : X) (𝓔 : Finset (Set (Perm V))) (E : Set (Perm V)) (mem : E ∈ 𝓔) : claims x 𝓔 ⊢ claim x E :=
  conjunct (fun E : 𝓔 => claim x E.1) ⟨E, mem⟩

namespace Claim

/-- The right coset, made of the inverses of the members of `E`, to which the calculus applies its rules. -/
@[efficient] def inverses (E : Set (Perm V)) : Coset (Perm V) := ⟨groupOf E, (pick E)⁻¹⟩

theorem mem_inverses {E : Set (Perm V)} {g : Perm V} (nonempty : E.Nonempty) : g ∈ inverses E ↔ g⁻¹ ∈ hull E := by
  rw [hull_eq_smul (pick_mem nonempty), mem_smul_iff, ← mul_inv_rev]
  simp [Coset.mem_iff, inverses, -mul_inv_rev]

theorem line_inverses (x : X) {E : Set (Perm V)} (nonempty : E.Nonempty) : (inverses E).line x = claim x E :=
  (claim_eq x nonempty).symm

/-! ## The rules -/

/-- The empty set contains no symmetry. -/
@[efficient] def ofEmpty (x : X) (E : Set (Perm V)) (Θ : Line F2) (empty : ¬E.Nonempty) : claim x E ⊢ Θ :=
  (exFalso Θ).cast (ite_eq_right empty).symm rfl

/-- The identity is a symmetry. -/
@[efficient] def identity (x : X) (Γ : Line F2) (E : Set (Perm V)) (mem : 1 ∈ E) : Γ ⊢ claim x E :=
  (trueLiteral Γ (groupOf E) x ((pick E)⁻¹ • x) ⟨⟨_, inv_mul_mem_groupOf (pick_mem ⟨1, mem⟩) mem⟩, by simp⟩).cast rfl
    (line_inverses x ⟨1, mem⟩)

open Classical in
/-- **Widen.** -/
@[efficient] def widen (x : X) (E E' : Set (Perm V)) (subset : E ⊆ E') : claim x E ⊢ claim x E' :=
  if nonempty : E.Nonempty then
    .cast ((inverses E).widen (inverses E') x fun _ mem =>
        (mem_inverses (nonempty.mono subset)).2 (hull_mono subset ((mem_inverses nonempty).1 mem)))
      (line_inverses x nonempty) (line_inverses x (nonempty.mono subset))
  else ofEmpty x E _ nonempty

open Classical in
/-- Dividing one symmetry by another, on the right. -/
@[efficient] def quotient (x : X) (E E' E'' : Set (Perm V)) (maps : ∀ g ∈ E, ∀ h ∈ E', g * h⁻¹ ∈ E'') :
    claim x E' ⋏ claim x E ⊢ claim x E'' :=
  if first : E.Nonempty then
    if second : E'.Nonempty then
      have third : E''.Nonempty := ⟨_, maps _ first.some_mem _ second.some_mem⟩
      .cast ((inverses E').divide (inverses E) (inverses E'') x fun h hh g hg => (mem_inverses third).2 <| by
          simpa using mul_inv_mem_hull maps ((mem_inverses first).1 hg) ((mem_inverses second).1 hh))
        (by rw [line_inverses x first, line_inverses x second]) (line_inverses x third)
    else left ≫ ofEmpty x E' _ second
  else right ≫ ofEmpty x E _ first

/-- **Invert.** -/
@[efficient] def invert (x : X) (E : Set (Perm V)) : claim x E ⊢ claim x E⁻¹ :=
  both (.refl _) (identity x _ {1} rfl) ≫ quotient x {1} E E⁻¹ (by simp)

/-- **Multiply.** -/
@[efficient] def multiply (x : X) (E E' E'' : Set (Perm V)) (maps : ∀ g ∈ E, ∀ h ∈ E', g * h ∈ E'') :
    claim x E ⋏ claim x E' ⊢ claim x E'' :=
  both (right ≫ invert x E') left ≫ quotient x E E'⁻¹ E'' fun g hg _ hh => maps g hg _ hh

/-- **Divide.** -/
@[efficient] def divide (x : X) (E E' E'' : Set (Perm V)) (maps : ∀ g ∈ E, ∀ h ∈ E', g⁻¹ * h ∈ E'') :
    claim x E ⋏ claim x E' ⊢ claim x E'' :=
  inAnd (invert x E) (.refl _) ≫ multiply x E⁻¹ E' E'' fun g hg => inv_inv g ▸ maps _ hg

end Claim

end AnyHardCode.Advice
