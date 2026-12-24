import Mathlib
import Shared.Algebra.Groups.SemidirectProduct

/-!
# Labellings of a coset graph

Let H be a subgroup of Γ. The coset graph has the vertices Γ/H, and for each g an edge from ω to g⁻¹ω. A *labelling* gives
each edge an element of a group Q, so that labels multiply along paths. It is the same as a homomorphism from Γ to the
wreath product Q ≀ Γ that lies over the identity of Γ.

Reading the labels of the loops at the base vertex gives a homomorphism H → Q, and every homomorphism arises in this way.
So a presentation of Γ tells us what the homomorphisms out of H are. This takes the place of covering spaces of graphs in
the proof that a subgroup of G is free.
-/

noncomputable section

namespace RelationGap

variable {Γ Ω E Q : Type} [Group Γ] [MulAction Γ Ω] [Group E] [Group Q] {H : Subgroup Γ}

/-- The label of the edge g at the vertex ω is `(s g).left ω`. -/
def IsLabelling (s : Γ →* WreathProduct Q Γ Ω) : Prop := ∀ g, (s g).right = g

/-- Apply a homomorphism to all labels. -/
def relabel (p : E →* Q) : WreathProduct E Γ Ω →* WreathProduct Q Γ Ω :=
  SemidirectProduct.map (p.compLeft Ω) (.id Γ) fun _ => rfl

@[simp] theorem relabel_left (p : E →* Q) (x : WreathProduct E Γ Ω) (ω : Ω) : (relabel p x).left ω = p (x.left ω) := rfl

@[simp] theorem relabel_right (p : E →* Q) (x : WreathProduct E Γ Ω) : (relabel p x).right = x.right := rfl

/-- The labelling by the differences of a function on the vertices. -/
def differences (α : Ω → Q) : Γ →* WreathProduct Q Γ Ω :=
  .mk' (fun g => ⟨fun ω => α ω * (α (g⁻¹ • ω))⁻¹, g⟩) fun _ _ => by ext <;> simp [mul_smul, mul_assoc]

@[simp] theorem differences_left (α : Ω → Q) (g : Γ) (ω : Ω) : (differences α g).left ω = α ω * (α (g⁻¹ • ω))⁻¹ := rfl

@[simp] theorem differences_right (α : Ω → Q) (g : Γ) : (differences α g).right = g := rfl

namespace IsLabelling

theorem mul_left {s : Γ →* WreathProduct Q Γ Ω} (hs : IsLabelling s) (g h : Γ) (ω : Ω) :
    (s (g * h)).left ω = (s g).left ω * (s h).left (g⁻¹ • ω) := by simp [hs g]

/-- On a subgroup that acts freely, every labelling consists of differences. -/
theorem exists_differences {s : Γ →* WreathProduct Q Γ Ω} (hs : IsLabelling s) {A : Subgroup Γ}
    (free : ∀ x ∈ A, ∀ ω : Ω, x • ω = ω → x = 1) : ∃ α : Ω → Q, ∀ x ∈ A, s x = differences α x := by
  have (ω : Ω) : ∃ y : A, y • ω = (Quotient.mk (MulAction.orbitRel A Ω) ω).out :=
    Quotient.mk_out (s := MulAction.orbitRel A Ω) ω
  choose y hy using this
  refine ⟨fun ω => (s (y ω).1⁻¹).left ω, fun x hx => SemidirectProduct.ext (funext fun ω => ?_) (hs x)⟩
  have same : (y (x⁻¹ • ω)).1 • x⁻¹ • ω = (y ω).1 • ω :=
    (hy _).trans (.trans (congrArg _ (Quotient.sound ⟨(⟨x, hx⟩ : A)⁻¹, rfl⟩)) (hy ω).symm)
  have : (y ω).1⁻¹ * ((y (x⁻¹ • ω)).1 * x⁻¹) = 1 :=
    free _ (A.mul_mem (y ω)⁻¹.2 (A.mul_mem (y _).2 (A.inv_mem hx))) ω (by rw [mul_smul, mul_smul, same, inv_smul_smul])
  rw [differences_left, eq_inv_of_mul_eq_one_left this, mul_inv_rev, inv_inv, hs.mul_left, mul_inv_cancel_right]

end IsLabelling

/-! ## Labellings and homomorphisms out of H -/

variable (H) in
/-- The base vertex. -/
abbrev baseCoset : Γ ⧸ H := (1 : Γ)

theorem inv_smul_baseCoset (h : H) : h.1⁻¹ • baseCoset H = baseCoset H := QuotientGroup.eq.2 (by simp)

/-- The labels of the loops at the base vertex. -/
def IsLabelling.loops {s : Γ →* WreathProduct Q Γ (Γ ⧸ H)} (hs : IsLabelling s) : H →* Q :=
  .mk' (fun h => (s h).left (baseCoset H)) fun g h => (hs.mul_left g h _).trans (by rw [inv_smul_baseCoset])

variable (H) in
/-- Schreier's labelling by elements of H. Choose a representative of each coset. An edge is labelled by the loop that goes
out along one representative, crosses the edge, and returns along another. -/
def schreier : Γ →* WreathProduct H Γ (Γ ⧸ H) :=
  .mk' (fun g => ⟨fun ω => ⟨ω.out⁻¹ * (g * (g⁻¹ • ω).out), QuotientGroup.eq.1 <| by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq', QuotientGroup.out_eq', smul_inv_smul]⟩, g⟩)
    fun _ _ => by ext <;> simp [mul_smul, mul_assoc]

/-- It gives different labels to different loops at the base vertex. -/
theorem schreier_injective (H : Subgroup Γ) : Function.Injective fun h : H => (schreier H h).left (baseCoset H) :=
  fun g h same => by simpa only [schreier, MonoidHom.mk'_apply, inv_smul_baseCoset, Subtype.ext_iff, mul_right_inj,
    mul_left_inj] using same

end RelationGap
