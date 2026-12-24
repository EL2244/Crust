import AnyHardCode.Calculus.Cosets

/-! # The coset of a partial map

The masks that extend a partial map form a coset, or there are none. In a group with transpositions, we find one of them
by correcting one value at a time. That also gives uniform masks for the coset. -/

noncomputable section
namespace AnyHardCode
open Complexity

variable {G Ω : Type} [Group G] [Finite G] [Coded G] [Fintype Ω] [Coded Ω] [DecidableEq Ω] [MulAction G Ω]

/-- If some mask takes `s` to `t`, then so does `move s t`, and it moves no more points than that mask. -/
def IsMover (move : Ω → Ω → G) : Prop :=
  ∀ (g : G) (s : Ω), move s (g • s) • s = g • s ∧ ∀ u : Ω, g • u = u → move s (g • s) • u = u

/-- A mask that extends the partial map `ρ`, if there is one. -/
@[efficient] def extension {G Ω : Type} [Group G] [Finite G] [Coded G] [Fintype Ω] [Coded Ω] [MulAction G Ω] (move : Ω → Ω → G)
    (ρ : Finset (Ω × Ω)) : G :=
  (sorted ρ).foldr (fun p g => move (g • p.1) p.2 * g) 1

theorem IsMover.extension {move : Ω → Ω → G} (mover : IsMover move) {ρ : Finset (Ω × Ω)} {g : G} (h : ∀ p ∈ ρ, g • p.1 = p.2) :
    ∀ p ∈ ρ, extension move ρ • p.1 = p.2 := by
  simp only [← mem_sorted (s := ρ), AnyHardCode.extension] at h ⊢
  generalize sorted ρ = l at h ⊢
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.forall_mem_cons, List.foldr_cons, mul_smul] at h ⊢
    specialize ih h.2
    generalize List.foldr _ _ l = r at ih ⊢
    have step := mover (g * r⁻¹) (r • q.1)
    simp only [mul_smul, inv_smul_smul, h.1] at step
    exact ⟨step.1, fun p hp => (step.2 _ (by rw [inv_smul_smul, h.2 p hp, ih p hp])).trans (ih p hp)⟩

/-- The masks that fix every point of `D`. The other arguments only say how to draw them. -/
def fixing (move : Ω → Ω → G) (_ : IsMover move) (D : Finset Ω) : Masking G := fixingSubgroup G (D : Set Ω)

theorem mem_fixing {move : Ω → Ω → G} {mover : IsMover move} {D : Finset Ω} {g : G} :
    g ∈ fixing move mover D ↔ ∀ s ∈ D, g • s = s := mem_fixingSubgroup_iff G

/-- To draw one of them, draw any mask and undo what it does on `D`. -/
theorem draw_fixing {move : Ω → Ω → G} (mover : IsMover move) (D : Finset Ω) :
    (fixing move mover D).draw = law fun g : G => (extension move (D.image fun s => (s, g • s)))⁻¹ * g := by
  let undo (g : G) : fixing move mover D := ⟨(extension move (D.image fun s => (s, g • s)))⁻¹ * g, mem_fixing.2 fun s hs => by
    rw [mul_smul, inv_smul_eq_iff, mover.extension (g := g) (Finset.forall_mem_image.2 fun _ _ => rfl) (s, g • s) (by simpa)]⟩
  have shift (g : G) (h : fixing move mover D) : undo (g * h) = undo g * h := Subtype.ext <| by
    simp only [undo, Subgroup.coe_mul, mul_assoc]
    rw [Finset.image_congr (g := fun s => (s, g • s)) fun s hs => by simp [mul_smul, mem_fixing.1 h.2 s hs]]
  have uniform : law undo = unif _ := law_eq_unif_of_symm fun a b => ⟨Equiv.mulRight (b⁻¹ * a).1, fun g => by
    show undo (g * (b⁻¹ * a).1) = a ↔ _
    rw [shift, ← mul_assoc, mul_eq_right, mul_inv_eq_one]⟩
  exact (congrArg (Law.map · Subtype.val) uniform).symm

@[ptime] theorem Masking.Efficient.fixing {α : Type} {e : α → Tree} {G Ω : α → Type} [∀ a, Group (G a)] [∀ a, Finite (G a)]
    [∀ a, Coded (G a)] [∀ a, Fintype (Ω a)] [∀ a, Coded (Ω a)] [∀ a, DecidableEq (Ω a)] [∀ a, MulAction (G a) (Ω a)]
    {move : ∀ a, Ω a → Ω a → G a} {mover : ∀ a, IsMover (move a)} {D : ∀ a, Finset (Ω a)} (group : PGroup e G)
    (uniform : PUniform e G) (action : PAction e G Ω) (hmove : PTime e move) (hD : PTime e D) :
    Masking.Efficient e fun a => fixing (move a) (mover a) (D a) := by
  have := group.bounded
  have := hmove.listed
  refine ⟨Cryptography.PApprox.congr ?_ fun a => draw_fixing (mover a) (D a)⟩
  polytime

end AnyHardCode
