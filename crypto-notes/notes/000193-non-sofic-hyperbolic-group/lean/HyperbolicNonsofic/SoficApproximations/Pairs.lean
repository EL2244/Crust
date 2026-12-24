import HyperbolicNonsofic.SoficApproximations.Distance

/-!
# From permutations to sheets and switches

The three steps in the proof of Proposition 7.1. A permutation `τ` that is nearly an involution without fixed points
groups nearly all the points into pairs, which become the sheets of a cover. A permutation that nearly commutes with `τ`
sends nearly every pair to another, either straight or crossed, and the crossings become the toggled edges.
-/

namespace HyperbolicNonsofic

open Equiv Finset

/-- Some cycles of `τ` of length two, indexed by `J`, with the two points of each numbered by `ZMod 2`. -/
structure Pairing {W : Type} (τ : Perm W) (J : Type) where
  point : J × ZMod 2 → W
  injective : point.Injective
  swap : ∀ j θ, τ (point (j, θ)) = point (j, θ + 1)

variable {W J : Type} {τ : Perm W}

/-- The permutation (4.3), which sends the pair `j` to the pair `p j`, crossed if `β j = 1`. -/
def movePairs (p : Perm J) (β : J → ZMod 2) : Perm (J × ZMod 2) := p.prodShear fun j => .addRight (β j)

@[simp] theorem movePairs_apply (p : Perm J) (β : J → ZMod 2) (j : J) (θ : ZMod 2) :
    movePairs p β (j, θ) = (p j, θ + β j) := rfl

private theorem eq_or_eq_add_one : ∀ θ θ' : ZMod 2, θ' = θ ∨ θ' = θ + 1 := by decide

private theorem zero_or_one : ∀ θ : ZMod 2, θ = 0 ∨ θ = 1 := by decide

theorem Pairing.pow_val_apply (P : Pairing τ J) (j : J) (θ c : ZMod 2) :
    (τ ^ c.val) (P.point (j, θ)) = P.point (j, θ + c) := by
  obtain rfl | rfl := zero_or_one c
  · simp
  · exact P.swap j θ

variable [Fintype W] [DecidableEq W]

namespace Pairing

variable [Fintype J] (P : Pairing τ J)

/-- The points that lie in none of the pairs. -/
def unpaired : Finset W := (univ.image P.point)ᶜ

theorem card_unpaired : #P.unpaired + 2 * Fintype.card J = Fintype.card W := by
  rw [← card_compl_add_card (univ.image P.point), card_image_of_injective _ P.injective]
  simp [unpaired, mul_comm]

/-- The number of paired points at which `π`, a permutation of those points, differs from `σ`. -/
def defect (σ : Perm W) (π : Perm (J × ZMod 2)) : ℕ := hammingDist (σ ∘ P.point) (P.point ∘ π)

theorem defect_mul (σ σ' : Perm W) (π π' : Perm (J × ZMod 2)) :
    P.defect (σ * σ') (π * π') ≤ P.defect σ' π' + P.defect σ π :=
  (hammingDist_triangle _ (σ ∘ P.point ∘ π') _).trans <| add_le_add
    (hammingDist_comp_le_hammingDist fun _ => σ) (hammingDist_comp_equiv π' (σ ∘ P.point) (P.point ∘ π)).le

end Pairing

/-- **Step 1.** Every point can be paired unless `τ` fixes it or `τ²` moves it. -/
theorem exists_pairing (τ : Perm W) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (P : Pairing τ J),
    #P.unpaired ≤ #{w | τ w = w} + disagree (τ ^ 2) 1 := by
  -- Number the points, and name each pair after its first point.
  let n := Fintype.equivFin W
  let J := {w // τ (τ w) = w ∧ n w < n (τ w)}
  let P : Pairing τ J :=
    { point x := if x.2 = 0 then x.1 else τ x.1
      injective := by
        rintro ⟨⟨a, ha⟩, θ⟩ ⟨⟨b, hb⟩, θ'⟩ h
        suffices a = b ∧ θ = θ' from Prod.ext (Subtype.ext this.1) this.2
        obtain rfl | rfl := zero_or_one θ <;> obtain rfl | rfl := zero_or_one θ' <;> simp at h ⊢ <;> grind
      swap j θ := by obtain rfl | rfl := zero_or_one θ; exacts [rfl, j.2.1] }
  refine ⟨J, inferInstance, inferInstance, P, (card_le_card fun w hw => ?_).trans (card_union_le _ _)⟩
  by_contra h
  obtain ⟨moved, returns⟩ : τ w ≠ w ∧ τ (τ w) = w := by simpa [sq] using h
  refine mem_compl.1 hw (mem_image.2 ?_)
  obtain first | first := lt_or_gt_of_ne (n.injective.ne moved)
  · exact ⟨(⟨τ w, by rw [returns], by rwa [returns]⟩, 1), mem_univ _, returns⟩
  · exact ⟨(⟨w, returns, first⟩, 0), mem_univ _, rfl⟩

namespace Pairing

variable [Fintype J] [DecidableEq J] (P : Pairing τ J)

/-- **Step 2.** A permutation that nearly commutes with `τ` nearly moves the pairs as wholes. -/
theorem exists_movePairs (σ : Perm W) :
    ∃ p β, P.defect σ (movePairs p β) ≤ #P.unpaired + disagree (τ * σ) (σ * τ) := by
  let Whole (j : J) := ∃ j' b, ∀ θ, σ (P.point (j, θ)) = P.point (j', θ + b)
  choose! f β hf using fun j (h : Whole j) => h
  -- Distinct whole pairs go to distinct pairs. The other pairs are matched arbitrarily.
  have distinct : Function.Injective fun j : Subtype Whole => f j := fun a b (h : f a = f b) => by
    have : σ (P.point (a, β b)) = σ (P.point (b, β a)) := by rw [hf a a.2, hf b b.2, h, add_comm]
    exact Subtype.ext (congrArg Prod.fst (P.injective (σ.injective this)))
  obtain ⟨p, hp⟩ := Perm.exists_extending_pair _ _ Subtype.val_injective distinct
  refine ⟨p, β, (card_le_card_of_injOn (σ ∘ P.point) (t := P.unpaired ∪ image σ {w | (τ * σ) w ≠ (σ * τ) w}) ?_
    (σ.injective.comp P.injective).injOn).trans ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))⟩
  rintro ⟨j, θ⟩ differs
  by_contra h
  obtain ⟨⟨j', θ', paired⟩, commutes⟩ : (∃ j' θ', P.point (j', θ') = σ (P.point (j, θ))) ∧
      (τ * σ) (P.point (j, θ)) = (σ * τ) (P.point (j, θ)) := by simpa [unpaired, -Perm.coe_mul, -Perm.mul_apply] using h
  rw [Perm.mul_apply, Perm.mul_apply] at commutes
  have whole : Whole j := ⟨j', θ' - θ, fun η => by
    obtain rfl | rfl := eq_or_eq_add_one θ η
    · rw [← paired, add_sub_cancel]
    · rw [← P.swap, ← commutes, ← paired, P.swap, add_right_comm, add_sub_cancel]⟩
  simp [hf j whole, hp ⟨j, whole⟩] at differs

/-- **Step 3.** If three permutations nearly multiply to `τ ^ c`, then nearly every pair comes back to itself after the
three moves, having been crossed `c` times. -/
theorem card_errors_le (σ : Fin 3 → Perm W) (p : Fin 3 → Perm J) (β : Fin 3 → J → ZMod 2) (c : ZMod 2) :
    2 * #{j | p 2 (p 1 (p 0 j)) ≠ j ∨ β 0 j + β 1 (p 0 j) + β 2 (p 1 (p 0 j)) ≠ c} ≤
      disagree (σ 2 * σ 1 * σ 0) (τ ^ c.val) + ∑ i, P.defect (σ i) (movePairs (p i) (β i)) := by
  let π (i) := movePairs (p i) (β i)
  calc _ = #(({j | p 2 (p 1 (p 0 j)) ≠ j ∨ β 0 j + β 1 (p 0 j) + β 2 (p 1 (p 0 j)) ≠ c} : Finset J) ×ˢ
        (univ : Finset (ZMod 2))) := by simp [mul_comm]
    _ ≤ hammingDist (⇑(τ ^ c.val) ∘ P.point) (P.point ∘ ⇑(π 2 * π 1 * π 0)) := card_le_card fun ⟨j, θ⟩ => by
      simp [π, P.pow_val_apply, P.injective.eq_iff, add_assoc]
      grind
    _ ≤ hammingDist (⇑(σ 2 * σ 1 * σ 0) ∘ P.point) (⇑(τ ^ c.val) ∘ P.point) +
        P.defect (σ 2 * σ 1 * σ 0) (π 2 * π 1 * π 0) := hammingDist_triangle_left ..
    _ ≤ _ := by
      refine add_le_add (card_le_card_of_injOn P.point
        (fun _ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩) P.injective.injOn) ?_
      rw [Fin.sum_univ_three, add_assoc]
      exact (P.defect_mul ..).trans (add_le_add le_rfl (P.defect_mul ..))

end Pairing

end HyperbolicNonsofic
