import MappingClasses.Closed.Words.Straighten
import MappingClasses.Tracing.FirstAxis

/-!
# Moving a loop into a piece

If a path is homotopic on the closed surface to one that stays in a room, then that one is its normal form. So the
normal form finds, in the fundamental group of a piece, the member that is homotopic to a given loop. `Closed/Pieces`
uses this to restrict a class to its pieces, where the paper moves the puncture (Lemma 8.5(d)).
-/

noncomputable section

namespace MappingClasses

open Complexity Equiv

open Triangulation

variable {T : Triangulation} {ℓ D F : Chord} {β γ : Perm Cusp} {y : Cusp}

/-- If the axis of `γ` lies on the left of a simple chord, then the chord and its image face each other. -/
private theorem beyond_of_axis_left (arc : T.IsArc D) (mem : γ ∈ T.deck) (hγ : IsHyperbolic γ)
    (avoids : ¬ Separates γ D.1 D.2)
    (other : Separates γ D.1 y) (left : Ccw D.1 D.2 y) : Beyond D.1 D.2 (γ D.2) (γ D.1) := by
  have same := not_not.1 avoids
  have stays {x : Cusp} := hγ.apply_mem_leftOf (x := x)
  have image := hγ.preservesOrder left
  by_cases side : D.1 ∈ leftOf γ
  · have hy : y ∉ leftOf γ := fun h => other (iff_of_true side h)
    by_picture [left, hγ.ccw_left side hy, hγ.ccw_left (same.1 side) hy, arc.apart γ mem, image,
      hγ.not_linked (stays.2 side) (stays.2 (same.1 side)) hy (mt stays.1 hy)]
  · have hy : y ∈ leftOf γ := by_contra fun h => other (iff_of_false side h)
    by_picture [left, hγ.ccw_right hy side, hγ.ccw_right hy (mt same.2 side), arc.apart γ mem, image,
      hγ.not_linked hy (stays.2 hy) (mt stays.1 side) (mt stays.1 (mt same.2 side))]

/-- A group of closed geodesics that miss an arc keeps one room. Otherwise a product of two members would cross a
door. -/
private theorem sameRegion_of_avoids (hℓ : T.IsArc ℓ) {H : Subgroup (Perm Cusp)} (le : H ≤ T.deck)
    (avoids : ∀ γ ∈ H, γ ≠ 1 → (∀ p, γ p ≠ p) ∧ T.Avoids γ ℓ) (curve : T.IsCurve β) (hβ : β ∈ H)
    (across : Separates β F.1 F.2)
    (misses : Misses (T.arcs {ℓ}) F.1 F.2) (hγ : γ ∈ H) : SameRegion (T.arcs {ℓ}) F (γ • F) := by
  have same {δ : Perm Cusp} {D : Chord} (hδ : δ ∈ H) (ne : δ ≠ 1) (hD : D ∈ T.arcs {ℓ}) : ¬ Separates δ D.1 D.2 :=
    not_not_intro ((avoids δ hδ ne).2.iff hD)
  have faces {δ : Perm Cusp} {D F : Chord} (hδ : δ ∈ H) (hD : D ∈ T.arcs {ℓ}) (across : Separates δ F.1 F.2)
      (left : ¬ Ccw D.2 D.1 F.1 ∧ ¬ Ccw D.2 D.1 F.2) : Beyond D.1 D.2 (δ D.2) (δ D.1) := by
    have ne : δ ≠ 1 := by rintro rfl; simp [Separates, leftOf] at across
    have ends := same hδ ne hD
    obtain ⟨y, other, left⟩ : ∃ y, Separates δ D.1 y ∧ ¬ Ccw D.2 D.1 y := by
      by_cases h : Separates δ D.1 F.1
      exacts [⟨_, h, left.1⟩, ⟨_, fun k => across ((not_not.1 h).symm.trans k), left.2⟩]
    have ne₁ : y ≠ D.1 := fun h => other (by rw [h])
    have ne₂ : y ≠ D.2 := fun h => ends (h ▸ other)
    exact beyond_of_axis_left (hℓ.of_mem_arcs hD) (le hδ) (isHyperbolic (le hδ) (avoids δ hδ ne).1) ends other
      (by by_picture [hℓ.lifted.ne hD, left, ne₁, ne₂])
  have ne : F.1 ≠ F.2 := fun h => across (by rw [h])
  have order := preservesOrder_of_mem (le hγ)
  have one {D : Chord} (hD : D ∈ T.arcs {ℓ}) (left : OnLeft D F) : OnLeft D (γ • F) := by_contra fun right => by
    have conj := mul_mem (mul_mem hγ hβ) (inv_mem hγ)
    have apart : ¬ Linked (γ F.1) (γ F.2) D.1 D.2 := fun h =>
      misses (hℓ.lifted.apply_mem (inv_mem (le hγ)) hD) (by simpa using order.inv.linked h)
    dsimp only [OnLeft, smul_chord] at right
    -- If a door lay between the axes of `β` and its conjugate, their product would move it forwards, and so cross it.
    have first := faces hβ hD across (by by_picture [left, misses hD])
    have second := faces (F := (γ F.1, γ F.2)) conj (swap_mem_arcs hD) ((separates_conj order).2 across)
      (by dsimp only [Prod.swap]; by_picture [right, apart])
    have forward := first.trans ((preservesOrder_of_mem (le hβ)).beyond_iff.2 second)
    simp only [Prod.swap, ← Perm.mul_apply] at forward
    have hδ := mul_mem hβ conj
    have proper : β * (γ * β * γ⁻¹) ≠ 1 := fun h => curve.not_sameCurve_inv ⟨γ, le hγ, eq_inv_of_mul_eq_one_right h⟩
    generalize β * (γ * β * γ⁻¹) = δ at forward hδ proper
    obtain ⟨x, y, -, hx, hy⟩ := (isHyperbolic (le hδ) (avoids δ hδ proper).1).exists_farey
    obtain ⟨z, other⟩ : ∃ z, Separates δ D.1 z := by
      by_cases h : D.1 ∈ leftOf δ
      exacts [⟨y, fun k => hy (k.1 h)⟩, ⟨x, fun k => h (k.2 hx)⟩]
    have left := faces (F := (D.1, z)) hδ hD other
    have right := faces (F := (D.1, z)) hδ (swap_mem_arcs hD) other
    dsimp only [Prod.swap] at left right
    by_picture [hℓ.lifted.ne hD, δ.injective.ne (hℓ.lifted.ne hD), forward, left, right]
  refine fun D hD => ⟨one hD, ?_⟩
  have := one (swap_mem_arcs hD)
  rwa [onLeft_swap (hℓ.lifted.ne hD) ne, onLeft_swap (f := γ • F) (hℓ.lifted.ne hD) (γ.injective.ne ne),
    not_imp_not] at this

/-- The normal form of a loop that is homotopic into a room. -/
private theorem straighten_run_eq [T.IsClosed] (hℓ : Farey ℓ.1 ℓ.2) (hF : Farey F.1 F.2) (hγ : γ ∈ T.deck)
    (homotopic : β * γ⁻¹ ∈ T.contractible) (room : SameRegion (T.arcs {ℓ}) F (γ • F)) :
    canFind_straighten.run (T, ℓ, F, β • F) = γ • F := by
  have hβ : β ∈ T.deck := by simpa using mul_mem (contractible_le_deck homotopic) hγ
  obtain ⟨normal, ν, hν, eq⟩ :=
    canFind_straighten.spec (T, ℓ, F, β • F) ⟨inferInstance, hℓ, hF, hF.map (deck_le_modular hβ)⟩
  rw [← eq, show ν • β • F = (ν * (β * γ⁻¹)) • γ • F by simp only [mul_smul, inv_smul_smul]] at normal ⊢
  exact ((normal_of_sameRegion (Z := γ • F) hℓ hF (hF.map (deck_le_modular hγ)) room).unique hℓ normal
    (mul_mem hν homotopic)).symm

/-- Let the curve `β` lie in a group `H` of closed geodesics that miss the arc `ℓ`. If the loop `w` is homotopic to a
member of `H`, one can find that member. -/
theorem canFind_intoPiece : CanFind
    (fun ((T, ℓ, β, w) : Triangulation × Chord × Lift × Lift) => T.IsClosed ∧ T.IsArc ℓ ∧ T.IsCurve β.1 ∧ w.1 ∈ T.deck)
    fun (T, ℓ, β, w) (a : Lift) => ∀ H ≤ T.deck, β.1 ∈ H → (∀ γ ∈ H, γ ≠ 1 → (∀ p, γ p ≠ p) ∧ T.Avoids γ ℓ) →
      ∀ a' ∈ H, T.push a' = T.push w.1 → a.1 = a' := by
  refine ⟨fun (T, ℓ, β, w) =>
    let F := canFind_frame.run (T, [ℓ])
    let E := canFind_edgeAcross.run (F.1, F.2 * β * F.2⁻¹)
    F.2⁻¹ * toLift (carry E (canFind_straighten.run (F.1, F.2.1 • ℓ, E, (F.2.1 * w.1 * F.2.1⁻¹) • E))) * F.2,
      by polytime, ?_⟩
  rintro ⟨T, ℓ, β, w⟩ ⟨closed, hℓ, curve, hw⟩ H le hβ avoids a ha homotopic
  have spec := canFind_frame.spec (T, [ℓ]) (by simpa using hℓ.isArcSystem)
  dsimp only
  generalize canFind_frame.run _ = frame at spec
  obtain ⟨T', φ⟩ := frame
  obtain ⟨hφ, edge⟩ := spec
  have := hφ.isClosed
  replace edge : Farey (φ.1 • ℓ).1 (φ.1 • ℓ).2 := edge ℓ (.head _)
  obtain ⟨hE, left, right⟩ := canFind_edgeAcross.spec (T', φ * β * φ⁻¹) (curve.conj hφ)
  dsimp only
  generalize canFind_edgeAcross.run _ = E at *
  obtain ⟨F, rfl⟩ : ∃ F, φ.1 • F = E := ⟨_, smul_inv_smul ..⟩
  have doors {D : Chord} : φ.1 • D ∈ T'.arcs {φ.1 • ℓ} ↔ D ∈ T.arcs {ℓ} := by
    rw [← smul_mem_arcs_image hφ, Set.image_singleton]
  have sides {x : Cusp} := apply_mem_leftOf_conj (γ := β.1) (x := x) hφ.preservesOrder
  have room := sameRegion_of_avoids (F := F) hℓ le avoids curve hβ (fun h => right (sides.2 (h.1 (sides.1 left))))
    (fun hD h => hE.not_linked (farey_of_mem_doors edge (doors.2 hD)) (hφ.linked_iff.2 h)) ha
  have mem := hφ.conj_mem (le ha)
  rw [straighten_run_eq edge hE mem
    (by simpa [mul_assoc] using hφ.conj_mem_contractible ((push_eq_push_iff hw (le ha)).1 homotopic.symm)),
    carry_eq (deck_le_modular mem) hE.ne rfl rfl]
  · simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_toLift (deck_le_lifts mem)]
    simp [mul_assoc]
  intro D hD
  obtain ⟨D, rfl⟩ : ∃ F, φ.1 • F = D := ⟨_, smul_inv_smul ..⟩
  simpa only [mul_smul, inv_smul_smul, onLeft_smul hφ.preservesOrder] using room D (doors.1 hD)

end MappingClasses
