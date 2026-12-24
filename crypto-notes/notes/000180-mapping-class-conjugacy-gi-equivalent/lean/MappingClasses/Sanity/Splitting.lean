import MappingClasses.Cutting.Dissect
import MappingClasses.Gluing.Glue

/-!
# A curve singles out a part of homology

The closed paths in a piece next to a curve span neither nothing nor everything in homology, and a class that fixes the
oriented curve preserves this span. This is the idea behind the criterion of Casson and Bleiler. We test homology with
*characters*, that is, homomorphisms from the fundamental group to `ℤ`, written multiplicatively. They are glued
together from characters of the pieces by van Kampen's theorem.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

namespace Sanity

variable {T : Triangulation} {γ : Perm Cusp}

/-- The fundamental group is free of rank at least two, so some character other than `1` vanishes on a given loop. -/
private theorem exists_character (l : T.deck) : ∃ χ : T.deck →* Multiplicative ℤ, χ l = 1 ∧ ∃ g, χ g ≠ 1 := by
  obtain ⟨D, polygon⟩ := T.exists_isPolygon
  let side (e) : T.deck := ⟨_, D.pairing_mem e⟩
  have noncyclic (g : Perm Cusp) : ∃ e, D.pairing e ∉ Subgroup.zpowers g := by
    by_contra! all
    have le : T.deck ≤ .zpowers g := D.closure_pairing ▸ (Subgroup.closure_le _).2 (Set.range_subset_iff.2 all)
    obtain ⟨i, hi : g ^ i = _⟩ := le (T.loop_mem ⊤)
    obtain ⟨j, hj : g ^ j = _⟩ := le (T.loop_mem 0)
    refine (T.ccw_loop farey_base.ne.symm).ne₂₃ (T.loop_injective ?_)
    rw [loop_deck_apply (T.loop_mem ⊤), ← hi, ← hj, zpow_mul_comm, mul_inv_cancel_right]
  have dual (e) (ne : D.pairing e ≠ 1) : ∃ χ : T.deck →* Multiplicative ℤ,
      ∀ e', χ (side e') = .ofAdd ((if e' = e then 1 else 0) - if T.rev e' = e then 1 else 0) := by
    have cocycle : T.IsCocycle fun e' =>
        Multiplicative.ofAdd ((if e' = e then 1 else 0) - if T.rev e' = e then 1 else 0 : ℤ) :=
      fun e' => by simp only [T.rev_rev, ← ofAdd_neg, neg_sub]
    refine ⟨cocycle.hom, polygon.holonomy_pairing cocycle fun e' one => ?_⟩
    rw [ite_eq_right (by rintro rfl; exact ne one), ite_eq_right (by rintro rfl; simp [D.isCocycle e', one] at ne)]
    rfl
  obtain ⟨e₁, first⟩ := noncyclic 1
  obtain ⟨e₂, second⟩ := noncyclic (D.pairing e₁)
  obtain ⟨χ₁, h₁⟩ := dual e₁ fun one => first (by simp [one])
  obtain ⟨χ₂, h₂⟩ := dual e₂ fun one => second (one ▸ one_mem _)
  by_cases vanishes : χ₁ l = 1
  · exact ⟨χ₁, vanishes, side e₁, by simp [h₁, T.rev_ne]⟩
  have ne : e₂ ≠ e₁ := by rintro rfl; simp at second
  have ne' : T.rev e₂ ≠ e₁ := by rintro rfl; exact second ⟨-1, by simp [D.isCocycle e₂]⟩
  exact ⟨.mk' (fun g => .ofAdd ((χ₁ l).toAdd * (χ₂ g).toAdd - (χ₂ l).toAdd * (χ₁ g).toAdd)) fun g g' => by
    simp only [map_mul, toAdd_mul, ← ofAdd_add]; congr 1; ring, by simp [mul_comm], side e₂,
    by simpa [h₁, h₂, ne, ne', T.rev_ne]⟩

variable {R : Set (Perm Cusp)} {I E : Type} {piece : I → Triangulation} {pieceOf : E → I} {cusp : E → Cusp}
  {opp : E → E} {c : I → Cusp → Cusp} (h : T.CutsInto R piece pieceOf cusp opp c) {x : E}

/-- If the surface is cut along one curve, some character lives on the piece at the side `x` and on no other piece. -/
private theorem exists_character_inside (only : ∀ y, opp y ≠ y → y = x ∨ y = opp x) :
    ∃ χ : T.deck →* Multiplicative ℤ, (∃ g : (piece (pieceOf x)).deck, χ (h.chart (pieceOf x) g) ≠ 1) ∧
      ∀ j, j ≠ pieceOf x → ∀ g : (piece j).deck, χ (h.chart j g) = 1 := by
  classical
  generalize pieceOf x = i
  let around (j : I) (p : Cusp) : (piece i).deck := if j = i then ⟨_, loop_mem _ p⟩ else 1
  obtain ⟨χ, balanced, g, ne⟩ :=
    exists_character (around (pieceOf x) (cusp x) * around (pieceOf (opp x)) (cusp (opp x)))
  let ι : ∀ j, (piece j).deck →* Multiplicative ℤ := Function.update (fun _ => 1) i χ
  have onLoop (j : I) (p : Cusp) : ι j ⟨_, loop_mem _ p⟩ = χ (around j p) := by
    obtain rfl | other := eq_or_ne j i <;> simp [ι, around, *]
  rw [map_mul] at balanced
  obtain ⟨Φ, b, restricts, -⟩ := h.exists_hom ι (fun _ => 1) (by simp) fun y side => by
    simp only [onLoop, one_mul, inv_one, mul_one]
    obtain rfl | rfl := only y side
    exacts [eq_inv_of_mul_eq_one_right balanced, (h.opp_opp x).symm ▸ eq_inv_of_mul_eq_one_left balanced]
  exact ⟨Φ, ⟨g, by simpa [restricts, ι]⟩, fun j other g => by simp [restricts, ι, other]⟩

/-- Some character other than `1` vanishes on that piece. It counts the crossings with the curve if the curve does not
separate, and otherwise lives on the other piece. -/
private theorem exists_character_outside (side : opp x ≠ x) (only : ∀ y, opp y ≠ y → y = x ∨ y = opp x) :
    ∃ χ : T.deck →* Multiplicative ℤ, (∃ g, χ g ≠ 1) ∧
      ∀ g : (piece (pieceOf x)).deck, χ (h.chart (pieceOf x) g) = 1 := by
  classical
  by_cases same : pieceOf x = pieceOf (opp x)
  · obtain ⟨Φ, b, restricts, door⟩ := h.exists_hom (fun _ => 1)
      (fun y => Multiplicative.ofAdd ((if y = x then 1 else 0) - if opp y = x then 1 else 0 : ℤ))
      (fun y => by simp only [h.opp_opp, ← ofAdd_neg, neg_sub]) (by simp)
    exact ⟨Φ, ⟨h.atlas.door x, fun one => by simpa [one, same, side] using door x side⟩, by simp only [restricts]; simp⟩
  · obtain ⟨χ, ⟨g, ne⟩, vanishes⟩ := exists_character_inside h (x := opp x) fun y hy => by
      simpa only [h.opp_opp] using (only y hy).symm
    exact ⟨χ, ⟨_, ne⟩, vanishes _ same⟩

/-- To each curve belongs a set of closed paths whose span in homology is neither zero nor everything, and which is
preserved by every class that fixes the curve. -/
theorem exists_invariant_part (hγ : T.IsCurve γ) : ∃ A : Set T.deck,
    (∃ χ : T.deck →* Multiplicative ℤ, ∃ α ∈ A, χ α ≠ 1) ∧
    (∃ χ : T.deck →* Multiplicative ℤ, (∃ β, χ β ≠ 1) ∧ ∀ α ∈ A, χ α = 1) ∧
    ∀ φ (hφ : IsLift T T φ), T.SameCurve γ (φ * γ * φ⁻¹) → ∀ α ∈ A, hφ.deckEquiv α ∈ A := by
  -- Cut along the curve, and take the closed paths in the piece at its side `x`.
  let L : List Lift := [⟨γ, deck_le_lifts hγ.mem⟩]
  have curves : T.curves L = T.saturate {γ} := by simp [L, Triangulation.curves, saturate]
  obtain ⟨D, c, dissects⟩ : ∃ (D : Dissection) (c : _), D.Dissects T (T.saturate {γ}) 1 c :=
    curves ▸ ⟨_, Cutting.canFind_dissects.spec (T, L, 1) ⟨curves ▸ hγ.isCurveSystem, .one T, .one⟩⟩
  have h := dissects.cutsInto
  obtain ⟨x, a, side, eq⟩ := h.exists_side (subset_saturate rfl)
  have same : T.SameCurve (h.side x).1 γ := ⟨a, a.2, eq⟩
  have isConj {u v : T.deck} (h : T.SameCurve u v) : IsConj v u :=
    let ⟨δ, mem, eq⟩ := h.symm
    isConj_iff.2 ⟨⟨δ, mem⟩, Subtype.ext eq⟩
  have only (y) (hy : D.opp y ≠ y) : y = x ∨ y = D.opp x := by
    obtain ⟨-, ⟨_, rfl, along | against⟩, -⟩ := (h.side_cases y).resolve_left (hy ·.1)
    exacts [.inl (h.eq_of_isConj (isConj (same.trans along))),
      .inr (h.isConj_inv_iff.1 (isConj (same.inv.trans against))).1]
  obtain ⟨χ, ⟨g, ne⟩, -⟩ := exists_character_inside h only
  obtain ⟨χ', ne', vanishes⟩ := exists_character_outside h side only
  refine ⟨{α | ∃ g : (D.piece (D.pieceOf x)).deck, T.SameCurve (h.chart (D.pieceOf x) g) α}, ⟨χ, _, ⟨g, .refl _⟩, ne⟩,
    ⟨χ', ne', fun α ⟨g, hg⟩ => ?_⟩, fun φ hφ fixed α ⟨g, hg⟩ => ?_⟩
  · obtain ⟨δ, rfl⟩ := isConj_iff.1 (isConj hg.symm)
    simp [vanishes]
  -- A lift that fixes the axis maps the region beside it to itself.
  obtain ⟨δ, hδ, eq⟩ := ((same.conj hφ).trans fixed.symm).trans same.symm
  have lift := hφ.deck_mul hδ
  have piece := h.isPiece (D.pieceOf x)
  have preserves : Preserves φ (T.saturate {γ}) := fun β => by
    have key {γ} (fixed : T.SameCurve γ (φ * γ * φ⁻¹)) : T.SameCurve γ (φ * β * φ⁻¹) ↔ T.SameCurve γ β :=
      ⟨fun h => by simpa [mul_assoc] using (fixed.symm.trans h).conj hφ.inv, fun h => fixed.trans (h.conj hφ)⟩
    simp [saturate, key fixed, key (conj_inv (a := γ) ▸ fixed.inv)]
  obtain ⟨u, induces, -⟩ := piece.exists_induces_of_side lift ((h.system.preserves hδ).mul preserves)
    ((h.side_cases x).resolve_left (side ·.1)).2.2.1 (by simpa [mul_assoc] using eq)
  have mem := (piece.isLift piece lift induces).conj_mem g.2
  refine ⟨⟨_, mem⟩, .trans (.symm ⟨δ, hδ, ?_⟩) (hg.conj hφ)⟩
  rw [h.chart_val mem, h.chart_val g.2, piece.embed_conj piece lift induces g.2]
  simp [mul_assoc]

end Sanity

end MappingClasses
