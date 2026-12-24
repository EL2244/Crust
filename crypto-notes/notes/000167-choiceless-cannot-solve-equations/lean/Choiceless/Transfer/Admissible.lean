import Choiceless.SmallOrbits
/-! Admissible chains (Section 7.2). Two members of a grid family differ by a *twist* `δ = c' - c`, which a translation
can concentrate at any one vertex. -/
namespace Choiceless
open Finset

variable {p m : ℕ} {δ : C₀ p m} {B B' : Finset (Face m)} {φ ψ ζ : C₁ p m}

/-- The set `Ψ_v`: after the translation by `ψ`, all that is left of the twist is at `v`. -/
def MovesTwistTo (δ : C₀ p m) (v : Vertex m) (ψ : C₁ p m) : Prop := ∂₁ ψ = δ - (∑ u, δ u) • point p v

/-- **Definition 7.4.** The chain moves the twist onto a plane that avoids the obstacles `B`. -/
def Admissible (δ : C₀ p m) (B : Finset (Face m)) (ψ : C₁ p m) : Prop := ∃ v, LiesIn {v} (K B) ∧ MovesTwistTo δ v ψ

theorem Admissible.mono (h : Admissible δ B' ψ) (sub : B ⊆ B') : Admissible δ B ψ :=
  h.imp fun _ h => ⟨h.1.mono (K_anti sub), h.2⟩

theorem Admissible.left (h : Admissible δ (B ∪ B') ψ) : Admissible δ B ψ := h.mono subset_union_left
theorem Admissible.right (h : Admissible δ (B ∪ B') ψ) : Admissible δ B' ψ := h.mono subset_union_right

theorem admissible_add_cycle (cycle : ∂₁ ζ = 0) : Admissible δ B (ψ + ζ) ↔ Admissible δ B ψ := by
  simp only [Admissible, MovesTwistTo, map_add, cycle, add_zero]

private theorem exists_vertex (few : 2 * B.card ≤ m) : ∃ v, LiesIn {v} (K B) :=
  let ⟨t, ht⟩ := allDirections_K few 0
  ⟨fun _ => t, _, ht, by simp⟩

theorem exists_admissible (δ : C₀ p m) (few : 2 * B.card ≤ m) : ∃ ψ, Admissible δ B ψ := by
  obtain ⟨v, hv⟩ := exists_vertex few
  obtain ⟨ψ, hψ⟩ := (exists_boundary_iff (δ - (∑ u, δ u) • point p v)).2 (by simp [← mul_sum])
  exact ⟨ψ, v, hv, hψ⟩

/-- **Lemma 7.5.** The twist can travel to any vertex of the planes without leaving them. -/
theorem Admissible.move (h : Admissible δ B ψ) (few : 2 * B.card ≤ m) {v : Vertex m} (hv : LiesIn {v} (K B)) :
    ∃ π ∈ chainsIn p (K B), MovesTwistTo δ v (ψ + π) := by
  obtain ⟨u, hu, hψ⟩ := h
  obtain ⟨π, inside, path⟩ := exists_path p (allDirections_K few) hv hu
  refine ⟨(∑ u, δ u) • π, Submodule.smul_mem _ _ inside, ?_⟩
  rw [MovesTwistTo, map_add, map_smul, hψ, path, smul_sub]
  abel

/-- So it can dodge further obstacles, and keep away from the present ones while it does. -/
theorem Admissible.dodge (h : Admissible δ B ψ) (few : 2 * (B' ∪ B).card ≤ m) :
    ∃ π ∈ chainsIn p (K B), Admissible δ (B' ∪ B) (ψ + π) := by
  obtain ⟨v, hv⟩ := exists_vertex few
  have sub : B ⊆ B' ∪ B := subset_union_right
  obtain ⟨π, inside, moved⟩ := h.move (by have := card_le_card sub; omega) (hv.mono (K_anti sub))
  exact ⟨π, inside, v, hv, moved⟩

/-- Two admissible chains differ by a chain in the planes and a cycle. -/
theorem Admissible.compare (hφ : Admissible δ B φ) (hψ : Admissible δ B ψ) (few : 2 * B.card ≤ m) :
    ∃ π ∈ chainsIn p (K B), ∂₁ (φ + π - ψ) = 0 := by
  obtain ⟨v, hv, hψ⟩ := hψ
  obtain ⟨π, inside, moved⟩ := hφ.move few hv
  exact ⟨π, inside, by rw [map_sub, moved, hψ, sub_self]⟩

end Choiceless
