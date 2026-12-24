import HyperbolicNonsofic.CoverCount.LinearAlgebra
import HyperbolicNonsofic.CoverCount.Lines

/-!
# The code is large (Section 6.1)

The conditions of two types separate into one system of equations for each vertex of the cover where those types meet,
and Proposition 5.2 gives each system many solutions. A lift that does not close up costs at most one dimension. Euler's
formula then passes from two types to all three.
-/

noncomputable section

namespace HyperbolicNonsofic

open Equiv Finset LinearCode Module

variable {J : Type} {p : Edge → Perm J} {i : Fin 3}

/-- A function of low degree at each vertex of type `i` in the cover. -/
abbrev LocalFamily (J : Type) (i : Fin 3) : Type := ∀ v : {v : Vertex // v.type = i} × J, localCode v.1

/-- A family gives a function on the lifts, once `s` says on which sheet each lift passes its vertex of type `i`. -/
def readFamily (i : Fin 3) (s : G → Perm J) : LocalFamily J i →ₗ[K] G × J → K where
  toFun Ψ ω := (Ψ (⟨vertex ω.1 i, rfl⟩, s ω.1 ω.2)).1 ω.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readFamily_eq {s : G → Perm J} (Ψ : LocalFamily J i) {ω : G × J} (v : {v : Vertex // v.type = i} × J)
    (hv : vertex ω.1 i = v.1) (hs : s ω.1 ω.2 = v.2) : readFamily i s Ψ ω = (Ψ v).1 ω.1 :=
  congrArg (fun v => (Ψ v).1 ω.1) (Prod.ext (Subtype.ext hv) hs)

theorem readFamily_injective (s : G → Perm J) : Function.Injective (readFamily i s) := fun Ψ Ψ' h => by
  ext v g
  by_cases hv : vertex g i = v.1
  · have read (Ψ) := readFamily_eq (s := s) Ψ (ω := (g, (s g).symm v.2)) v hv (by simp)
    rw [← read, ← read, h]
  · have outside : vertex g v.1.1.type ≠ v.1 := by rwa [v.1.2]
    rw [(Ψ v).2.1 g outside, (Ψ' v).2.1 g outside]

/-- If the sheet is constant along a line, then the whole line reads a single member of the family. -/
theorem readFamily_mem {s : G → Perm J} (Ψ : LocalFamily J i) {k : Fin 3} (hk : k = i ∨ k = i + 1)
    (constant : ∀ ω t, s (page ω.1 k t) (line p k ω t).2 = s ω.1 ω.2) : readFamily i s Ψ ∈ lineCode p k := fun ω => by
  let v : {v : Vertex // v.type = i} × J := (⟨vertex ω.1 i, rfl⟩, s ω.1 ω.2)
  rw [show readFamily i s Ψ ∘ line p k ω = (Ψ v).1 ∘ page ω.1 k from
    funext fun t => readFamily_eq Ψ v (vertex_page hk) (constant ω t)]
  exact (Ψ v).2.2 ω.1 k hk

/-- The vertices of one type partition the triangles. -/
theorem sum_card_vertex_triangles (i : Fin 3) : ∑ v : {v : Vertex // v.type = i}, #v.1.triangles = Fintype.card G := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := fun g => (⟨vertex g i, rfl⟩ : {v : Vertex // v.type = i}))
    fun _ _ => mem_coe.2 (mem_univ _)]
  exact sum_congr rfl fun v _ => congrArg card (by ext; simp [v.2, Subtype.ext_iff])

variable [Fintype J]

theorem finrank_localFamily : ρ i * Fintype.card (G × J) ≤ finrank K (LocalFamily J i) :=
  calc ρ i * Fintype.card (G × J) = ∑ v : {v : Vertex // v.type = i} × J, ρ i * #v.1.1.triangles := by
        rw [Fintype.card_prod, ← sum_card_vertex_triangles i, Fintype.sum_prod_type_right]
        simp [← mul_sum, mul_comm, mul_left_comm]
    _ ≤ ∑ v : {v : Vertex // v.type = i} × J, (finrank K (localCode v.1) : ℚ) :=
        sum_le_sum fun v _ => by simpa only [v.1.2] using finrank_localCode v.1
    _ = _ := by rw [finrank_pi_fintype, Nat.cast_sum]

variable [DecidableEq J] (p)

/-- The lifts that break at their vertex of type `i`: they leave one edge and enter the next on different sheets. -/
def brokenLifts (i : Fin 3) : Finset (G × J) := {ω | exit p i ω.1 ω.2 ≠ entry p (i + 1) ω.1 ω.2}

/-- The lifts that do not close up. Their number is the paper's `M`. -/
def openLifts : Finset (G × J) := {ω | exit p 2 ω.1 ω.2 ≠ ω.2}

/-- Lemma 6.2 at the vertices of any one type: each broken lift costs at most one dimension. -/
theorem dim_two_types (i : Fin 3) :
    ρ i * Fintype.card (G × J) ≤ dim (lineCode p i ⊓ lineCode p (i + 1)) + #(brokenLifts p i) := by
  -- A family can be read on the way into the vertex or on the way out, and only broken lifts see a difference.
  let difference := LinearMap.funLeft K K (Subtype.val : brokenLifts p i → G × J) ∘ₗ
    (readFamily i (exit p i) - readFamily i (entry p (i + 1)))
  have agree (Ψ) (h : difference Ψ = 0) : readFamily i (exit p i) Ψ = readFamily i (entry p (i + 1)) Ψ := by
    ext ω
    by_cases broken : ω ∈ brokenLifts p i
    · exact sub_eq_zero.1 (congrFun h ⟨ω, broken⟩)
    · exact readFamily_eq Ψ (⟨vertex ω.1 i, rfl⟩, _) rfl (by simpa [brokenLifts] using broken)
  have kernel : finrank K (LinearMap.ker difference) ≤ dim (lineCode p i ⊓ lineCode p (i + 1)) := by
    rw [← Submodule.finrank_map_of_injective (readFamily_injective (exit p i))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨Ψ, h, rfl⟩
    exact ⟨readFamily_mem Ψ (.inl rfl) fun _ _ => exit_line,
      agree Ψ h ▸ readFamily_mem Ψ (.inr rfl) fun _ _ => entry_line⟩
  have range : finrank K (LinearMap.range difference) ≤ #(brokenLifts p i) :=
    (Submodule.finrank_le _).trans (by simp)
  refine finrank_localFamily.trans ?_
  rw [← difference.finrank_range_add_finrank_ker, add_comm]
  exact_mod_cast add_le_add kernel range

/-- **Lemma 6.2.** A lift can break only at the vertex where it starts and ends. -/
theorem dim_pairs : ρ 0 * Fintype.card (G × J) ≤ dim (lineCode p 0 ⊓ lineCode p 1) ∧
    ρ 1 * Fintype.card (G × J) ≤ dim (lineCode p 1 ⊓ lineCode p 2) ∧
    ρ 2 * Fintype.card (G × J) - #(openLifts p) ≤ dim (lineCode p 2 ⊓ lineCode p 0) := by
  have d₀ := dim_two_types p 0
  have d₁ := dim_two_types p 1
  have d₂ := dim_two_types p 2
  rw [show brokenLifts p 0 = ∅ by simp [brokenLifts, exit, entry], show (0 + 1 : Fin 3) = 1 from rfl] at d₀
  rw [show brokenLifts p 1 = ∅ by simp [brokenLifts, exit, entry], show (1 + 1 : Fin 3) = 2 from rfl] at d₁
  rw [show brokenLifts p 2 = openLifts p from rfl, show (2 + 1 : Fin 3) = 0 from rfl] at d₂
  push_cast [card_empty] at d₀ d₁
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The code has nearly one dimension for every eight lifts, less half a dimension for each lift that does not close. -/
theorem code_is_large : (ρ 0 + ρ 1 + ρ 2 - 1 / 2) * Fintype.card (G × J) - #(openLifts p) ≤ 2 * dim (code p) := by
  obtain ⟨d₀, d₁, d₂⟩ := dim_pairs p
  have euler := (Nat.cast_le (α := ℚ)).2 (euler_inequality (dual_lineCode p 0) (dual_lineCode p 1) (dual_lineCode p 2))
  rw [code]
  push_cast at euler
  linarith

end HyperbolicNonsofic
