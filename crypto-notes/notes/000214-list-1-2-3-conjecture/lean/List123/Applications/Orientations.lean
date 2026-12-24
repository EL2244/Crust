import List123.Applications.Conditions
import Shared.Algebra.Graphs.Multigraph

/-!
# Forbidden out-degrees (Corollary 6.2)

A variable `y e ∈ {0, 1}` says whether the edge `e` is reversed. The out-degree of a vertex is then a constant plus a linear
form in the edges at that vertex. Each edge has one spare value, which its two ends share.
-/

open Finset

namespace List123

variable {V E : Type*} (G : Multigraph V E)

/-- The orientation that reverses the edges with `y e = 1`. -/
def reverseEdges (y : E → ℚ) : Multigraph V E where
  tail e := if y e = 1 then G.head e else G.tail e
  head e := if y e = 1 then G.tail e else G.head e

theorem isOrientation_reverseEdges (y : E → ℚ) : IsOrientation (reverseEdges G y) G := fun e => by
  by_cases h : y e = 1 <;> simp [Multigraph.ends, reverseEdges, h]

variable [DecidableEq V]

/-- What the out-degree of `v` gains when the edge `e` is reversed. -/
def outDegreeGain : Matrix V E ℚ := .of fun v e => (if G.head e = v then 1 else 0) - if G.tail e = v then 1 else 0

variable [Fintype E]

theorem outDegree_reverseEdges {y : E → ℚ} (hy : ∀ e, y e = 0 ∨ y e = 1) (v : V) :
    outDegree (reverseEdges G y) v = outDegree G v + outDegreeGain G v ⬝ᵥ y := by
  simp only [outDegree, card_filter, Nat.cast_sum, dotProduct, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rcases hy e with h | h <;> simp [reverseEdges, outDegreeGain, h]

/-- Every edge at a vertex of `J` lies in `N(J)`, and it has only two ends. -/
theorem sum_degree_le_two_mul_card_occurring {G : Multigraph V E} (hG : G.IsLoopless) (J : Finset V) :
    ∑ v ∈ J, G.degree v ≤ 2 * #(occurring (outDegreeGain G) J) := by
  have oneEnd (f : E → V) (hf : ∀ e, outDegreeGain G (f e) e ≠ 0) :
      ∑ v ∈ J, #{e | f e = v} ≤ #(occurring (outDegreeGain G) J) :=
    calc ∑ v ∈ J, #{e | f e = v} = #{e | f e ∈ J} := sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ _ := card_le_card fun e he => mem_occurring.2 ⟨f e, (mem_filter.1 he).2, hf e⟩
  simp only [G.degree_eq, sum_add_distrib, two_mul]
  exact add_le_add (oneEnd G.tail fun e => by simp [outDegreeGain, (hG e).symm])
    (oneEnd G.head fun e => by simp [outDegreeGain, hG e])

/-- **Corollary 6.2.** -/
theorem forbidden_out_degrees : ForbiddenOutDegrees := by
  intro V E _ _ _ G hG F hF
  let gains (v : V) : Finset ℚ := (F v).image fun k : ℤ => (k : ℚ) - outDegree G v
  have half (v : V) (hv : (gains v).Nonempty) : 2 * (#(gains v) + extraCopies (outDegreeGain G) v) ≤ G.degree v := by
    have h₁ : #(gains v) ≤ #(F v) := card_image_le
    have h₂ : (2 * (#(F v) + 1) : ℚ) ≤ G.degree v := by linarith [(hF v).resolve_left (image_nonempty.1 hv).ne_empty]
    have h₃ := extraCopies_le_one (outDegreeGain G) v
    norm_cast at h₂
    omega
  obtain ⟨y, hy, avoids⟩ := exists_notMem_of_count (outDegreeGain G) (L := fun _ => {0, 1}) (c := 1) gains
    (fun _ => card_pair zero_ne_one) fun J hJ => by
      have := (sum_le_sum fun v hv => half v (hJ v hv)).trans (sum_degree_le_two_mul_card_occurring hG J)
      rw [← mul_sum] at this
      omega
  refine ⟨reverseEdges G y, isOrientation_reverseEdges G y, fun v hv => avoids v (mem_image.2 ⟨_, hv, ?_⟩)⟩
  simp [outDegree_reverseEdges G (y := y) (by simpa using hy)]

theorem even_degrees : EvenDegrees := by
  refine fun V E _ _ _ G hG even F hF => forbidden_out_degrees V E G hG F fun v => (hF v).imp_right fun _ => ?_
  obtain ⟨k, hk⟩ := even v
  have : 2 * (#(F v) + 1) ≤ G.degree v := by omega
  have : (2 * (#(F v) + 1) : ℚ) ≤ G.degree v := by exact_mod_cast this
  linarith

end List123
