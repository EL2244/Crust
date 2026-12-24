import HyperbolicNonsofic.Complex

/-!
# The girths of the links

The bounds of Lemma 3.3 are attained: there are rings of eight triangles at the first type of vertex and rings of six at
the others. The main theorems use none of this.
-/

namespace HyperbolicNonsofic

open SimpleGraph

variable {g h c : G} {i j : Fin 3}

/-- The triangle `h` joins its other two vertices in the link. -/
theorem link_adj (e : vertex h i = vertex c i) : (X.link (vertex c i)).Adj (vertex h (i + 1)) (vertex h (i - 1)) := by
  rw [← e, ← cosetComplex_toSimplicial, TriangleComplex.link_toSimplicial]
  have : cosetComplex.Tri (vertex h i) (vertex h (i + 1)) (vertex h (i - 1)) :=
    ⟨h, i + 1, congrArg _ (by omega), rfl, congrArg _ (by omega)⟩
  exact ⟨this.arc₂₃.ne, .inl this⟩

theorem link_adj_left (e : vertex h i = vertex c i) (t : K) :
    (X.link (vertex c i)).Adj (vertex h (i - 1)) (vertex (h * u i t) (i + 1)) := by
  have : vertex (h * u i t) (i - 1) = vertex h (i - 1) := by simpa using vertex_mul_u_succ (i := i - 1)
  exact this ▸ (link_adj (vertex_mul_u.trans e)).symm

theorem link_adj_right (e : vertex h i = vertex c i) (s : K) :
    (X.link (vertex c i)).Adj (vertex h (i + 1)) (vertex (h * u (i + 1) s) (i - 1)) :=
  vertex_mul_u (g := h) (i := i + 1) (t := s) ▸ link_adj (vertex_mul_u_succ.trans e)

/-- A vertex knows its type and the coordinate that is constant on it. -/
theorem vertex_ne (ne : i ≠ j ∨ g.x (i - 1) ≠ h.x (i - 1)) : vertex g i ≠ vertex h j := fun e => by
  obtain rfl : i = j := congrArg Vertex.type e
  have := (mem_vertexGroup.1 (vertex_eq_vertex_iff.1 e)).x_eq_zero
  simp only [G.x_mul, G.x_inv, Pi.add_apply, Pi.neg_apply, neg_add_eq_zero] at this
  simp [this] at ne

theorem exists_notMem (s : Finset K) (small : s.card < 2 ^ 16) : ∃ a, a ∉ s :=
  let ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := .univ) (small.trans_eq card_K.symm); ⟨a, ha⟩

theorem bar_one : bar 1 = 1 := one_pow _

theorem egirth_le_six (hi : i ≠ 0) : (X.link (vertex g i)).egirth ≤ 6 := by
  obtain ⟨a, ha⟩ := exists_notMem {0, 1} (by simp)
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  obtain ⟨s, hs⟩ : ∃ s, bar s = a := ⟨_, bar_bar a⟩
  have : s ≠ 0 ∧ s ≠ 1 := by constructor <;> rintro rfl <;> simp [← hs, bar_one] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have relation : g * u i 1 * u (i + 1) s * u i (a + 1) * u (i + 1) 1 * u i a * u (i + 1) (s + 1) = g := by
    simp only [mul_assoc, mul_eq_left]
    ext l <;> fin_cases i <;> fin_cases l <;> simp [μ_apply, corner, power, bar_add, bar_one, hs] at hi ⊢ <;> grind
  have last := link_adj_right (c := g) (i := i) (h := g * u i 1 * u (i + 1) s * u i (a + 1) * u (i + 1) 1 * u i a)
    (by simp) (s + 1)
  rw [relation] at last
  refine (egirth_le_length (w := .cons (link_adj_left rfl 1) <| .cons (link_adj_right (by simp) s) <|
    .cons (link_adj_left (by simp) (a + 1)) <| .cons (link_adj_right (by simp) 1) <|
    .cons (link_adj_left (by simp) a) <| .cons last .nil) ?_).trans_eq rfl
  simp [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
  and_intros
  all_goals apply vertex_ne; fin_cases i <;> simp <;> grind

theorem egirth_le_eight : (X.link (vertex g 0)).egirth ≤ 8 := by
  obtain ⟨a, ha⟩ := exists_notMem {0, 1} (by simp)
  obtain ⟨b, hb⟩ := exists_notMem {0, 1, a, a + 1} (Finset.card_le_four.trans_lt (by norm_num))
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have ne (s t : K) : s = t ↔ bar s = bar t := ⟨congrArg _, fun e => by simpa using congrArg bar e⟩
  obtain ⟨s₁, h₁⟩ : ∃ s, bar s = a * b * (a + b) := ⟨_, bar_bar _⟩
  obtain ⟨s₂, h₂⟩ : ∃ s, bar s = b * (1 + b) := ⟨_, bar_bar _⟩
  obtain ⟨s₃, h₃⟩ : ∃ s, bar s = a * (1 + a) := ⟨_, bar_bar _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have : s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₃ ≠ 0 ∧ s₁ + s₂ ≠ 0 ∧ s₂ + s₃ ≠ 0 ∧ s₁ + s₂ + s₃ ≠ 0 := by
    simp only [← bar_eq_zero (t := s₁ + _), ← bar_eq_zero (t := _ + s₃), ← bar_eq_zero (t := s₁),
      ← bar_eq_zero (t := s₂), ← bar_eq_zero (t := s₃), ne_eq, bar_add, h₁, h₂, h₃]
    grind
  let h := g * u 0 1 * u (0 + 1) s₁ * u 0 (a + 1) * u (0 + 1) s₂ * u 0 (a + b) * u (0 + 1) s₃ * u 0 b
  have relation : h * u (0 + 1) (s₁ + s₂ + s₃) = g := by
    simp only [h, mul_assoc, mul_eq_left]
    ext l <;> fin_cases l <;> simp [μ_apply, corner, power, bar_add, h₁, h₂, h₃] <;> grind
  have last := link_adj_right (c := g) (i := 0) (h := h) (by simp only [h, vertex_mul_u, vertex_mul_u_succ])
    (s₁ + s₂ + s₃)
  rw [relation] at last
  refine (egirth_le_length (w := .cons (link_adj_left rfl 1) <| .cons (link_adj_right ?_ s₁) <|
    .cons (link_adj_left ?_ (a + 1)) <| .cons (link_adj_right ?_ s₂) <|
    .cons (link_adj_left ?_ (a + b)) <| .cons (link_adj_right ?_ s₃) <|
    .cons (link_adj_left ?_ b) <| .cons last .nil) ?cycle).trans_eq (by simp)
  case cycle =>
    simp [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    and_intros
    all_goals apply vertex_ne; simp [h] <;> grind
  all_goals simp only [vertex_mul_u, vertex_mul_u_succ]

/-- The links have girths exactly 8, 6 and 6. -/
theorem egirth_link (v : Vertex) : (X.link v).egirth = if v.type = 0 then 8 else 6 := by
  obtain ⟨⟨g, i⟩, rfl⟩ := vertex_surjective v
  split_ifs with e
  · obtain rfl : i = 0 := e
    exact egirth_le_eight.antisymm ((link_girths _).2 rfl)
  · exact (egirth_le_six e).antisymm (link_girths _).1

end HyperbolicNonsofic