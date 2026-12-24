import Shared.Algebra.Graphs.PlanarDefs
import Shared.Algebra.Graphs.Basic

/-! # Some graphs are planar -/

namespace SimpleGraph
variable {V : Type*} {G H : SimpleGraph V}

/-- A subgraph of a planar graph is planar. -/
theorem IsPlanar.anti (h : G.IsPlanar) (le : H ≤ G) : H.IsPlanar :=
  let ⟨D⟩ := h
  let up (e : H.edgeSet) : G.edgeSet := ⟨e, edgeSet_subset_edgeSet.2 le e.2⟩
  ⟨D.point, fun e => D.arc (up e), D.point_injective, fun _ => D.arc_continuous _, fun e => D.arc_ends (up e),
    fun _ => D.arc_ne_point _, fun e e' t ht t' ht' eq =>
      have h := D.no_crossing (up e) (up e') t ht t' ht' eq
      ⟨Subtype.ext (congrArg (fun e : G.edgeSet => e.1) h.1), h.2⟩⟩

/-- A drawing by straight segments is a drawing. -/
theorem isPlanar_of_segments [LinearOrder V] (p : V → ℝ × ℝ) (hp : p.Injective)
    (avoid : ∀ a b, a < b → G.Adj a b → ∀ v, ∀ t ∈ Set.Ioo (0 : ℝ) 1, p a + t • (p b - p a) ≠ p v)
    (apart : ∀ a b, a < b → G.Adj a b → ∀ c d, c < d → G.Adj c d → ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      p a + s • (p b - p a) = p c + t • (p d - p c) → a = c ∧ b = d) : G.IsPlanar := by
  have sorted (e : G.edgeSet) : ∃ a b, a < b ∧ G.Adj a b ∧ e.1 = s(a, b) := by
    obtain ⟨⟨a, b⟩, (adj : G.Adj a b)⟩ := e
    obtain lt | lt := adj.ne.lt_or_gt
    exacts [⟨a, b, lt, adj, rfl⟩, ⟨b, a, lt, adj.symm, Sym2.eq_swap⟩]
  choose a b lt adj eq using sorted
  refine ⟨p, fun e t => p (a e) + t • (p (b e) - p (a e)), hp, fun e => Continuous.continuousOn (by fun_prop),
    fun e => by simp [eq e], fun e t ht v => avoid _ _ (lt e) (adj e) v t ht, fun e f s hs t ht meet => ?_⟩
  obtain ⟨ha, hb⟩ := apart _ _ (lt e) (adj e) _ _ (lt f) (adj f) s hs t ht meet
  obtain rfl : e = f := Subtype.ext (by rw [eq e, eq f, ha, hb])
  exact ⟨rfl, smul_left_injective ℝ (sub_ne_zero.2 (hp.ne (lt e).ne')) (add_left_cancel meet)⟩

/-- The complete graph on four vertices is planar: draw a triangle around the origin. So the bound `3 n - 6` is attained. -/
theorem isPlanar_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsPlanar := by
  have pairs {P : Fin 4 → Fin 4 → Prop} (h : P 0 1 ∧ P 0 2 ∧ P 0 3 ∧ P 1 2 ∧ P 1 3 ∧ P 2 3) (a b) (lt : a < b) : P a b := by
    fin_cases a <;> fin_cases b <;> first | exact absurd lt (by decide) | tauto
  refine isPlanar_of_segments ![(0, 0), (1, 0), (0, 1), (-1, -1)] ?_ (pairs ?_) (pairs ?_)
  · intro a b; fin_cases a <;> fin_cases b <;> simp [Prod.ext_iff]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro - v t ⟨_, _⟩ <;> fin_cases v <;> simp [Prod.ext_iff] <;> intros <;> linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine fun _ => pairs ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rintro - s ⟨_, _⟩ t ⟨_, _⟩ <;> simp [Prod.ext_iff] <;> intros <;> linarith

end SimpleGraph
