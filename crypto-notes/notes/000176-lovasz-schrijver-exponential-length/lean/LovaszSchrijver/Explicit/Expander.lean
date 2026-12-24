import LovaszSchrijver.Definitions.Formula
import Shared.Algebra.Graphs.Margulis

/-!
# An explicit family of expanders

We use the graph of Margulis, Gabber and Galil. Its vertices are the pairs of residues modulo `m`, and four shears join
each vertex to its neighbors. It has degree 8 and edge expansion `7 / 20`.
-/

noncomputable section

namespace LSLowerBound
open Finset

/-- The hypotheses of the lower bounds hold for all large Margulis graphs, with addresses of one fixed length. -/
theorem exists_setting_margulis : ∃ t m₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → Setting (Margulis.graph m) 8 (7 / 20) t := by
  obtain ⟨t, ht⟩ := exists_nat_ge (6 * 10 ^ 15 * ((8 : ℕ) / (7 / 20)) : ℝ)
  refine ⟨t, t, fun m _ hm =>
    ⟨by norm_num, by norm_num, Margulis.graph_regular m, Margulis.isEdgeExpander m,
      le_trans (by norm_num) (ht.trans ?_), ht⟩⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_le]
  exact hm.trans (Nat.le_mul_self m)

/-- The eight ends of edges at a vertex: for each shear, the edge that arrives and the edge that leaves. -/
abbrev Port := Fin 4 × Bool

/-- The edge at a port of the vertex `u`. A loop is at two ports. -/
def edgeAt {m : ℕ} (u : ZMod m × ZMod m) (j : Port) : Fin 4 × ZMod m × ZMod m :=
  (j.1, if j.2 then (Margulis.generators m j.1).symm u else u)

/-- The edges at a vertex, in coordinates. -/
theorem edgeAt_eq {m : ℕ} (u : ZMod m × ZMod m) (j : Port) : edgeAt u j = (j.1,
    if j.2 = false then u
    else if j.1 = 0 then (u.1 - (u.2 + u.2), u.2)
    else if j.1 = 1 then (u.1 - (u.2 + u.2 + 1), u.2)
    else if j.1 = 2 then (u.1, u.2 - (u.1 + u.1))
    else (u.1, u.2 - (u.1 + u.1 + 1))) := by
  obtain ⟨i, _ | _⟩ := j
  · rfl
  · fin_cases i <;> simp [edgeAt, Margulis.generators, Margulis.shear, Margulis.shear', two_mul]

/-- Modulo 2, a sum over the edges at a vertex is a sum over its ports. -/
theorem sum_cut_margulis {m : ℕ} [NeZero m] (z : Fin 4 × ZMod m × ZMod m → ZMod 2) (u : ZMod m × ZMod m) :
    ∑ e ∈ (Margulis.graph m).cut {u}, z e = ∑ j, z (edgeAt u j) := by
  rw [Multigraph.cut, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  trans ∑ v, ((if v = (Margulis.generators m i).symm u then z (i, v) else 0) + if v = u then z (i, v) else 0)
  · refine sum_congr rfl fun v _ => ?_
    simp only [Margulis.graph, Multigraph.ofPerms, mem_singleton, Equiv.eq_symm_apply]
    split_ifs <;> simp_all [CharTwo.add_self_eq_zero]
  · simp [sum_add_distrib, edgeAt]

end LSLowerBound
