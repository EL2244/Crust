import MatchingSDP.Graphs.Numbering
import MatchingSDP.Graphs.Splitting
import MatchingSDP.LogSpace

/-!
# The graphs `Γₙ`

Take the largest expander for which there is room, replace its nodes by gadgets of `size` vertices, and split these
vertices into paths. The result has `n` vertices and degree at most three, it is computable in logarithmic space, and
its slack matrix contains that of the gadget graph.
-/

noncomputable section

namespace MatchingSDP

open LogSpace
open scoped Classical

variable (size : ℕ)

/-- The number of vertices that one node of the expander turns into. The gadget graph has degree at most `9 * size`. -/
def verticesPerNode : ℕ := size * (2 * (9 * size) + 1)

/-- The largest `q` for which `n` vertices leave room for `2q²` nodes. -/
def modulus (n : ℕ) : ℕ := (n / (2 * verticesPerNode size)).sqrt

theorem modulus_fits (n : ℕ) : 2 * (modulus size n * modulus size n) * verticesPerNode size ≤ n := by
  have : modulus size n * modulus size n * (2 * verticesPerNode size) ≤ n := Nat.mul_le_of_le_div _ _ _ (Nat.sqrt_le _)
  linarith

variable [NeZero size]

theorem verticesPerNode_pos : 0 < verticesPerNode size := Nat.mul_pos (NeZero.pos size) (Nat.succ_pos _)

/-- For large `n`, the nodes take up at least a quarter of the vertices. -/
theorem modulus_large {n : ℕ} (large : 8 * verticesPerNode size ≤ n) :
    2 ≤ modulus size n ∧ n ≤ 2 * (modulus size n * modulus size n) * (4 * verticesPerNode size) := by
  have pos := Nat.mul_pos Nat.two_pos (verticesPerNode_pos size)
  have two : 2 ≤ modulus size n := Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le pos).2 (by omega))
  have : n < 2 * modulus size n * (2 * modulus size n) * (2 * verticesPerNode size) :=
    (Nat.div_lt_iff_lt_mul pos).1 (Nat.sqrt_lt.1 (show modulus size n < _ by omega))
  exact ⟨two, by linarith⟩

/-- The graph `Γₙ` of Theorem 5.3 and Proposition 6.2. -/
def hardGraph (n : ℕ) : SimpleGraph (Fin n) :=
  let q := modulus size n
  initial (Splitting.graph (Numbering.graph size q) (2 * (q * q) * size) (9 * size)) n

theorem hardGraph_computableInLogSpace : ComputableInLogSpace (hardGraph size) := by
  refine computableInLogSpace_of_testable _ fun hn hx hy => ?_
  have adjacent := @Numbering.testable_adj size _
  simp only [Splitting.graph, Splitting.port, SimpleGraph.fromRel_adj]
  unfold modulus
  loops

theorem Numbering.degree_le (q : ℕ) (x) : (initial (graph size q) (2 * (q * q) * size)).degree x ≤ 9 * size := by
  have : NeZero q := ⟨by rintro rfl; simpa using x.2⟩
  refine le_trans ?_ (gadgetGraph_degree_le (expander_regular q) (vertex size q x))
  exact SimpleGraph.Copy.degree_le (G := initial (graph size q) _) (H := gadgetGraph (expander q) size)
    ⟨⟨_, id⟩, (vertex_bijective size q).1⟩ x

theorem hardGraph_degree_le (n : ℕ) (x : Fin n) : (hardGraph size n).degree x ≤ 3 :=
  Splitting.degree_le_three (Numbering.degree_le size _) x

/-- A lower bound for the gadget graph is one for `Γₙ`. -/
theorem hardGraph_psdRankAtLeast {n : ℕ} [NeZero (modulus size n)] (even : Even n) {ε s : ℝ}
    (h : PsdRankAtLeast (slackMatrix (gadgetGraph (expander (modulus size n)) size) ε) s) :
    PsdRankAtLeast (slackMatrix (hardGraph size n) ε) s :=
  Splitting.psdRankAtLeast (h.comap (.ofBijective _ (Numbering.vertex_bijective size _))) (Numbering.degree_le size _)
    (NeZero.pos _) ((even_two_mul _).mul_right _) even ((mul_assoc ..).trans_le (modulus_fits size n))

end MatchingSDP
