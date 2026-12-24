import TriangleKeys.Cost.Graphs
import TriangleKeys.Cost.Solving
import TriangleKeys.Layouts.Sizes
import TriangleKeys.Reduction

/-!
# Cliques as the problem of a layout (Section 8.1)

Copy the vertex set of a graph into each class, and pad with isolated vertices. If every pair of classes lies in some table,
then the solutions are the cliques with one vertex in each class.
-/

noncomputable section
namespace TriangleKeys
open Filter Finset Function
set_option synthInstance.maxSize 1024

variable {P : Pattern} {n k : ℕ}

/-- Every two classes have a table in common. -/
def Pattern.IsComplete (P : Pattern) : Prop := ∀ p p', ∃ f, p ∈ P.A f ∧ p' ∈ P.A f

/-- A clique is the image of a complete graph. -/
theorem hasClique_iff {G : SimpleGraph (Fin n)} : HasClique k n G ↔ Nonempty ((⊤ : SimpleGraph (Fin k)) →g G) :=
  not_forall_not.symm.trans <| (G.not_cliqueFree_iff_top_isContained k).trans
    ⟨.map (·.toHom), .map fun v => ⟨v, v.injective_of_top_hom⟩⟩

open Classical in
/-- A lookup in the adjacency matrix, which is padded with zeros. -/
def Joined (G : SimpleGraph (Fin n)) (i j : ℕ) : Prop := padded (padded (fun u v => if G.Adj u v then (1 : F2) else 0) i) j = 1

theorem joined_iff (G : SimpleGraph (Fin n)) (u v : Fin n) : Joined G u v ↔ G.Adj u v := by
  rw [Joined, ← rank_fin u, ← rank_fin v, padded_rank, padded_rank]
  simp

open Classical in
/-- An entry is 1 when its vertices belong to the graph and are pairwise adjacent. -/
def Layout.ofGraph (Λ : Layout P) (G : SimpleGraph (Fin n)) : Λ.Input F2 := fun _ v =>
  if ∀ p, rank (v p) < n ∧ ∀ p', p ≠ p' → Joined G (rank (v p)) (rank (v p')) then 1 else 0

theorem Layout.hasSolution_ofGraph (Λ : Layout P) (complete : P.IsComplete) (room : ∀ p, n ≤ Nat.card (Λ.Vertex p))
    (G : SimpleGraph (Fin n)) : Λ.HasSolution (Λ.ofGraph G) ↔ HasClique P.k n G := by
  simp only [hasClique_iff, HasSolution, ofGraph, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  constructor
  · rintro ⟨v, solution⟩
    refine ⟨fun p => ⟨rank (v p), let ⟨f, mem⟩ := P.covers p; (solution f ⟨p, mem⟩).1⟩, fun {p p'} ne => ?_⟩
    obtain ⟨f, mem, mem'⟩ := complete p p'
    exact (joined_iff ..).1 ((solution f ⟨p, mem⟩).2 ⟨p', mem'⟩ (by simpa using ne))
  · rintro ⟨v⟩
    refine ⟨fun p => enumerate _ ((v p).castLE (room p)), fun f p => ⟨by simp, fun p' ne => ?_⟩⟩
    simpa [joined_iff] using v.map_adj (v := p) (w := p') (Subtype.val_injective.ne ne)

/-- There is room for `n` vertices in `n ^ b` blocks of `n ^ (1 - b)`. -/
theorem le_card_vertices {blockBits positionBits : ℕ} {b : ℝ} (blocks : (n : ℝ) ^ b ≤ 2 ^ blockBits)
    (positions : (n : ℝ) ^ (1 - b) ≤ 2 ^ positionBits) : n ≤ Nat.card (Str blockBits × Str positionBits) := by
  rcases n.eq_zero_or_pos with rfl | pos
  · exact Nat.zero_le _
  have both := mul_le_mul blocks positions (by positivity) (by positivity)
  rw [← Real.rpow_add (Nat.cast_pos.2 pos), add_sub_cancel, Real.rpow_one] at both
  exact Nat.cast_le (α := ℝ).1 (by simpa using both)

variable {m : Model} {sizes : Sizes} {Λ : ℕ → Layout P} {q ν γ σ τ τ' : ℝ}

/-- Writing the input costs `Õ(QB)`, so the problem of the layout is as hard as detecting a clique. -/
theorem Needs.layout [Dimensions Λ q ν] (hard : Needs m sizes τ (HasClique P.k)) (complete : P.IsComplete)
    (room : ∀ n p, n ≤ Nat.card ((Λ n).Vertex p)) (cheap : max 2 (q + ν) ≤ τ') (lt : τ' < τ) :
    Needs m sizes τ' fun n => (Λ n).HasSolution := by
  intro A cost
  obtain ⟨reading, writing⟩ := max_le_iff.1 cheap
  have solver : Samples m τ' A := cost.hasExponent.implemented.samples
  have detector := (HasExponent.of_local (m := m) (a := τ') (f := fun n (G : SimpleGraph (Fin n)) => (Λ n).ofGraph G)).bind
    (Sized.mono inferInstance (by exponents)) solver.input solver.output cost.hasExponent
  refine (hard _ (detector.hasCost lt)).mp (.of_forall fun n => mt fun solves G => ?_)
  rw [← propext ((Λ n).hasSolution_ofGraph complete (room n) G)]
  exact solves _

/-- Corollary 8.10, when the hypothesis is about cliques. -/
theorem HasExponents.withstands_of_cliques (h : HasExponents m Λ q ν γ) (complete : P.IsComplete)
    (room : ∀ n p, n ≤ Nat.card ((Λ n).Vertex p)) (hard : Needs m sizes τ (HasClique P.k)) (above : max 2 (max γ (q + ν)) < τ)
    (cheap : q + σ < τ) : Withstands m sizes (fun n => (Λ n).protocol) σ := by
  have := h.dimensions
  obtain ⟨τ', above, lt⟩ := _root_.exists_between (max_lt above cheap)
  simp only [max_lt_iff] at above
  obtain ⟨⟨reading, masking, writing⟩, cheap⟩ := above
  exact h.withstands (max_lt masking writing) (hard.layout complete room (max_le reading.le writing.le) lt) (by linarith)

end TriangleKeys
