import Mathlib

/-!
# The column graph

The column graph of an AES-like cipher has the `m` input columns and the `m` output columns as its vertices. Each word
position is an edge, which joins the two columns that contain it. The proof for the sparse cipher uses only three
properties of this graph, and they are defined here.

Running the cipher backwards exchanges the two kinds of columns. All three properties survive that exchange.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Finset

/-- An `a`-regular bipartite multigraph with `m` vertices on each side, whose edges are the positions `Pos`. -/
structure ColumnGraph (Pos : Type) [Fintype Pos] (m a : ℕ) where
  /-- The input column of a position. -/
  input : Pos → Fin m
  /-- The output column of a position. Output column `c` is the one that receives the words of input column `c`. -/
  output : Pos → Fin m
  card_input : ∀ c, #{i | input i = c} = a
  card_output : ∀ c, #{i | output i = c} = a

namespace ColumnGraph

variable {Pos : Type} [Fintype Pos] {m a : ℕ} (H : ColumnGraph Pos m a)

/-- The column graph of the inverse cipher. -/
@[simps] def reverse : ColumnGraph Pos m a := ⟨H.output, H.input, H.card_output, H.card_input⟩

@[simp] theorem reverse_reverse : H.reverse.reverse = H := rfl

theorem card_input_mem (A : Finset (Fin m)) : #{i | H.input i ∈ A} = a * #A := by
  rw [card_eq_sum_card_fiberwise (f := H.input) (t := A) (by simp [Set.MapsTo]), mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => Eq.trans (congrArg card ?_) (H.card_input c)
  ext i
  simp +contextual [hc]

include H in
/-- There are `k = a m` positions. -/
theorem card_pos : Fintype.card Pos = a * m := by simpa using H.card_input_mem univ

theorem card_fst_eq (c : Fin m) : #{i : Fin m × Fin a | i.1 = c} = a := by
  rw [show ({i | i.1 = c} : Finset (Fin m × Fin a)) = {c} ×ˢ univ by ext ⟨i, j⟩; simp [eq_comm]]
  simp

/-- The column graph of the word permutation `ϖ`, which moves the word in position `i` to position `ϖ i`. -/
@[simps] def ofPerm (ϖ : Equiv.Perm (Fin m × Fin a)) : ColumnGraph (Fin m × Fin a) m a where
  input i := i.1
  output i := (ϖ.symm i).1
  card_input := card_fst_eq
  card_output c := Eq.trans (card_equiv ϖ.symm (by simp)) (card_fst_eq c)

/-! ## The three properties -/

/-- **(Local-sparsity).** Every set of `v ≤ m / Γ` vertices spans at most `6 v / 5` edges. -/
def LocalSparsity (Γ : ℕ) : Prop :=
  ∀ A B : Finset (Fin m), Γ * (#A + #B) ≤ m → 5 * #{i | H.input i ∈ A ∧ H.output i ∈ B} ≤ 6 * (#A + #B)

/-- The set `A` has between `m / D` and `m - m / D` of the `m` columns. -/
def Middling (D : ℕ) (A : Finset (Fin m)) : Prop := m ≤ D * #A ∧ m ≤ D * #Aᶜ

/-- **(Edge-expansion).** A set of vertices with a middling number of input columns, or of output columns, has at least
`m / κ` boundary edges. -/
def EdgeExpansion (D κ : ℕ) : Prop :=
  ∀ A B : Finset (Fin m), Middling D A ∨ Middling D B → m ≤ κ * #{i | ¬(H.input i ∈ A ↔ H.output i ∈ B)}

/-- **(Multiscale-sparsity).** Read each position as an arc from its output column to its input column. For `h ≥ 1`,
every set `W` of at most `m / Δ₀ ^ h` columns spans at most `(1 + 1 / (16 h)) |W| + 1` arcs. -/
def MultiscaleSparsity (Δ₀ : ℕ) : Prop :=
  ∀ h ≥ 1, ∀ W : Finset (Fin m), Δ₀ ^ h * #W ≤ m →
    16 * h * #{i | H.input i ∈ W ∧ H.output i ∈ W} ≤ (16 * h + 1) * #W + 16 * h

variable {H} {Γ D D' κ Δ₀ : ℕ}

theorem LocalSparsity.reverse (h : H.LocalSparsity Γ) : H.reverse.LocalSparsity Γ := fun A B small => by
  simpa [and_comm, add_comm] using h B A (by rwa [add_comm])

theorem EdgeExpansion.reverse (h : H.EdgeExpansion D κ) : H.reverse.EdgeExpansion D κ := fun A B mid => by
  simpa [iff_comm] using h B A mid.symm

theorem MultiscaleSparsity.reverse (h : H.MultiscaleSparsity Δ₀) : H.reverse.MultiscaleSparsity Δ₀ :=
  fun j hj W small => by simpa [and_comm] using h j hj W small

theorem Middling.mono {A : Finset (Fin m)} (h : Middling D A) (le : D ≤ D') : Middling D' A :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

theorem EdgeExpansion.mono (h : H.EdgeExpansion D' κ) (le : D ≤ D') : H.EdgeExpansion D κ :=
  fun A B mid => h A B (mid.imp (·.mono le) (·.mono le))

end ColumnGraph

end OptimalRounds.Sparse
