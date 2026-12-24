import LovaszSchrijver.Nodes
import LovaszSchrijver.Induction.Parameters
import LovaszSchrijver.Safe.Tseitin
import Shared.ProofSystems.Tseitin.Basic

/-!
# The lower bound for sequences of nodes (Theorem 3.5)

An expander has a pseudo-density of linear degree that hides every violation (`Safe/Tseitin`), and lifting turns such a
pseudo-density into a lower bound (`Induction/Submatrix`).
-/

namespace LSLowerBound
open ProofSystems

variable {V E : Type} [Fintype V] [Fintype E] {G : Multigraph V E} {d t : ℕ} {h : ℝ}

theorem Setting.degree_pos (setting : Setting G d h t) : 0 < d :=
  Nat.cast_pos.1 (setting.expansion_pos.trans_le setting.expansion_le)

/-- The paper's condition (3.1) on `K` and `L` makes the addresses long enough. -/
theorem Setting.of_blocks (pos : 0 < h) (le : h ≤ d) (regular : G.IsRegularOfDegree d) (expands : G.IsEdgeExpander h)
    (large : 10 ^ 8 * (d / h) ≤ Fintype.card V) {lgK lgL : ℕ} (blocks : 10 ^ 7 / (h / (3 * d)) ≤ lgK)
    (arrays : 10 ^ 8 * lgK ≤ lgL) : Setting G d h (lgK + 2 * lgL) := by
  refine ⟨pos, le, regular, expands, large, ?_⟩
  rw [div_div_eq_mul_div, mul_div_assoc, mul_div_assoc] at blocks
  replace arrays : (10 ^ 8 * lgK : ℝ) ≤ lgL := by exact_mod_cast arrays
  push_cast
  linarith [lgK.cast_nonneg (α := ℝ)]

theorem Setting.handshake (setting : Setting G d h t) : d * Fintype.card V = 2 * Fintype.card E := by
  simpa [setting.regular _, mul_comm] using G.sum_degrees_eq_twice_card_edges

/-- The degrees `k` and `r` are fractions of `h * #V`, and the numbers `a` and `j` of bits are multiples of `d / h`. -/
theorem Setting.exists_sizes (setting : Setting G d h t) : ∃ k r a j : ℕ,
    d ≤ k ∧ k ≤ Fintype.card E ∧ 4 ≤ Fintype.card E ∧ 4 * (2 * k + r : ℕ) ≤ h * Fintype.card V ∧ a + 4 * (j + 1) ≤ t ∧
      a * k ≤ 49999 * Fintype.card E ∧ 136 * 10 ^ 7 * Fintype.card E ≤ a * r ∧ 17 * 10 ^ 9 * Fintype.card E ≤ j * k := by
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 setting.degree_pos
  have handshake : (d * Fintype.card V : ℝ) = 2 * Fintype.card E := by exact_mod_cast setting.handshake
  obtain ⟨h0, hd, -, -, vertices, addresses⟩ := setting
  rw [← mul_div_assoc, div_le_iff₀' h0] at vertices
  have ratio : 1 ≤ d / h := (one_le_div h0).2 hd
  have edges : d / h * (h * Fintype.card V) = 2 * Fintype.card E := by rw [← handshake]; field_simp
  generalize d / h = ρ at *
  generalize h * Fintype.card V = X at *
  have many : X ≤ ρ * X := le_mul_of_one_le_left (by linarith) ratio
  have round (r : ℝ) (hr : 0 ≤ r) : ∃ n : ℕ, r ≤ n ∧ n ≤ r + 1 := ⟨⌈r⌉₊, Nat.le_ceil r, (Nat.ceil_lt_add_one hr).le⟩
  obtain ⟨k, hk, hk'⟩ := round (7 / 10 ^ 6 * X) (by linarith)
  obtain ⟨r, hr, hr'⟩ := round (1 / 5 * X) (by linarith)
  obtain ⟨a, ha, ha'⟩ := round (34 * 10 ^ 8 * ρ) (by linarith)
  obtain ⟨j, hj, hj'⟩ := round (122 * 10 ^ 13 * ρ) (by linarith)
  refine ⟨k, r, a, j, ?_, ?_, ?_, by push_cast; linarith, ?_, ?_, ?_, ?_⟩ <;> rw [← Nat.cast_le (α := ℝ)] <;> push_cast
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith [mul_le_mul (show (a : ℝ) ≤ 35 * 10 ^ 8 * ρ by linarith) (show (k : ℝ) ≤ 71 / 10 ^ 7 * X by linarith)
      k.cast_nonneg (by linarith)]
  · linarith [mul_le_mul ha hr (by linarith) a.cast_nonneg]
  · linarith [mul_le_mul hj hk (by linarith) j.cast_nonneg]

/-- **Theorem 3.5.** In a sequence of at most `4ⁿ` leaves, union nodes and conical nodes with at most `4ⁿ` summands, no node
fails everywhere. -/
theorem node_holds_somewhere (setting : Setting G d h t) (charge : V → ZMod 2) {nodes : List (Node (Row E t) (Column E t))}
    (derivation : Derivation (Node.Infers (Violates G charge) (4 ^ Fintype.card E)) nodes)
    (short : nodes.length ≤ 4 ^ Fintype.card E) : ∀ g ∈ nodes, ∃ x y, ¬g.Fails x y := by
  classical
  obtain ⟨k, r, a, j, hk, width, edges, degree, bits, sets, blocks, error⟩ := setting.exists_sizes
  obtain ⟨M, p⟩ := exists_parameters E (setting.degree_pos.trans_le hk) width edges sets blocks error
  have : NeZero (2 * 2 ^ j) := ⟨by positivity⟩
  obtain ⟨address⟩ : Nonempty (Fin (2 ^ a) × (Plane (Fin (2 * 2 ^ j)) × Plane (Fin (2 * 2 ^ j))) ↪ Address t) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact le_trans (le_of_eq (by ring)) (Nat.pow_le_pow_right two_pos bits)
  obtain ⟨P, hides⟩ := exists_pseudoDensity charge setting.expands setting.expansion_pos degree
    (pow_le_pow_right₀ one_le_two (setting.handshake ▸ Nat.le_mul_of_pos_left _ setting.degree_pos))
    (Nat.cast_le (α := ℝ).1 (by
      push_cast; linarith [setting.many_vertices, (one_le_div setting.expansion_pos).2 setting.expansion_le]))
  exact fun g => p.node_holds_somewhere address P (fun u => ⟨G.cut {u},
    (Tseitin.card_cut_singleton_le u).trans ((setting.regular u).trans_le hk), fun x y safe => not_not.2 (hides u _ safe)⟩)
    derivation short

end LSLowerBound
