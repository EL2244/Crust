import MinimumBisection.Graphs.Network
import MinimumBisection.Statements

/-!
# Uniform Sparsest Cut (Sections 4 and 8.2)

An assignment with imbalance `μ` saves of order `μ²` on the gadgets, and loses a fraction `μ² / 9` of the denominator. The
new edges add a fixed cost of `2 k²` per equation, which makes the loss outweigh the saving.
-/

noncomputable section

namespace MinimumBisection

open Complexity Constants Finset Node

/-! ## The arithmetic of the three cases

There are `N` equations, and the variables weigh `M` together, as does each anchor. The honest assignment costs at most
`c` per equation. -/

/-- A cut with sides of sizes `n₀` and `n₁` is denser than the honest cut by the factor `1 + 2⁻⁹³`. The honest cut has
at most `(2 k² + c) N` edges, and two sides of size at least `3 M / 2`. -/
def Denser (c N M n₀ n₁ edges : ℝ) : Prop :=
  (1 + 1 / 2 ^ 93) * ((2 * k ^ 2 + c) * N) * (n₀ * n₁) < edges * (3 * M / 2) ^ 2

section Arithmetic
variable {c N M n₀ n₁ edges : ℝ}

private theorem denser_of_crude (hc : c < 2 ^ 24) (hN : 0 < N) (proper : 0 < n₀ * n₁)
    (h : 2.6 * k ^ 2 * N * (n₀ * n₁) ≤ edges * (3 * M / 2) ^ 2) : Denser c N M n₀ n₁ edges := by
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ proper) h
  rw [k_eq]
  linarith [mul_lt_mul_of_pos_right hc hN]

/-- A clique is split. -/
theorem denser_of_split (hc : c < 2 ^ 24) (hN : 1 ≤ N) (proper : 0 < n₀ * n₁) (nonneg : 0 ≤ n₀ + n₁)
    (total : n₀ + n₁ ≤ 4 * M) (cut : 2 ^ 110 * N ≤ edges + 1) : Denser c N M n₀ n₁ edges := by
  have product : n₀ * n₁ ≤ 4 * M ^ 2 := by linarith [pow_le_pow_left₀ nonneg total 2, sq_nonneg (n₀ - n₁)]
  refine denser_of_crude hc (by linarith) proper ?_
  rw [k_eq]
  linarith [mul_le_mul_of_nonneg_left product (zero_le_one.trans hN), mul_le_mul_of_nonneg_right cut (sq_nonneg M),
    mul_le_mul_of_nonneg_right hN (sq_nonneg M), sq_nonneg M]

/-- The anchors are on side 0, and every vertex on side 1 accounts for `4 k² N / M` cut edges. -/
theorem denser_of_same_side (hc : c < 2 ^ 24) (hN : 0 < N) (hM : 0 ≤ M) (proper : 0 < n₀ * n₁) (nonneg : 0 ≤ n₁)
    (size : n₀ ≤ 3.1 * M) (cut : 4 * k ^ 2 * N * n₁ ≤ edges * M) : Denser c N M n₀ n₁ edges := by
  refine denser_of_crude hc hN proper ?_
  rw [k_eq] at cut ⊢
  linarith [mul_le_mul_of_nonneg_right size (mul_nonneg hN.le nonneg), mul_le_mul_of_nonneg_right cut hM,
    mul_nonneg hM (mul_nonneg hN.le nonneg)]

/-- The anchors are on different sides, the variables have imbalance `μ`, and `x₀` and `x₁` auxiliary vertices are on the
two sides. -/
theorem denser_of_anchored {μ x₀ x₁ : ℝ} (c0 : 0 ≤ c) (hc : c < 2 ^ 24) (hN : 0 < N) (hM : 0 < M) (hμ : |μ| ≤ 1)
    (h0 : 0 ≤ x₀) (h1 : 0 ≤ x₁) (light : x₀ + x₁ ≤ M / 2 ^ 98)
    (cut : N * (2 * k ^ 2 + c + g / 4 - k ^ 2 * μ ^ 2 / 8) ≤ edges) :
    Denser c N M ((3 + μ) * M / 2 + x₀) ((3 - μ) * M / 2 + x₁) edges := by
  obtain ⟨lower, upper⟩ := abs_le.1 hμ
  have product : ((3 + μ) * M / 2 + x₀) * ((3 - μ) * M / 2 + x₁) ≤ (1 - μ ^ 2 / 9 + 1 / 2 ^ 96) * (3 * M / 2) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right lower (mul_nonneg hM.le h0), mul_le_mul_of_nonneg_right upper (mul_nonneg hM.le h1),
      mul_le_mul_of_nonneg_right light hM.le, mul_le_mul_of_nonneg_right (by linarith : x₀ ≤ M) h1,
      mul_nonneg hM.le h0, sq_nonneg M]
  have outweighs : (1 + 1 / 2 ^ 93) * (2 * k ^ 2 + c) * (1 - μ ^ 2 / 9 + 1 / 2 ^ 96) <
      2 * k ^ 2 + c + g / 4 - k ^ 2 * μ ^ 2 / 8 := by
    rw [k_eq, g_eq]
    linarith [mul_nonneg c0 (sq_nonneg μ), sq_nonneg μ]
  refine (mul_le_mul_of_nonneg_left product (by positivity)).trans_lt ?_
  rw [← mul_assoc _ _ ((3 * M / 2) ^ 2)]
  exact mul_lt_mul_of_pos_right (by linarith [mul_lt_mul_of_pos_left outweighs hN]) (by positivity)

end Arithmetic

/-! ## The graph -/

variable {U J : Type} [Fintype U] [DecidableEq U] [Fintype J] (eqn : J → Σ n, Equation n U)

/-- The threshold `b'`, which bounds the sparsity of the honest cut. -/
def sparsityThreshold (B : ℕ) : ℚ :=
  (2 * k ^ 2 + honestCost eqn) * Fintype.card J / (3 * (Fintype.card U * B : ℕ) / 2) ^ 2

omit [DecidableEq U] in
theorem sparsityThreshold_cast (B : ℕ) : (sparsityThreshold eqn B : ℝ) =
    (2 * k ^ 2 + honestCost eqn) * Fintype.card J / (3 * (Fintype.card U * B) / 2) ^ 2 := by simp [sparsityThreshold]

theorem sparsity_cast {G : Graph} (S : G.Cut) : (S.sparsity : ℝ) = S.edges / (#S * #Sᶜ) := by simp [sparsity_eq]

/-- The equations encode the circuit, a variable weighs `2¹¹⁰ |E|`, and `2 k² |E|` new edges go to each anchor. -/
structure SparsestSetting [Nonempty J] (B D : ℕ) (satisfiable : Prop) : Prop where
  encodes : Encodes (g / 2) (law eqn) satisfiable
  weight : B = 2 ^ 110 * Fintype.card J
  newEdges : Fintype.card U * D = 2 * k ^ 2 * Fintype.card J

namespace SparsestSetting

variable {eqn} [Nonempty J] {B D : ℕ} {satisfiable : Prop} (h : SparsestSetting eqn B D satisfiable)
include h

omit [DecidableEq U] in
/-- How the parameters compare. -/
theorem sizes : 1 ≤ Fintype.card J ∧ k ≤ B ∧ D ≤ B ∧ B ≤ Fintype.card U * B ∧ 0 < B ∧
    2 ^ 98 * Fintype.card (Aux eqn) ≤ B ∧ 4 * k ^ 2 * Fintype.card J ≤ B := by
  have := h.encodes.nonempty
  have : 0 < Fintype.card J := Fintype.card_pos
  have anchors (n : ℕ) : n ≤ Fintype.card U * n := Nat.le_mul_of_pos_left n Fintype.card_pos
  have facts := And.intro (card_aux_le fun j => (h.encodes.arity_eqn j).2.2) (And.intro h.weight h.newEdges)
  have := anchors B
  have := anchors D
  rw [k] at facts ⊢
  omega

theorem fits : (network eqn B D 0).Fits :=
  have := h.encodes.nonempty
  network_fits (fun j => (h.encodes.arity_eqn j).2.2.trans h.sizes.2.1) h.sizes.2.2.1

omit [DecidableEq U] in
theorem weight_pos : (0 : ℝ) < Fintype.card U * B := by
  have := h.sizes
  exact_mod_cast (by omega : 0 < Fintype.card U * B)

omit [DecidableEq U] in
theorem threshold_pos : (0 : ℝ) < sparsityThreshold eqn B := by
  rw [sparsityThreshold_cast, k_eq]
  exact div_pos (mul_pos (by linarith [h.encodes.honestCost_nonneg]) (Nat.cast_pos.2 Fintype.card_pos))
    (pow_pos (by linarith [h.weight_pos]) 2)

/-- **Completeness.** -/
theorem exists_sparse_cut [Coded U] [Coded J] (sat : satisfiable) :
    ∃ S : (network eqn B D 0).toGraph.Cut, S.IsProper ∧ S.sparsity ≤ sparsityThreshold eqn B := by
  obtain ⟨A, balanced, cheap⟩ := h.encodes.exists_cheap sat
  obtain ⟨S, realizes⟩ := h.fits.exists_realizes (place eqn A)
  have pos : (0 : ℝ) < 3 * (Fintype.card U * B) / 2 := by linarith [h.weight_pos]
  have size (b : ZMod 2) : (3 * (Fintype.card U * B) / 2 : ℝ) ≤ (network eqn B D 0).size (place eqn A) b := by
    have half : Fintype.card U = 2 * #{u | place eqn A (var u) = b} := by
      rw [← card_zeros_add_card_ones A, two_mul]
      rcases F2.eq_zero_or_one b with rfl | rfl
      exacts [congrArg _ balanced.symm, congrArg (· + _) balanced]
    rw [div_le_iff₀ two_pos, (place_anchored A).size_eq]
    norm_cast
    rw [half, mul_assoc]
    omega
  have product : (3 * (Fintype.card U * B) / 2 : ℝ) ^ 2 ≤ (#S * #Sᶜ : ℕ) := by
    rw [realizes.card_mul, Nat.cast_mul, sq]
    exact mul_le_mul (size 0) (size 1) pos.le (Nat.cast_nonneg _)
  have edges : (S.edges : ℝ) ≤ (2 * k ^ 2 + honestCost eqn) * Fintype.card J := by
    rw [realizes.edges, cut_place, h.newEdges]
    push_cast
    linarith
  refine ⟨S, isProper_iff.2 (Nat.cast_pos.1 ((pow_pos pos 2).trans_le product)), ?_⟩
  rw [← Rat.cast_le (K := ℝ), sparsityThreshold_cast, sparsity_cast, ← Nat.cast_mul #S]
  exact div_le_div₀ ((Nat.cast_nonneg _).trans edges) edges (pow_pos pos 2) product

local notation "m" => Fintype.card U
local notation "N" => Fintype.card J
local notation "W" => network eqn B D 0

/-- With both anchors on one side, the new edges alone make the cut too dense. -/
theorem same_side {side : Node eqn → ZMod 2} (h0 : side (anchor 0) = 0) (h1 : side (anchor 1) = 0)
    (proper : 0 < (W).size side 0 * (W).size side 1) :
    Denser (honestCost eqn) N (m * B) ((W).size side 0) ((W).size side 1) ((W).cut side) := by
  have sizes := h.sizes
  have total := ((W).size_add_size side).trans sum_weight
  have size : (10 * (W).size side 0 : ℝ) ≤ 31 * (m * B) := by norm_cast; omega
  refine denser_of_same_side h.encodes.honestCost_lt (Nat.cast_pos.2 sizes.1) h.weight_pos.le (mod_cast proper)
    (Nat.cast_nonneg _) (by linarith) ?_
  norm_cast
  calc 4 * k ^ 2 * N * (W).size side 1
      = #{u | side (var u) = 1} * (2 * (m * D)) * B + #{x | side (aux x) = 1} * (4 * k ^ 2 * N) := by
        simp only [size_network, h0, h1, zero_ne_one, ite_false, h.newEdges]
        ring
    _ ≤ #{u | side (var u) = 1} * (2 * (m * D)) * B + #{x | side (aux x) = 1} * (m * B) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    _ = (#{u | side (var u) = 1} * (2 * D) + #{x | side (aux x) = 1}) * (m * B) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_cut_of_same_side (fun j => one_le_two.trans (h.encodes.arity_eqn j).2.1) h0 h1)

/-- With the anchors apart, the violated equations make the cut too dense. -/
theorem anchored (unsat : ¬satisfiable) {side : Node eqn → ZMod 2} (anchored : Anchored side) :
    Denser (honestCost eqn) N (m * B) ((W).size side 0) ((W).size side 1) ((W).cut side) := by
  have sizes := h.sizes
  have := h.encodes.nonempty
  have light : (2 ^ 98 * (#{x | side (aux x) = 0} + #{x | side (aux x) = 1}) : ℝ) ≤ m * B := by
    have := card_zeros_add_card_ones fun x => side (aux x)
    norm_cast
    omega
  have pays : (2 * k ^ 2 * N + totalCost eqn fun u => side (var u) : ℝ) ≤ (W).cut side :=
    mod_cast h.newEdges ▸ anchored.le_cut (B := B) (D := D) (s := 0)
  have denser := denser_of_anchored (edges := (W).cut side) h.encodes.honestCost_nonneg h.encodes.honestCost_lt
    (Nat.cast_pos.2 sizes.1) h.weight_pos (abs_mean_le fun u => side (var u))
    (Nat.cast_nonneg #{x | side (aux x) = 0}) (Nat.cast_nonneg #{x | side (aux x) = 1}) (by linarith)
    (by linarith [h.encodes.expensive unsat fun u => side (var u)])
  have size (b : ZMod 2) : ((W).size side b : ℝ) =
      (3 + bitSign b * mean fun u => side (var u)) * (m * B) / 2 + #{x | side (aux x) = b} := by
    rw [anchored.size_eq]
    push_cast
    rw [card_eq_of_mean (fun u => side (var u)) b]
    ring
  rwa [size, size, bitSign_zero, bitSign_one, one_mul, neg_one_mul, ← sub_eq_add_neg]

/-- **Soundness.** -/
theorem sparsity_large [Coded U] [Coded J] (unsat : ¬satisfiable) {S : (W).toGraph.Cut} (proper : S.IsProper) :
    (1 + 1 / 2 ^ 93) * sparsityThreshold eqn B < S.sparsity := by
  have sizes := h.sizes
  have := h.encodes.nonempty
  have pos : (0 : ℝ) < #S * #Sᶜ := mod_cast isProper_iff.1 proper
  suffices Denser (honestCost eqn) N (m * B) #S #Sᶜ S.edges by
    rify
    rwa [sparsityThreshold_cast, sparsity_cast, ← mul_div_assoc,
      div_lt_div_iff₀ (pow_pos (by linarith [h.weight_pos]) 2) pos]
  rcases h.fits.splits_or_realizes S (anchor 0) with ⟨c, two, split⟩ | ⟨side, h0, realizes⟩
  · have split := (le_weight zero_le_one c two).trans split
    have total := (((card_add_card_compl S).trans (Fintype.card_fin _)).trans (W).toGraph_n).trans sum_weight
    exact denser_of_split h.encodes.honestCost_lt (mod_cast sizes.1) pos (mod_cast Nat.zero_le _) (by norm_cast; omega)
      (mod_cast h.weight.ge.trans split)
  · have : Denser (honestCost eqn) N (m * B) ((W).size side 0) ((W).size side 1) ((W).cut side) := by
      rcases F2.eq_zero_or_one (side (anchor 1)) with h1 | h1
      exacts [h.same_side h0 h1 (realizes.card_mul ▸ isProper_iff.1 proper), h.anchored unsat ⟨h0, h1⟩]
    rwa [Denser, ← Nat.cast_mul #S, realizes.card_mul, realizes.edges, Nat.cast_mul]

end SparsestSetting

/-- **Theorem 1.2,** from Proposition 7.2. Each equation is repeated once for every variable, so that the new edges can be
shared out evenly. -/
theorem sparsestCutIsHard_of_hardEquations (hard : HardEquations (g / 2)) : SparsestCutIsHard := by
  obtain ⟨m, _, hm, ⟨N, eqn, time, eq⟩, encodes⟩ := hard
  simp only [eq] at encodes
  have := fun C => (encodes C).nonempty
  have vars := Listed.fin hm.ptime
  have equations := time.ptime
  have copies := equations.listed.prod vars
  let repeated C (j : Fin (N C + 1) × Fin (m C)) := eqn C j.1
  have hrepeated : PTime enc repeated := .lam copies (by unfold repeated; ptime)
  obtain ⟨B, hB, weight⟩ : ∃ B : _ → ℕ, PTime enc B ∧ ∀ C, B C = 2 ^ 110 * Fintype.card (Fin (N C + 1) × Fin (m C)) :=
    ⟨_, .mulNat (.const _) (.fintypeCard copies), fun _ => rfl⟩
  obtain ⟨D, hD, edges⟩ : ∃ D : _ → ℕ, PTime enc D ∧ ∀ C, D C = 2 * k ^ 2 * Fintype.card (Fin (N C + 1)) :=
    ⟨_, .mulNat (.const _) (.fintypeCard equations.listed), fun _ => rfl⟩
  have setting C : SparsestSetting (repeated C) (B C) (D C) (C ∈ CircuitSAT) :=
    ⟨law_fst (Ξ := Fin (m C)) (eqn C) ▸ encodes C, weight C, by rw [edges, Fintype.card_prod]; ring⟩
  refine ⟨fun C => (network (repeated C) (B C) (D C) 0).toGraph, fun C => sparsityThreshold (repeated C) (B C),
    (ptime_network vars hrepeated hB hD 0).polyTime, ?threshold,
    fun C => ⟨?vertices, mod_cast (setting C).threshold_pos, (setting C).exists_sparse_cut,
      fun unsat _ => (setting C).sparsity_large unsat⟩⟩
  case threshold =>
    have := btime_honestCost hrepeated
    polytime
  case vertices =>
    have := (setting C).sizes
    rw [WeightedGraph.toGraph_n, sum_weight]
    omega

end MinimumBisection
