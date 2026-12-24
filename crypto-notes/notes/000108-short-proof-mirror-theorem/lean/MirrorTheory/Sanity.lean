import MirrorTheory.Systems.Rigid
import MirrorTheory.RandomSets.Symmetry
import Shared.Probability.Birthday
import Shared.Cryptography.Ideal.Basic
/-!
# Tests of the definitions

The definitions mean what their comments say, and the hypotheses of the theorems can be met. At the end come two small examples
from the paper, which show that its variants cannot be as clean as the mirror theorem itself. No proof elsewhere uses this file.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory.Sanity
variable {G V E : Type}

/-! ## Systems -/

/-- Two equations between the same unknowns form a cycle. -/
theorem repeated_equation_not_acyclic (S : System G V E) {i j : E} (ne : i ≠ j) (same : S.ends i = S.ends j) : ¬S.IsAcyclic :=
  fun h => ne ((Multigraph.isAcyclic_iff.1 h).1.2 same)

variable [Group G]

/-- Non-degeneracy is necessary: without it, no solution has distinct entries. -/
theorem degenerate_no_solution (S : System G V E) (h : ¬S.NonDegenerate) : S.distinctSolutions = 0 :=
  have : IsEmpty {P : V → G // S.IsSolution P ∧ P.Injective} :=
    ⟨fun ⟨P, solves, distinct⟩ => h fun _ _ ne same => ne (distinct (same P solves))⟩
  Nat.card_of_isEmpty

/-- The number `(N)ₚ / Nᵉ` is indeed the mean of `distinctSolutions` over uniform constants. -/
theorem average_is_mean [Fintype G] [Fintype V] [Fintype E] (S : System G V E) :
    S.average = (unif (E → G)).ex fun c => ({ S with const := c } : System G V E).distinctSolutions := by
  classical
  have solves (P : V → G) (c : E → G) :
      ({ S with const := c } : System G V E).IsSolution P ↔ c = fun i => (P (S.head i))⁻¹ * P (S.tail i) := by
    rw [funext_iff]
    exact forall_congr' fun i => eq_comm.trans eq_inv_mul_iff_mul_eq.symm
  have count (T : System G V E) : T.distinctSolutions = #{P ∈ ({P | P.Injective} : Finset (V → G)) | T.IsSolution P} := by
    rw [System.distinctSolutions, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (by ext; simp [and_comm])
  have tuples := pr_unif_injective (ι := V) (α := G)
  rw [pr_unif, Fintype.card_fun, Nat.cast_pow, div_left_inj' (pow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero))] at tuples
  simp only [count]
  rw [Law.ex_card_filter]
  simp only [solves, pr_unif_eq]
  rw [sum_const, nsmul_eq_mul, tuples, Fintype.card_fun, Nat.cast_pow, mul_one_div, System.average]

/-- The system of the introduction: `q` equations `P (q + i) = P i * y i` in `2 q` unknowns. -/
def rodSystem {q : ℕ} (y : Fin q → G) : System G (Fin (q + q)) (Fin q) := ⟨⟨Fin.natAdd q, Fin.castAdd q⟩, y⟩

/-- It meets the hypotheses of the mirror theorem if no constant is the identity and `q ≤ N / 64`. Its largest component has two
unknowns, and different rods can carry the non-equations of Corollary 6.4. -/
theorem rods_meet_hypotheses [Nontrivial G] {q : ℕ} {y : Fin q → G} (hy : ∀ i, y i ≠ 1) :
    (rodSystem y).IsAcyclic ∧ (rodSystem y).NonDegenerate ∧ ∑ A ∈ (rodSystem y).nontrivialComponents, #A ^ 3 = 8 * q ∧
      (0 < q → (rodSystem y).maxSize = 2) ∧
      ∀ i j, i ≠ j → (rodSystem y).component (Fin.castAdd q i) ≠ (rodSystem y).component (Fin.castAdd q j) := by
  obtain ⟨X, first, second⟩ : ∃ X : Glued G (Fin (q + q)) (Fin q),
      (∀ i, X.part (Fin.castAdd q i) = i ∧ X.offset (Fin.castAdd q i) = 1) ∧
        ∀ i, X.part (Fin.natAdd q i) = i ∧ X.offset (Fin.natAdd q i) = y i :=
    ⟨⟨Fin.addCases id id, Fin.addCases (fun _ => 1) y⟩, by simp [-Fin.natAdd_eq_addNat]⟩
  have connected (a : Fin (q + q)) : (rodSystem y).toSimpleGraph.Reachable a (Fin.castAdd q (X.part a)) := by
    cases a using Fin.addCases with
    | left i => rw [(first i).1]
    | right i => rw [(second i).1]; exact (rodSystem y).reachable_tail_head i
  have h : X.Describes (rodSystem y) :=
    .of_edges (Fin.castAdd q) (fun i => (first i).1) (fun i => (second i).1.trans (first i).1.symm) connected fun i => by
      simp only [System.Holds, rodSystem, first, second, one_mul]
  have size (j : Fin q) : #(X.points j) = 2 := by
    simp only [Glued.points, card_filter, Fin.sum_univ_add, first, second, sum_ite_eq', mem_univ, ite_true]
  refine ⟨h.isAcyclic_iff.2 (by simp), h.nonDegenerate_iff.2 fun a b => ?_, by simp [h.sum_nontrivialComponents, size, mul_comm],
    fun pos => le_antisymm (Finset.sup_le fun A hA => ?_) ((size ⟨0, pos⟩).ge.trans (h.card_le_maxSize _)), fun i j ne same => ?_⟩
  · cases a using Fin.addCases <;> cases b using Fin.addCases <;> simp only [first, second] <;> grind
  · obtain ⟨j, rfl⟩ := h.mem_components.1 hA
    exact (size j).le
  · rw [h.component_eq, h.component_eq, (first i).1, (first j).1] at same
    exact ne (h.points_injective same)

open scoped Pointwise in
/-- The hypotheses of Corollary 5.6 are met, with `w = 2`, by the sets `{0, 1, 3}` and `{0, 7, 20}` in the integers modulo 300.
Their cubes are too large for the mirror theorem. -/
theorem small_intersections_beyond_cubes :
    ∃ (S : System (Multiplicative (ZMod 300)) (Fin 6) (Fin 4)) (P : Fin 6 → Multiplicative (ZMod 300)),
      S.IsAcyclic ∧ S.NonDegenerate ∧ S.IsSolution P ∧
      (∀ A ∈ S.nontrivialComponents, ∀ B ∈ S.nontrivialComponents, A ≠ B → ∀ g : Multiplicative (ZMod 300),
        #(g • A.image P ∩ B.image P) ≤ 2) ∧
      (∀ A ∈ S.nontrivialComponents, ∀ g ≠ 1, #{x ∈ A ×ˢ A | (P x.1)⁻¹ * P x.2 = g} ≤ 2) ∧
      8 * (2 * ∑ A ∈ S.nontrivialComponents, #A ^ 2) ≤ 300 ∧ 300 < 8 * ∑ A ∈ S.nontrivialComponents, #A ^ 3 := by
  let X : Glued (Multiplicative (ZMod 300)) (Fin 6) (Fin 2) := ⟨![0, 0, 0, 1, 1, 1], fun a => .ofAdd (![0, 1, 3, 0, 7, 20] a)⟩
  let S : System (Multiplicative (ZMod 300)) (Fin 6) (Fin 4) :=
    ⟨⟨![1, 2, 4, 5], ![0, 0, 3, 3]⟩, fun i => .ofAdd (![1, 3, 7, 20] i)⟩
  have solution : S.IsSolution X.offset := by unfold System.IsSolution System.Holds; decide
  have h : X.Describes S := .of_edges ![0, 3] (by decide) (by decide) (fun a => by
    fin_cases a
    exacts [.refl _, S.reachable_tail_head 0, S.reachable_tail_head 1, .refl _, S.reachable_tail_head 2,
      S.reachable_tail_head 3]) solution
  have : Nontrivial (Multiplicative (ZMod 300)) := ⟨1, .ofAdd 1, by decide⟩
  have sets {A} (hA : A ∈ S.nontrivialComponents) : ∃ j, X.points j = A := h.mem_components.1 (mem_filter.1 hA).1
  refine ⟨S, X.offset, h.isAcyclic_iff.2 (by simp), h.nonDegenerate_iff.2 (by unfold Glued.NonDegenerate; decide), solution,
    fun A hA B hB => ?_, fun A hA => ?_, ?_, ?_⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (sets hA) (sets hB)
    clear hA hB; revert i j; decide +kernel
  · obtain ⟨i, rfl⟩ := sets hA
    clear hA; revert i; decide +kernel
  all_goals rw [h.sum_nontrivialComponents]; decide

/-! ## Random sets -/

variable [Fintype G] [DecidableEq G]

/-- The hypotheses of Theorem 3.1 are met by `q ≤ N / 64` random translates of `{1, y}`. -/
theorem random_sets_meet_hypotheses {y : G} (hy : y ≠ 1) {q : ℕ} (few : 64 * q ≤ card G) :
    ∃ R : RandomSets G Unit, R.Hypotheses G ∧ R.k = q ∧ R.s ≤ 1 / 8 := by
  let R : RandomSets G Unit :=
    { orbit _ := (), N := card G, k := q, k' := q, w _ := 2, count j _ := if j = 0 then 0 else 2,
      μ j := if j = 0 then .pure ∅ else law fun g : G => {g, g * y} }
  have rod {j : ℕ} (hj : 1 ≤ j) : R.μ j = law fun g : G => {g, g * y} := ite_eq_right (by omega)
  have size (j : ℕ) : R.n j = if j = 0 then 0 else 2 := Fintype.sum_unique _
  have card_eq (j : ℕ) : ∀ B ∈ (R.μ j).support, #B = if j = 0 then 0 else 2 := by cases j <;> simp [R, hy]
  have whole (c : Unit) : R.orbitSize c = card G := congrArg Finset.card (filter_true_of_mem fun _ _ => rfl)
  have N_pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨R, ?_, rfl, ?_⟩
  · exact {
      orbit_eq_iff x x' := ⟨fun _ => ⟨x' * x⁻¹, inv_mul_cancel_right _ _⟩, fun _ => rfl⟩
      N_pos := Fintype.card_pos
      N_le c := (whole c).ge
      fixed := ⟨∅, rfl⟩
      invariant j hj h := by
        rw [rod (mem_Icc.1 hj).1, law_map]
        exact (law_congr fun g => by simp [smul_finset_insert, mul_assoc]).trans (law_comp (law_mul_left h) fun g => {g, g * y})
      count_eq j _ B hB c := (congrArg Finset.card (filter_true_of_mem fun _ _ => rfl)).trans (card_eq j B hB)
      room c := by rw [whole, sum_range_succ']; simp [R]; omega
      k_le := le_rfl
      large j hj := ⟨by grind, le_rfl⟩
      single j hj := by simp [R] at hj
      n_sorted i _ j hj := by grind
      w_sorted _ _ _ _ := le_rfl
      intersection i _ j _ S hS B _ := by
        have : #(S ∩ B) ≤ 2 := (card_le_card inter_subset_left).trans (by rw [card_eq i S hS]; split_ifs <;> omega)
        exact (Nat.cast_le.2 this).trans_eq Nat.cast_ofNat
      codegree i hi x x' _ := by
        rw [rod (mem_Icc.1 hi).1, pr_law]
        refine (Law.pr_le_add _ (F := (· = x)) (G := (· = x')) (by grind)).trans_eq ?_
        rw [pr_unif_eq, pr_unif_eq, ← add_div, one_add_one_eq_two] }
  · have : (64 * q : ℝ) ≤ card G := by exact_mod_cast few
    rw [RandomSets.s, div_le_iff₀ N_pos, sum_range_succ']
    simp only [size]
    norm_num [R]
    linarith

/-- So the lemmas of Section 4 apply to a greedy process with `q` steps. -/
theorem greedy_process_exists {y : G} (hy : y ≠ 1) {q : ℕ} (few : 64 * q ≤ card G) : ∃ P : Greedy G, P.k = q :=
  let ⟨_, h, steps, small⟩ := random_sets_meet_hypotheses hy few
  ⟨h.greedy small, steps⟩

/-! ## Distinguishers -/

open Cryptography in
/-- A permutation by itself fails the test of Theorem 6.2. Two queries have the advantage `1 / N`, which exceeds
`161 · 2² / N²` for `N > 644`. -/
theorem permutation_fails_test {x y : G} (ne : x ≠ y) :
    ∃ D : QueryAlg (Fin 1 × G) G Bool, (∀ i, D.CostsAtMost (fun q => if q.1 = i then 1 else 0) 2) ∧
      D.advantage (law fun (π : Fin 1 → Equiv.Perm G) q => π q.1 q.2) (randomOracle (Fin 1 × G) G) = 1 / card G := by
  refine ⟨.ask (0, x) fun r => .ask (0, y) fun r' => .ret (decide (r = r')), fun i => by simp [Subsingleton.elim i 0], ?_⟩
  have real : ((unif (Fin 1 → Equiv.Perm G)).pr fun π => π 0 x = π 0 y) = 0 :=
    Law.pr_eq_zero _ fun π h => ne ((π 0).injective h)
  have ideal : ((unif (Fin 1 × G → G)).pr fun O => O (0, x) = O (0, y)) = 1 / card G := by
    have inputs : Function.Injective (![(0, x), (0, y)] : Fin 2 → Fin 1 × G) := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [ne, ne.symm]
    have each (r : G) := pr_fun_forall_eq inputs fun _ => r
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.card_fin] at each
    rw [Law.pr_eq_sum_fiber _ _ fun O => O (0, x),
      sum_congr rfl fun r _ => (Law.pr_congr _ fun O => by grind).trans (each r)]
    have : (card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  simp only [QueryAlg.advantage, pr_law, QueryAlg.run_ask, QueryAlg.run_ret, decide_eq_true_eq, real, ideal, zero_sub, abs_neg]
  exact abs_of_nonneg (by positivity)

/-! ## The limits of the variants -/

/-- Corollary 3.2 needs `|F| = O(√N)`: with more forbidden values, its bound fails for the one equation `P 0 = P 1 * y`. -/
theorem too_many_forbidden_values {F : Finset G} {y : G} (apart : Disjoint F (F.image (· * y))) (many : card G < #F * (#F + 1)) :
    Nat.card {P : Fin 2 → G // P 0 = P 1 * y ∧ P.Injective ∧ ∀ a, P a ∉ F} < (card G - #F).descFactorial 2 / (card G : ℝ) := by
  have room := card_add_card_compl (F ∪ F.image (· * y))
  rw [card_union_of_disjoint apart, card_image_of_injective _ (mul_left_injective y)] at room
  have count : Nat.card {P : Fin 2 → G // P 0 = P 1 * y ∧ P.Injective ∧ ∀ a, P a ∉ F} ≤ #(F ∪ F.image (· * y))ᶜ := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_le_card_of_injOn (· 0) (fun P hP => ?_) fun P hP Q hQ (same : P 0 = Q 0) => ?_
    · obtain ⟨eq, -, allowed⟩ := (mem_filter.1 hP).2
      refine mem_compl.2 (notMem_union.2 ⟨allowed 0, fun h => ?_⟩)
      obtain ⟨x, hx, e⟩ := mem_image.1 h
      exact allowed 1 (mul_right_cancel (e.trans eq) ▸ hx)
    · exact funext (Fin.forall_fin_two.2
        ⟨same, mul_right_cancel ((mem_filter.1 hP).2.1.symm.trans (same.trans (mem_filter.1 hQ).2.1))⟩)
  refine (Nat.cast_le.2 count).trans_lt ?_
  rw [lt_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos), Nat.cast_descFactorial_two, Nat.cast_sub (card_le_univ F)]
  have many : (card G : ℝ) < #F * (#F + 1) := by exact_mod_cast many
  rw [← room] at many ⊢
  push_cast at many ⊢
  linarith

/-- Corollary 6.1 needs a factor below one: the equations `P i = Q i * y i`, with two different constants and with `P` and `Q` in
different classes, have fewer than `(N)₂² / N²` solutions. A solution is determined by `Q`. -/
theorem two_permutations_fall_short {y₁ y₂ : G} (ne : y₁ ≠ y₂) :
    #{Q : G × G | Q.1 ≠ Q.2 ∧ Q.1 * y₁ ≠ Q.2 * y₂} < ((card G).descFactorial 2 : ℝ) ^ 2 / card G ^ 2 := by
  have count : #{Q : G × G | Q.1 ≠ Q.2 ∧ Q.1 * y₁ ≠ Q.2 * y₂} = #((univ : Finset G) ×ˢ ({1, y₁ * y₂⁻¹} : Finset G)ᶜ) := by
    refine (card_equiv (Equiv.prodShear (.refl G) Equiv.mulLeft) fun Q => ?_).symm
    simp [Equiv.prodShear, mul_assoc, eq_mul_inv_iff_mul_eq, eq_comm (a := y₁)]
  have room := card_add_card_compl ({1, y₁ * y₂⁻¹} : Finset G)
  rw [card_pair fun h => ne (mul_inv_eq_one.1 h.symm)] at room
  have : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  rw [count, card_product, card_univ, Nat.cast_descFactorial_two, ← div_pow, mul_div_cancel_left₀ _ this.ne', ← room]
  push_cast
  linarith

end MirrorTheory.Sanity
