import PlantedClique.Contiguity
import PlantedClique.Hardness.Estimator
import PlantedClique.Hardness.RareEvents
import PlantedClique.Signals

/-!
# Matrices with a clique in them

Each node `u` of a pattern has a set `K u` of clique points. The cells between two of these sets hold +1, and all other
cells are uniform. If the sets are a little smaller than `√m`, then a weak scrambled copy of these matrices is faint,
as the estimator requires. This is where Lemma 10.4 enters the proof of Theorem 10.9.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Complexity Filter Finset

variable {v m : ℕ} (H : Pattern v)

/-! ## The matrices -/

/-- A set of points for each node. -/
abbrev PointSets (v m : ℕ) : Type := Fin (v + 1) → Finset (Fin m)

/-- A cell of one of the matrices consists of an edge, and a point for each of its two ends. -/
abbrev Cell (m : ℕ) : Type := H.edges × (Bool → Fin m)

/-- The number 1 on the cells with both points in the sets `K`, and 0 on the others. -/
def cellsIn (K : PointSets v m) (q : H.Cell m) : ℝ := if ∀ d, q.2 d ∈ K (H.ends q.1 d) then 1 else 0

/-- A sign matrix for each edge, with +1 in the cells of the clique `K` and uniform signs elsewhere. -/
def matrices (K : PointSets v m) : Law (H.Cell m → Bool) := signs (H.cellsIn K)

theorem abs_cellsIn_le (K : PointSets v m) (q : H.Cell m) : |H.cellsIn K q| ≤ 1 := by
  unfold cellsIn
  split_ifs <;> simp

/-- Without a clique the matrices are uniform. -/
theorem matrices_empty : (H.matrices fun _ => (∅ : Finset (Fin m))) = unif _ := by
  rw [matrices, ← signs_zero]
  exact congrArg signs (funext fun q => by simp [cellsIn])

/-- The matrices of different edges are independent. -/
theorem ex_matrices_prod (K : PointSets v m) (φ : H.edges → ((Bool → Fin m) → Bool) → ℝ) :
    ((H.matrices K).ex fun z => ∏ e, φ e fun c => z (e, c)) = ∏ e, (signs fun c => H.cellsIn K (e, c)).ex (φ e) := by
  rw [matrices, signs, Law.pi_uncurry, Law.ex_map]
  exact Law.ex_pi_prod _ φ

/-! ## The cells as pairs of vertices -/

/-- The two vertices that a cell joins, if the points of each node are taken as one part of a graph. -/
def joins (q : H.Cell m) : Finset (Fin (v + 1) × Fin m) := {(q.1.1.1, q.2 false), (q.1.1.2, q.2 true)}

theorem card_joins (q : H.Cell m) : #(H.joins q) = 2 :=
  card_pair fun same => (H.increasing _ q.1.2).ne (congrArg Prod.fst same)

/-- Different cells join different pairs, because each edge lists its smaller node first. -/
theorem joins_injective : Function.Injective (H.joins (m := m)) := by
  rintro ⟨⟨⟨a, b⟩, mem⟩, c⟩ ⟨⟨⟨a', b'⟩, mem'⟩, c'⟩ same
  have ordered := H.increasing _ mem
  have ordered' := H.increasing _ mem'
  have inside := subset_of_eq same
  simp only [joins, insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at inside
  simp only [Prod.mk.injEq, Subtype.mk.injEq, funext_iff, Bool.forall_bool]
  grind

theorem forall_mem_joins (K : PointSets v m) (q : H.Cell m) :
    (∀ x ∈ H.joins q, x.2 ∈ K x.1) ↔ ∀ d, q.2 d ∈ K (H.ends q.1 d) := by
  simp [joins, ends]

/-! ## Scrambling -/

/-- After scrambling, only the sizes of the sets matter. -/
theorem scrambled_cellsIn_congr (θ : ℝ) {K K' : PointSets v m} (sizes : ∀ u, #(K u) = #(K' u)) :
    scrambled H.ends θ (H.cellsIn K) = scrambled H.ends θ (H.cellsIn K') := by
  -- Permutations `σ` take the one family of sets to the other, and the uniform relabeling absorbs them.
  choose σ moves using fun u => Equiv.Perm.exists_map_finset_eq _ _ (sizes u)
  simp only [scrambled, unif_prod, Law.bind_bind, Law.map_bind]
  conv_rhs => rw [← law_mul_left σ, law_bind]
  simp [scramble, cellsIn, ← moves]

/-- Scrambling a partitioned instance of bias `θ` gives a scrambled copy of the matrices, weakened by `θ`. -/
theorem partitioned_bind_scrambled {θ : ℝ} (hθ : |θ| ≤ 1) (K : PointSets v m) :
    ((partitioned H.joins θ K).bind fun z => scrambled H.ends 1 fun q => sgn (z q))
      = scrambled H.ends θ (H.cellsIn K) := by
  rw [partitioned, planted_eq, signs_bind_scrambled _ abs_one.le fun q => by split_ifs <;> simp [hθ]]
  simp only [scrambled, scramble, cellsIn, forall_mem_joins, mul_ite, one_mul, mul_zero, mul_one, mul_comm θ, ite_mul,
    zero_mul]

/-- Scrambling keeps uniform signs uniform. -/
theorem unif_bind_scrambled :
    ((unif (H.Cell m → Bool)).bind fun z => scrambled H.ends 1 fun q => sgn (z q)) = unif _ := by
  simpa [partitioned, planted, scrambled, signs_zero]
    using H.partitioned_bind_scrambled (m := m) (θ := 0) (by simp) fun _ => ∅

/-- Every partitioned instance with the same sizes can be scrambled into the same law. So by Lemma 10.4 that law is
contiguous. -/
theorem contiguous_scrambled (assumption : PlantedCliqueAssumption) {δ : ℝ} (hδ : 0 < δ) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m / Real.logb 2 m ^ 2) →
      Contiguous ((m : ℝ) ^ (v + 6)) (m ^ C) (scrambled H.ends ((m : ℝ) ^ (-δ)) (H.cellsIn K)) := by
  have estimates : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ (-δ) ≤ 1 ∧ 4 * m ^ C + 2 ≤ m ^ (C + 1) ∧
    1 / (m : ℝ) ^ (C + 1) ≤ 1 / (m ^ C : ℕ) := by growth
  filter_upwards [rare_events assumption (Fin (v + 1)) one_le_two hδ (C + 1), estimates] with m rare ⟨weak, size, error⟩
  intro K sparse f test nonneg
  set θ := (m : ℝ) ^ (-δ)
  have bias : |θ| ≤ θ := (abs_of_nonneg (by positivity)).le
  -- The lemma is applied to the test `g`, which scrambles its input and then runs `f`.
  let g (z : H.Cell m → Bool) : ℝ := (scrambled H.ends 1 fun q => sgn (z q)).ex f
  have small : Tossable (4 * m ^ C + 2) g := .mix _ fun ω => by
    simpa only [scramble, one_mul] using tossable_ex_signs test _ _
  have onNoise : (unif _).ex g = (unif _).ex f := by rw [← Law.ex_bind, H.unif_bind_scrambled]
  have onPlanted (S : PointSets v m) (sizes : ∀ u, #(S u) = #(K u)) :
      (scrambled H.ends θ (H.cellsIn K)).ex f ≤ (partitioned H.joins θ S).ex g := by
    rw [← Law.ex_bind, H.partitioned_bind_scrambled (bias.trans weak), H.scrambled_cellsIn_congr θ sizes]
  have bound := rare _ H.joins H.joins_injective H.card_joins _ sparse θ bias g (small.mono size)
    (fun _ => Law.ex_nonneg _ _ nonneg) _ onPlanted
  rw [onNoise, Fintype.card_fin] at bound
  exact bound.trans (add_le_add le_rfl error)

/-- That law is even faint, because it is obtained by weakening the one with `δ / 2` in place of `δ`. -/
theorem faint_scrambled (assumption : PlantedCliqueAssumption) {δ : ℝ} (hδ : 0 < δ) (C : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ K : PointSets v m, (∀ u, #(K u) ≤ √m / Real.logb 2 m ^ 2) →
      Faint (m ^ C) (scrambled H.ends ((m : ℝ) ^ (-δ)) (H.cellsIn K)) := by
  obtain ⟨C', weakened⟩ := faint_of_contiguous (v + 6) C
  have estimates : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (m : ℝ) ^ (-(δ / 2)) ≤ 1 ∧ (m : ℝ) ^ (-(δ / 2)) ≤ 1 / Real.log m := by
    growth
  filter_upwards [weakened, H.contiguous_scrambled assumption (half_pos hδ) C', estimates]
    with m weakened contiguous ⟨pos, le_one, weak⟩ K sparse
  set θ := (m : ℝ) ^ (-(δ / 2))
  have bias : |θ| ≤ θ := (abs_of_nonneg (by positivity)).le
  have square : θ * θ = (m : ℝ) ^ (-δ) := by rw [← Real.rpow_add (Nat.cast_pos.2 pos), ← neg_add, add_halves]
  rw [← square, ← weaken_scrambled H.ends (bias.trans le_one) (bias.trans le_one) (H.abs_cellsIn_le K)]
  exact weakened _ _ θ (contiguous K sparse) (bias.trans weak)

end PlantedClique.Pattern
