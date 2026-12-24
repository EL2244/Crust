import PlantedClique.Security.Readouts
import PlantedClique.Signs.LinearMap
import PlantedClique.Hardness.RareEvents
import Shared.LinearAlgebra.Binomial

/-!
# From a planted hypergraph to signs whose means are a short readout (Step 1 in the proof of Lemma 11.5)

We take a hypergraph with `j + 1` parts, and arrange some of its signs in an array. A row is a choice of one vertex in
each of the first `j` parts, and a column is a choice of `q` vertices in the last. The sums of the rows are then noise
plus a multiple of the indicator of the hidden tuples, and Lemma 13.7 applies a linear map to them.

A larger `q` makes that lemma as accurate as we like. It adds no part, so it does not add to the cost of Lemma 10.4.
-/

noncomputable section

namespace PlantedClique

open CliqueToHypergraph Filter Finset Function Matrix

variable {n j q : ℕ}

/-! ## The array -/

/-- The set of vertices that belongs to a row and a column. -/
def hyperedge (x : (Fin j → Fin n) × Subsets n q) : Finset (Option (Fin j) × Fin n) :=
  (univ.image fun l => (some l, x.1 l)) ∪ x.2.1.image (none, ·)

theorem hyperedge_injective : Injective (hyperedge (n := n) (j := j) (q := q)) := fun x y same =>
  Prod.ext (funext fun l => by simpa [hyperedge] using congrArg ((some l, y.1 l) ∈ ·) same)
    (Subtype.ext (Finset.ext fun w => by simpa [hyperedge] using congrArg ((none, w) ∈ ·) same))

theorem card_hyperedge (x : (Fin j → Fin n) × Subsets n q) : #(hyperedge x) = j + q := by
  rw [hyperedge, card_union_of_disjoint (by simp [disjoint_left]),
    card_image_of_injective _ fun _ _ same => Option.some.inj (congrArg Prod.fst same),
    card_image_of_injective _ (Prod.mk_right_injective _), card_fin, Set.powersetCard.card_eq]

theorem card_columns_inside (T : Finset (Fin n)) : #{r : Subsets n q | r.1 ⊆ T} = (#T).choose q := by
  rw [← card_powersetCard, ← card_map (.subtype _)]
  exact congrArg card (by ext; simp [and_comm])

/-- The error of Lemma 13.7, if there are `B` rows and outputs together, and `R` columns. -/
def arrayError (ν : ℝ) (B R : ℕ) : ℝ := 1000 * (B : ℝ) ^ 2 / √R + B * Real.exp (-(ν ^ 2 / 100))

/-- Lemma 13.7, for an array whose signs have the mean `θ` in the rows `T` and the columns `W`, and 0 elsewhere. The
normalized sums of these rows have the mean `γ`, so we scale the matrix up by ν / γ. -/
theorem applyLinear_rectangle {I J R : Type} [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J]
    [Nonempty R] {A : Matrix I J ℝ} {ν θ γ : ℝ} {B : ℕ} (hν : 2 ≤ ν) (hθ : 0 ≤ θ ∧ θ ≤ 1) (hγ : 0 < γ ∧ γ ≤ 1)
    (short : A.opNorm ≤ γ / ν) (few : Fintype.card I + Fintype.card J ≤ B) (T : Finset J) (W : R → Prop)
    [DecidablePred W] (strength : #{r | W r} * θ = γ * √(Fintype.card R)) (small : ∀ i, |∑ x ∈ T, A i x| ≤ 1 / 4) :
    Close (arrayError ν B (Fintype.card R))
      ((signs fun x : J × R => if x.1 ∈ T ∧ W x.2 then θ else 0).bind (applyLinear ν ((ν / γ) • A)))
      (signs fun i => ∑ x ∈ T, A i x) := by
  have root : 0 < √(Fintype.card R) := by positivity
  have ν_pos : 0 < ν := by linarith
  have γ_pos := hγ.1
  -- The means `μ` of the signs, and the means `u` of the normalized sums of the rows.
  let μ (x : J × R) := if x.1 ∈ T ∧ W x.2 then θ else 0
  let u (x : J) := if x ∈ T then γ else 0
  have row (x : J) : ∑ r, μ (x, r) = u x * √(Fintype.card R) := by
    by_cases mem : x ∈ T <;> simp [μ, u, mem, ← sum_filter, strength]
  have nonneg (x : J × R) : |μ x| = μ x := abs_of_nonneg (ite_nonneg hθ.1 le_rfl)
  have le_one (x : J × R) : |μ x| ≤ 1 := (nonneg x).trans_le (ite_le_one hθ.2 zero_le_one)
  have light (x : J) : ∑ r, |μ (x, r)| ≤ √(Fintype.card R) := by
    simpa only [nonneg, row] using mul_le_of_le_one_left root.le (ite_le_one hγ.2 zero_le_one)
  -- The scaled matrix is still a contraction, and it takes `u` to ν times the means that we want.
  have contraction : ((ν / γ) • A).opNorm ≤ 1 := by
    grw [opNorm_real_smul, abs_of_pos (by positivity), short]
    exact le_of_eq (by field_simp)
  have means (i : I) : (((ν / γ) • A) *ᵥ u) i = ν * ∑ x ∈ T, A i x := by
    have scaled (x : J) : ν / γ * A i x * γ = ν * A i x := by field_simp
    simp [u, mulVec, dotProduct, mul_sum, scaled]
  have unclipped (i : I) : |(((ν / γ) • A) *ᵥ u) i| ≤ ν / 4 := by
    grw [means, abs_mul, abs_of_pos ν_pos, small i, mul_one_div]
  simpa only [arrayError, means, mul_div_cancel_left₀ _ ν_pos.ne'] using
    applyLinear_close contraction hν few le_one light (fun x => by rw [row, mul_div_cancel_right₀ _ root.ne']) unclipped

namespace Params

variable (L : Params)

/-- The array of a partitioned instance with the hidden sets `S`. A sign has the mean `θ` if all its vertices are
hidden. -/
def plantedBox (j q : ℕ) (θ : ℝ) (S : L.HiddenSets) : Law ((Fin j → Fin L.n) × Subsets L.n q → Bool) :=
  signs fun x => if x.1 ∈ L.box j S ∧ x.2.1 ⊆ (S j).1 then θ else 0

/-- Lemma 10.4, for these arrays. An efficient test that rarely accepts uniform signs also rarely accepts some
instance. -/
theorem rare_events_box (assumption : PlantedCliqueAssumption) (j : ℕ) (hq : 1 ≤ q) (C : ℕ) :
    ∀ᶠ L in large, ∀ θ : ℝ, |θ| ≤ 1 / L.n → ∀ f, Tossable (L.n ^ C) f → (∀ y, 0 ≤ f y) →
      ∃ S, (L.plantedBox j q θ S).ex f ≤ L.n ^ (j + 6) * √((unif _).ex f) + 1 / L.n ^ C := by
  filter_upwards [eventually_n (rare_events assumption (Option (Fin j)) (P := j + q) (by omega) one_pos C)]
    with L rare θ weak f test nonneg
  -- Take the hidden sets on which the test does worst.
  obtain ⟨S, worst⟩ := Finite.exists_min fun S : Option (Fin j) → Subsets L.n L.s₀ =>
    (partitioned hyperedge θ fun a => (S a).1).ex f
  let sets : L.HiddenSets := fun l => S (if h : l < j then some ⟨l, h⟩ else none)
  have same : L.plantedBox j q θ sets = partitioned hyperedge θ fun a => (S a).1 := by
    rw [plantedBox, partitioned, planted_eq]
    simp only [hyperedge, forall_mem_union, forall_mem_image]
    simp [sets, box, subset_iff]
  refine ⟨sets, ?_⟩
  simpa [same] using rare _ hyperedge hyperedge_injective card_hyperedge (fun _ => L.s₀) (fun _ => L.s₀_le) θ
    (by rwa [Real.rpow_neg_one, ← one_div]) f test nonneg _ fun S' sizes => worst fun a => ⟨S' a, sizes a⟩

/-! ## The bias and the number of columns -/

/-- The columns inside a hidden set are nearly as many as the square root of the number of all columns. -/
theorem sqrt_columns_le (pos : 0 < q) (few : q ≤ L.ν) : √(L.n.choose q) ≤ L.s₀.choose q * (L.ν ^ 2) ^ q :=
  calc _ ≤ √((L.n : ℝ) ^ q) := by grw [Nat.choose_le_pow, Nat.cast_pow]
    _ ≤ (L.s₀ * L.ν) ^ q := L.sqrt_n_pow_le q
    _ = (L.s₀ / L.ν) ^ q * (L.ν ^ 2) ^ q := by rw [← mul_pow]; exact congrArg (· ^ q) (by field_simp)
    _ ≤ (L.s₀ / q) ^ q * (L.ν ^ 2) ^ q := by gcongr
    _ ≤ _ := by gcongr; exact Nat.div_pow_le_choose (few.trans L.ν_le_s₀)

/-- So a bias `θ ≤ 1 / n` gives the sums of the hidden rows a mean `γ` that is large enough for the matrix of a readout
of norm `1 / n²`. -/
theorem exists_bias (j : ℕ) (pos : 0 < q) : ∀ᶠ L in large, ∃ θ γ : ℝ, (0 ≤ θ ∧ θ ≤ 1 / L.n) ∧ (0 < γ ∧ γ ≤ 1) ∧
    L.s₀.choose q * θ = γ * √(L.n.choose q) ∧ 1 / L.n ^ 2 * L.ν ^ (2 * j) = γ / L.ν := by
  filter_upwards [eventually_le_ν q, eventually_ν_pow_le (2 * j + 1 + 2 * q)] with L few polylog
  have inside : (0 : ℝ) < L.s₀.choose q := Nat.cast_pos.2 (Nat.choose_pos (few.trans L.ν_le_s₀))
  -- The last condition determines γ, and the one before it θ, which is larger by only a polylogarithmic factor.
  obtain ⟨γ, γ_pos, hγ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ = L.ν ^ (2 * j + 1) / L.n ^ 2 := ⟨_, by positivity, rfl⟩
  have weak : γ * (L.ν ^ 2) ^ q ≤ 1 / L.n := by
    rw [hγ, div_mul_eq_mul_div, ← pow_mul, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
    exact_mod_cast Nat.mul_le_mul_right _ polylog
  refine ⟨γ * (√(L.n.choose q) / L.s₀.choose q), γ, ⟨by positivity, ?_⟩, ⟨γ_pos, ?_⟩, by field_simp, ?_⟩
  · grw [L.sqrt_columns_le pos few, mul_div_cancel_left₀ _ inside.ne', weak]
  · grw [← L.one_div_n_le_one, ← weak, ← L.one_le_ν]
    simp
  · rw [hγ, pow_succ _ (2 * j)]
    field_simp

/-- With enough columns, the error of Lemma 13.7 is below any given power of `n`. -/
theorem exists_enough_columns (j D : ℕ) :
    ∃ q > D + j, ∀ᶠ L in large, arrayError L.ν (L.n ^ D + L.n ^ j) (L.n.choose q) ≤ 1 / (L.n : ℝ) ^ D := by
  -- There are at most n ^ E rows and outputs. For q = 6 E, the root of the number of columns is at least n ^ (3 E) / c.
  obtain ⟨E, hE⟩ := exists_gt (D + j)
  have powers (c : ℝ) (pos : 0 < c) : ∀ᶠ n : ℕ in atTop, 3 * E * 2 ≤ n ∧ ((n ^ D + n ^ j : ℕ) : ℝ) ≤ n ^ E ∧
      1000 * ((n : ℝ) ^ E) ^ 2 / (n ^ (3 * E) / c) + n ^ E * (1 / n ^ (2 * E)) ≤ 1 / (n : ℝ) ^ D := by growth
  have := hE.pos
  let c := ((3 * E * 2 : ℕ) : ℝ) ^ (3 * E)
  refine ⟨3 * E * 2, by omega, ?_⟩
  filter_upwards [eventually_n (powers c (by positivity)), eventually_tiny_le (2 * E)]
    with L ⟨fits, rows, powers⟩ negligible
  have many : (L.n : ℝ) ^ (3 * E) / c ≤ √(L.n.choose (3 * E * 2)) :=
    Real.le_sqrt_of_sq_le (by rw [← div_pow, ← pow_mul]; exact Nat.div_pow_le_choose fits)
  grw [arrayError, rows, ← many, le_of_abs_le L.abs_exp_le_tiny, negligible, powers]

/-! ## The circuit -/

/-- The random circuit `Φ` turns uniform signs into uniform signs. If `g` is a short readout, it also turns the array of
an instance into signs with the means `g S`, provided that these are at most 1/4. Both hold up to the distance `ε`. -/
structure Produces {I : Type} [Fintype I] (θ ε : ℝ) (size : ℕ)
    (Φ : ((Fin j → Fin L.n) × Subsets L.n q → Bool) → Law (I → Bool)) (g : L.HiddenSets → I → ℝ) : Prop where
  circuit : RandomCirc size Φ
  null : Close ε ((unif _).bind Φ) (unif _)
  planted : L.Readout j (1 / L.n ^ 2) g → ∀ S, (∀ i, |g S i| ≤ 1 / 4) →
    Close ε ((L.plantedBox j q θ S).bind Φ) (signs (g S))

/-- Every short readout can be produced by a circuit of polynomial size, with any inverse polynomial error. -/
theorem exists_reduction (j D : ℕ) : ∃ q ≥ 1, ∃ c : ℕ, ∀ᶠ L in large, ∃ θ : ℝ, |θ| ≤ 1 / L.n ∧
    ∀ (I : Type) [Fintype I], Fintype.card I ≤ L.n ^ D → ∀ g : L.HiddenSets → I → ℝ,
      ∃ Φ, L.Produces (j := j) (q := q) θ (1 / L.n ^ D) (L.n ^ c) Φ g := by
  classical
  obtain ⟨c, polynomial⟩ := randomCirc_applyLinear
  obtain ⟨q, hq, accurate⟩ := exists_enough_columns j D
  refine ⟨q, by omega, q * c, ?_⟩
  filter_upwards [accurate, exists_bias j (q := q) (by omega), eventually_le_ν q]
    with L accurate ⟨θ, γ, ⟨nonneg, weak⟩, hγ, strength, enough⟩ fits
  have columns : Fintype.card (Subsets L.n q) = L.n.choose q := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]
  have : Nonempty (Subsets L.n q) := Fintype.card_pos_iff.1 (columns ▸ Nat.choose_pos (fits.trans L.ν_le_n))
  refine ⟨θ, by rwa [abs_of_nonneg nonneg], fun I _ few g => ?_⟩
  obtain long | ⟨A, short, reads⟩ := (em (L.Readout j (1 / L.n ^ 2) g)).symm
  · -- If `g` is not a short readout, it is enough to output uniform signs.
    exact ⟨fun _ => unif _, (RandomCirc.const _).mono (Nat.zero_le _), .of_eq (by simp) (by positivity), long.elim⟩
  -- Otherwise apply its matrix. There are at most n ^ q rows, columns and outputs.
  let Φ := applyLinear (R := Subsets L.n q) L.ν ((L.ν / γ) • A)
  have circuit : RandomCirc (L.n ^ (q * c)) Φ := by
    have power {e : ℕ} (le : e ≤ q) := Nat.pow_le_pow_right L.n_pos le
    exact pow_mul L.n q c ▸ polynomial _ _ _ _ (L.two_le_n.trans (Nat.le_self_pow (by omega) _))
      (few.trans (power (by omega))) (by simpa using power (by omega)) (columns ▸ Nat.choose_le_pow _ _) _ _
  -- If the bias is in the rows `T` and in the columns inside `W`, we get the image of the indicator of `T`.
  have rectangle (T : Finset (Fin j → Fin L.n)) (W : Subsets L.n L.s₀) (small : ∀ i, |∑ x ∈ T, A i x| ≤ 1 / 4) :
      Close (1 / L.n ^ D) ((signs fun x : _ × Subsets L.n q => if x.1 ∈ T ∧ x.2.1 ⊆ W.1 then θ else 0).bind Φ)
        (signs fun i => ∑ x ∈ T, A i x) :=
    (applyLinear_rectangle (by linarith [L.ν_large]) ⟨nonneg, weak.trans L.one_div_n_le_one⟩ hγ (short.trans_eq enough)
      (B := L.n ^ D + L.n ^ j) (by simpa using few) T (fun r : Subsets L.n q => r.1 ⊆ W.1)
      (by rwa [card_columns_inside, Set.powersetCard.card_eq, columns]) small).mono (columns ▸ accurate)
  refine ⟨Φ, circuit, ?_, fun _ S small => ?_⟩
  · -- Uniform signs have no such rows.
    simpa [signs_zero] using rectangle ∅ (Classical.arbitrary _) (by simp)
  · simp only [funext (reads S)] at small ⊢
    exact rectangle (L.box j S) (S j) small

end Params

end PlantedClique
