import PlantedClique.Hardness.HardPattern.Matrices

/-!
# The mean count of all patterns measures the clique (Step 2 of Theorem 10.9)

Take a matrix for every pair of nodes, and average the signed counts of all patterns. The tuples inside the clique
contribute the same to every count, and the noise in different counts is nearly uncorrelated. There are
`2 ^ (v choose 2)` patterns, so the variance falls by that factor.

For the proof we write the mean count as a sum of terms `Θ_i`, one for each tuple `i` of points, and find out which
pairs of terms are correlated.
-/

noncomputable section

namespace PlantedClique.Pattern

open CliqueToHypergraph Finset

variable {v m : ℕ}

/-! ## A random pattern -/

/-- The pattern that has all edges. -/
def complete (v : ℕ) : Pattern v := ⟨⊤, .top⟩

theorem mem_complete {e : Fin (v + 1) × Fin (v + 1)} : e ∈ (complete v).edges ↔ e.1 < e.2 :=
  (mem_edges _).trans (and_iff_left_of_imp ne_of_lt)

/-- The edges of a pattern are among those of the complete one. -/
def toComplete (H : Pattern v) (e : H.edges) : (complete v).edges := ⟨e, mem_complete.2 (H.increasing _ e.2)⟩

theorem toComplete_injective (H : Pattern v) : Function.Injective H.toComplete :=
  fun _ _ same => Subtype.ext (Subtype.mk.inj same)

/-- So the matrices of a pattern are among those of the complete one. -/
theorem matrices_map_toComplete (H : Pattern v) (K : PointSets v m) :
    (((complete v).matrices K).map fun z q => z (H.toComplete q.1, q.2)) = H.matrices K :=
  signs_map_comp _ (H.toComplete_injective.prodMap Function.injective_id)

/-- The pattern that has the edges at node 0, and the other pairs that the coins `b` choose. -/
def ofCoins (b : (complete v).edges → Bool) : Pattern v := ofEdges (image Subtype.val {e | b e})

/-- A product over its edges, as a product over all pairs. -/
private theorem prod_ofCoins (b : (complete v).edges → Bool) (φ : (complete v).edges → ℝ) :
    ∏ e, φ ((ofCoins b).toComplete e) = ∏ e, if e.1.1 = 0 ∨ b e then φ e else 1 := by
  have edge (e : (complete v).edges) : e.1 ∈ (ofCoins b).edges ↔ e.1.1 = 0 ∨ b e := by
    obtain ⟨⟨u, w⟩, mem⟩ := e
    have ordered : u < w := mem_complete.1 mem
    rw [(ofCoins b).mem_edges]
    simp [ofCoins, ofEdges, mem_complete, ordered, ordered.ne, ordered.not_gt, Fin.ne_zero_of_lt ordered]
  refine Fintype.prod_of_injective _ (ofCoins b).toComplete_injective _ _ (fun e absent => ?_) fun e => ?_
  · exact ite_eq_right fun chosen => absent ⟨⟨e, (edge e).2 chosen⟩, rfl⟩
  · exact (ite_eq_left ((edge _).1 e.2)).symm

/-- The number of pairs that a pattern is free to have or not. -/
private theorem card_free (v : ℕ) : #{e : (complete v).edges | e.1.1 ≠ 0} = v.choose 2 := by
  let others : Finset (Fin (v + 1)) := {0}ᶜ
  calc _ = #{e ∈ others ×ˢ others | e.1 < e.2} := by
        refine card_nbij Subtype.val (fun e => ?_) Subtype.val_injective.injOn fun e => ?_
        · simp +contextual [others, mem_complete.1 e.2, Fin.ne_zero_of_lt (mem_complete.1 e.2)]
        · simp +contextual [others, mem_complete]
    _ = v.choose 2 := by simp [card_product_filter_lt, others, card_compl]

/-- The mean of the signed counts of all patterns: each pair of nodes other than 0 is an edge with probability 1/2. -/
def meanCount (z : (complete v).Cell m → Bool) : ℝ :=
  (unif _).ex fun b => signedSum (ofCoins b).ends fun q => z ((ofCoins b).toComplete q.1, q.2)

/-- The part `h*` of every signed count that comes from the tuples inside the clique. -/
def plantedCount (K : PointSets v m) : ℝ := (∏ u, (#(K u) : ℝ)) / √((m : ℝ) ^ (v + 1))

/-- A clique with at least `c √m` points at each node contributes at least `c ^ (v + 1)`. -/
theorem le_plantedCount (pos : 0 < m) {c : ℝ} (hc : 0 ≤ c) {K : PointSets v m} (large : ∀ u, c * √m ≤ #(K u)) :
    c ^ (v + 1) ≤ plantedCount K := by
  rw [plantedCount, le_div_iff₀ (by positivity), Real.sqrt_pow m.cast_nonneg, ← mul_pow, ← Fin.prod_const]
  gcongr with u
  exact large u

/-! ## The terms of the mean count -/

/-- The factor of a sign `s` on the pair `e`, averaged over whether that pair is an edge. -/
private def factor (e : (complete v).edges) (s : Bool) : ℝ := if e.1.1 = 0 then sgn s else (1 + sgn s) / 2

/-- The cell that the tuple `i` selects on the pair `e`. -/
private abbrev cellOf (i : Fin (v + 1) → Fin m) (e : (complete v).edges) : Bool → Fin m :=
  fun d => i ((complete v).ends e d)

/-- The term `Θ_i` of the mean count. -/
private def term (i : Fin (v + 1) → Fin m) (z : (complete v).Cell m → Bool) : ℝ := ∏ e, factor e (z (e, cellOf i e))

/-- The edges are chosen independently, so the mean over the patterns can be taken factor by factor. -/
private theorem meanCount_eq (z : (complete v).Cell m → Bool) :
    meanCount z = (∑ i, term i z) / √((m : ℝ) ^ (v + 1)) := by
  simp only [meanCount, signedSum, placementSum, Law.ex_div_const, Law.ex_sum, Fintype.card_fin]
  refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
  calc _ = (unif ((complete v).edges → Bool)).ex fun b => ∏ e, if e.1.1 = 0 ∨ b e then sgn (z (e, cellOf i e)) else 1 :=
        Law.ex_congr _ fun b => prod_ofCoins b fun e => sgn (z (e, cellOf i e))
    _ = ∏ e, (unif Bool).ex fun b => if e.1.1 = 0 ∨ b then sgn (z (e, cellOf i e)) else 1 :=
        ex_unif_prod fun e (b : Bool) => if e.1.1 = 0 ∨ b then sgn (z (e, cellOf i e)) else 1
    _ = term i z := prod_congr rfl fun e _ => by by_cases star : e.1.1 = 0 <;> simp [factor, star, ex_unif_bool]

/-! ## The means of the terms and of their products -/

variable (K : PointSets v m) {i i' : Fin (v + 1) → Fin m}

/-- A planted cell holds +1, and any other is uniform. -/
private theorem ex_cell (i : Fin (v + 1) → Fin m) (e : (complete v).edges) (φ : Bool → ℝ) :
    (randomSign ((complete v).cellsIn K (e, cellOf i e))).ex φ
      = if i e.1.1 ∈ K e.1.1 ∧ i e.1.2 ∈ K e.1.2 then φ true else (φ false + φ true) / 2 := by
  split_ifs with inside <;> simp [cellsIn, cellOf, ends, inside, randomSign_one, randomSign_zero, ex_unif_bool]

/-- The mean of the factor that the term `i` has on the pair `e`. -/
private def factorMean (i : Fin (v + 1) → Fin m) (e : Fin (v + 1) × Fin (v + 1)) : ℝ :=
  if i e.1 ∈ K e.1 ∧ i e.2 ∈ K e.2 then 1 else if e.1 = 0 then 0 else 1 / 2

/-- The mean of its square. -/
private def factorMeanSq (i : Fin (v + 1) → Fin m) (e : Fin (v + 1) × Fin (v + 1)) : ℝ :=
  if i e.1 ∈ K e.1 ∧ i e.2 ∈ K e.2 ∨ e.1 = 0 then 1 else 1 / 2

/-- The mean of the product of the factors of two terms on one pair. They are either the same or independent. -/
private def overlap (i i' : Fin (v + 1) → Fin m) (e : Fin (v + 1) × Fin (v + 1)) : ℝ :=
  if i e.1 = i' e.1 ∧ i e.2 = i' e.2 then factorMeanSq K i e else factorMean K i e * factorMean K i' e

/-- The mean of a term is a product over the pairs. -/
private theorem ex_term (i : Fin (v + 1) → Fin m) :
    ((complete v).matrices K).ex (term i) = ∏ e : (complete v).edges, factorMean K i e := by
  refine ((complete v).ex_matrices_prod K fun e y => factor e (y (cellOf i e))).trans (prod_congr rfl fun e _ => ?_)
  rw [signs, Law.ex_pi_apply (fun _ => randomSign _) (cellOf i e) (factor e), ex_cell]
  by_cases star : e.1.1 = 0 <;> simp [factor, factorMean, star]

/-- So is the mean of a product of two terms. -/
private theorem ex_term_mul (i i' : Fin (v + 1) → Fin m) :
    (((complete v).matrices K).ex fun z => term i z * term i' z) = ∏ e : (complete v).edges, overlap K i i' e := by
  simp only [term, ← prod_mul_distrib]
  refine ((complete v).ex_matrices_prod K fun e y => factor e (y (cellOf i e)) * factor e (y (cellOf i' e))).trans <|
    prod_congr rfl fun e _ => ?_
  have cells : (i e.1.1 = i' e.1.1 ∧ i e.1.2 = i' e.1.2) ↔ cellOf i e = cellOf i' e := by
    simp [funext_iff, cellOf, ends]
  rw [overlap, if_congr cells rfl rfl, signs]
  by_cases same : cellOf i e = cellOf i' e
  · rw [ite_eq_left same, ← same, Law.ex_pi_apply (fun _ => randomSign _) (cellOf i e) fun s => factor e s * factor e s,
      ex_cell]
    by_cases star : e.1.1 = 0 <;> simp [factor, factorMeanSq, star]
  · have independent := Law.ex_pi_prod_finset (fun c => randomSign ((complete v).cellsIn K (e, c)))
      {cellOf i e, cellOf i' e} fun _ => factor e
    simp only [prod_pair same, ex_cell] at independent
    rw [ite_eq_right same, independent]
    by_cases star : e.1.1 = 0 <;> simp [factor, factorMean, star]

/-! ## Which terms are correlated -/

/-- Two points of the node `u` are *tied* if they are equal or lie in the clique together. At the one node `w`, they
must be the same point of the clique. -/
private abbrev Tied (w u : Fin (v + 1)) (a b : Fin m) : Prop :=
  if u = w then a = b ∧ a ∈ K u else a = b ∨ a ∈ K u ∧ b ∈ K u

/-- The product of two terms has mean 0, except for three kinds of pairs. Both terms lie inside the clique, or they are
equal and avoid it, or they are tied at every node. -/
private theorem correlated_cases (hv : 1 ≤ v) (nonzero : ∏ e : (complete v).edges, overlap K i i' e ≠ 0) :
    (∀ u, i u ∈ K u ∧ i' u ∈ K u) ∨ (i = i' ∧ ∀ u, i u ∉ K u) ∨ ∃ w, ∀ u, Tied K w u (i u) (i' u) := by
  -- On each edge at node 0, the two cells have to be equal or both planted.
  have star (u) (other : u ≠ 0) : i 0 = i' 0 ∧ i u = i' u ∨ (i 0 ∈ K 0 ∧ i' 0 ∈ K 0) ∧ i u ∈ K u ∧ i' u ∈ K u := by
    have edge := prod_ne_zero_iff.1 nonzero ⟨_, (complete v).star u other⟩ (mem_univ _)
    simp only [overlap, factorMean, ite_true, ite_zero_mul_ite_zero] at edge
    grind
  refine or_iff_not_imp_left.2 fun outside => ?_
  -- If some point is outside the clique, this forces the same point at node 0.
  have center : i 0 = i' 0 := by
    obtain ⟨u, outside⟩ := not_forall.1 outside
    have := star u
    have := star (.last v) (Fin.ne_of_val_ne (by simp; omega))
    grind
  by_cases shared : ∃ w, i w = i' w ∧ i w ∈ K w
  · obtain ⟨w, common⟩ := shared
    exact .inr ⟨w, fun u => by have := star u; grind⟩
  · obtain rfl : i = i' := funext fun u => by have := star u; grind
    exact .inl ⟨rfl, fun u mem => shared ⟨u, rfl, mem⟩⟩

/-- The product of a pair of the second kind has the mean `2 ^ (-(v choose 2))`, and that of any other at most 1. -/
private theorem prod_overlap_le (hv : 1 ≤ v) (i i' : Fin (v + 1) → Fin m) : ∏ e : (complete v).edges, overlap K i i' e
    ≤ (∏ u, if i u ∈ K u ∧ i' u ∈ K u then 1 else 0) + (if i = i' then (1 / 2) ^ v.choose 2 else 0)
      + ∑ w, ∏ u, if Tied K w u (i u) (i' u) then 1 else 0 := by
  have le_one : ∏ e : (complete v).edges, overlap K i i' e ≤ 1 := by
    unfold overlap factorMean factorMeanSq
    refine prod_le_one₀ (fun e _ => ?_) fun e _ => ?_ <;> split_ifs <;> norm_num
  simp only [prod_boole, mem_univ, forall_const, sum_boole]
  obtain zero | nonzero := eq_or_ne (∏ e : (complete v).edges, overlap K i i' e) 0
  · rw [zero]
    positivity
  obtain inside | ⟨rfl, outside⟩ | ⟨w, tied⟩ := correlated_cases K hv nonzero
  · rw [ite_eq_left inside, add_assoc]
    exact le_add_of_le_of_nonneg le_one (by positivity)
  · have square : ∏ e : (complete v).edges, overlap K i i e = (1 / 2) ^ v.choose 2 := by
      rw [← card_free, ← prod_const, prod_filter]
      exact prod_congr rfl fun e _ => by simp [overlap, factorMeanSq, outside]
    rw [ite_eq_left rfl, square]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) (le_one.trans ?_)
    exact Nat.one_le_cast.2 (card_pos.2 ⟨w, mem_filter.2 ⟨mem_univ _, tied⟩⟩)

/-! ## The variance -/

private theorem sum_sum_prod (F : Fin (v + 1) → Fin m → Fin m → ℝ) :
    ∑ i : Fin (v + 1) → Fin m, ∑ i' : Fin (v + 1) → Fin m, ∏ u, F u (i u) (i' u) = ∏ u, ∑ a, ∑ b, F u a b := by
  simp only [Fintype.prod_sum]

/-- At most `2 m` pairs of points of a node are tied, and at the node `w` at most `√m` are. -/
private theorem tied_points_le (sizes : ∀ u, #(K u) ≤ √m) (w u : Fin (v + 1)) :
    (∑ a, ∑ b, if Tied K w u a b then 1 else 0) ≤ if u = w then √m else 2 * m := by
  by_cases special : u = w
  · simpa [Tied, special, ite_and] using sizes w
  simp only [Tied, ite_eq_right special]
  calc _ ≤ ∑ a, ∑ b, ((if a = b then 1 else 0) + (if a ∈ K u then 1 else 0) * if b ∈ K u then (1 : ℝ) else 0) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by split_ifs <;> simp_all
    _ = (m + #(K u) * #(K u) : ℝ) := by simp only [sum_add_distrib, ← sum_mul_sum]; simp
    _ ≤ 2 * m := by linarith [mul_self_le_mul_self (Nat.cast_nonneg _) (sizes u), Real.mul_self_sqrt m.cast_nonneg]

/-- So there are few pairs of tuples that are tied at every node. -/
private theorem tied_tuples_le (sizes : ∀ u, #(K u) ≤ √m) (w : Fin (v + 1)) :
    (∑ i : Fin (v + 1) → Fin m, ∑ i' : Fin (v + 1) → Fin m, ∏ u, if Tied K w u (i u) (i' u) then 1 else 0)
      ≤ √m * (2 * m) ^ v := by
  rw [sum_sum_prod fun u a b => if Tied K w u a b then 1 else 0]
  calc _ ≤ ∏ u, if u = w then √m else 2 * m := by gcongr with u; exact tied_points_le K sizes w u
    _ = √m * (2 * m) ^ v := by simp [Fin.prod_univ_succAbove _ w]

/-- A term inside the clique has mean 1, and no term has a negative mean. -/
private theorem first_moment : ∏ u, (#(K u) : ℝ) ≤ ((complete v).matrices K).ex fun z => ∑ i, term i z := by
  have each (i : Fin (v + 1) → Fin m) : (∏ u, if i u ∈ K u then 1 else 0) ≤ ((complete v).matrices K).ex (term i) := by
    rw [ex_term, prod_boole]
    split_ifs with inside
    · simp [factorMean, inside]
    · unfold factorMean; positivity
  grw [Law.ex_sum, ← each, ← Fintype.prod_sum fun u a => if a ∈ K u then 1 else 0]
  simp

/-- The second moment has one part for each kind of correlated pair. -/
private theorem second_moment (hv : 1 ≤ v) (sizes : ∀ u, #(K u) ≤ √m) :
    (((complete v).matrices K).ex fun z => (∑ i, term i z) ^ 2)
      ≤ (∏ u, (#(K u) : ℝ)) ^ 2 + m ^ (v + 1) * (1 / 2) ^ v.choose 2 + (v + 1) * (√m * (2 * m) ^ v) := by
  simp only [Law.ex_sum_sq, ex_term_mul]
  grw [prod_overlap_le K hv]
  simp only [sum_add_distrib]
  refine add_le_add (add_le_add ?inside ?equal) ?tied
  case inside =>
    rw [sum_sum_prod fun u a b => if a ∈ K u ∧ b ∈ K u then 1 else 0, ← prod_pow]
    simp [ite_and, sq]
  case equal => simp
  case tied =>
    grw [sum_comm_cycle, tied_tuples_le K sizes]
    simp

/-- **Step 2.** The mean count is close to the contribution of the clique. The last term is `O(1 / √m)`. -/
theorem ex_meanCount_sub_sq_le (hv : 1 ≤ v) (pos : 0 < m) (sizes : ∀ u, #(K u) ≤ √m) :
    (((complete v).matrices K).ex fun z => (meanCount z - plantedCount K) ^ 2)
      ≤ (1 / 2) ^ v.choose 2 + (v + 1) * (√m * (2 * m) ^ v) / m ^ (v + 1) := by
  have total : (0 : ℝ) < m ^ (v + 1) := by positivity
  calc _ = (((complete v).matrices K).ex fun z => (∑ i, term i z - ∏ u, (#(K u) : ℝ)) ^ 2) / m ^ (v + 1) := by
        simp only [meanCount_eq, plantedCount, ← sub_div, div_pow, Real.sq_sqrt total.le, Law.ex_div_const]
    _ ≤ (m ^ (v + 1) * (1 / 2) ^ v.choose 2 + (v + 1) * (√m * (2 * m) ^ v)) / m ^ (v + 1) := by
        -- When the square is expanded, the pairs inside the clique cancel.
        gcongr
        simp only [sub_sq, Law.ex_add, Law.ex_sub, Law.ex_const, Law.ex_mul_const, Law.ex_const_mul]
        linarith [second_moment K hv sizes,
          mul_le_mul_of_nonneg_right (first_moment K) (by positivity : 0 ≤ ∏ u, (#(K u) : ℝ))]
    _ = _ := by rw [add_div, mul_div_cancel_left₀ _ total.ne']

end PlantedClique.Pattern
