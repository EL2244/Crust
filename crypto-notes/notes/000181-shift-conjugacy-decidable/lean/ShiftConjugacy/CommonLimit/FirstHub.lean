import ShiftConjugacy.NegativeCoefficients.Hubs.RichHubs
/-!
# A first hub

Every rich graph is joined by a chain to a rich hub, which is a graph that stays rich when one vertex is deleted. The
later steps need such a vertex, because they borrow paths from the rest of the graph.

As in the proof of Lemma 8.4, vertices without loops are removed until there is a loop. If only one vertex is left, it
is split in two. The hub is then put on the paths that circle at the loop for a long time. These are so few that the
graph is rich without them.
-/
namespace ShiftConjugacy
open PowerSeries Matrix Finset Filter
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {N : SeriesMatrix ι}

/-- Joined by a chain to a rich hub. -/
def HasHub (N : SeriesMatrix ι) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν) (D : Hub ν), RichHub D ∧ JoinedByChain N D.mat

theorem JoinedByChain.hasHub {M : SeriesMatrix κ} (h : JoinedByChain N M) : HasHub M → HasHub N :=
  fun ⟨ν, _, _, D, rich, chain⟩ => ⟨ν, _, _, D, rich, h.trans chain⟩

/-- A hub without loops can be removed. The paths through it become edges. -/
theorem PlainHub.remove {τ : Type} {a b : ι → Series} (h : PlainHub ⟨0, a, b, N + vecMulVec b a⟩)
    (m : Matrix τ ι Series) : Presentation N ∧ Chain N m (Hub.mat ⟨0, a, b, N + vecMulVec b a⟩) (offHub m) := by
  have graph := h.presentation
  simp only [Hub.mat, sub_zero] at graph ⊢
  have removed := graph.remove m
  rw [neg_vecMulVec, vecMulVec_neg, neg_neg, add_sub_cancel_right] at removed
  exact ⟨removed.1, removed.2.symm⟩

namespace FirstHub
variable {i j : ι} {K : ℕ}

/-! ## Two ways to see that a graph is rich -/

/-- Richness shows in finitely many coefficients. If two paths of each length from a to 2a lead from anywhere to `l`,
then every further a steps double the number of paths. -/
theorem grows_of_window (h : Plain N) {l : ι} {a : ℕ} (pos : 1 ≤ a)
    (window : ∀ i k, a ≤ k → k < 2 * a → 2 ≤ coeff k (N⁻¹ i l)) (i : ι) : Grows (N⁻¹ i l) := by
  have doubles {k} (hk : a ≤ k) : 2 * coeff (k - a) (N⁻¹ i l) ≤ coeff k (N⁻¹ i l) := by
    have joined := h.join i l l (k - a) a
    rw [Nat.sub_add_cancel hk, mul_comm] at joined
    exact (mul_le_mul_of_nonneg_right (window l a le_rfl (by omega)) (coeff_nonneg (h.inv_nonneg i l) _)).trans joined
  have unbounded (n : ℕ) : ∃ K, ∀ k, K ≤ k → (n : ℤ) < coeff k (N⁻¹ i l) := by
    induction n with
    | zero =>
      refine ⟨a, fun k => ?_⟩
      induction k using Nat.strong_induction_on with | _ k ih => ?_
      intro hk
      have := window i k hk; have := ih (k - a); have := doubles hk
      omega
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K + a, fun k hk => ?_⟩
      have := hK (k - a); have := doubles (k := k) (by omega)
      omega
  exact tendsto_atTop_atTop.2 fun B => (unbounded B.toNat).imp fun K hK k hk => by have := hK k hk; omega

/-- Paths can be continued along an edge. -/
theorem grows_of_edge (h : Plain N) {k : ι} (grows : Grows (N⁻¹ k i)) (edge : (1 - N) i j ≠ 0) : Grows (N⁻¹ k j) := by
  refine (grows.mul_left (h.inv_nonneg k i) (h.nonneg i j) edge).mono ?_
  have continued : _ ≤ (N⁻¹ * (1 - N)) k j := le_dot (h.inv_nonneg k) (fun i => h.nonneg i j) i
  rw [mul_sub, h.acyclic.inv_mul, mul_one, mul_comm] at continued
  exact continued.trans (sub_le_self _ (EntriesNonneg.one k j))

/-! ## A graph with a loop and another vertex -/

theorem exists_edge_out (h : Rich N) (hij : i ≠ j) : ∃ l, l ≠ j ∧ N j l ≠ 0 := by
  by_contra! trapped
  have entry := congrFun₂ h.acyclic.mul_inv j i
  rw [Matrix.mul_apply, one_apply_ne hij.symm,
    sum_eq_single_of_mem j (mem_univ j) fun l _ hl => by rw [trapped l hl, zero_mul]] at entry
  exact (h.grows j i).ne_zero ((isUnit_iff_constantCoeff.2 (by simp [h.const_apply])).mul_right_eq_zero.1 entry)

/-- The hub of `D` lies on the paths of `N` that go from `i` to `j`, circle there exactly `K` times, and leave. -/
structure OnCirclingPaths (N : SeriesMatrix ι) (i j : ι) (K : ℕ) (D : Hub ι) : Prop where
  plain : PlainHub D
  joined : JoinedByChain N D.mat
  entrance : D.b i = (1 - N) i j * (1 - N) j j ^ K
  exit : ∀ l, l ≠ j → D.a l = (1 - N) j l
  /-- The paths that circle for longer avoid the hub. -/
  bypass : (1 - D.W) i j = (1 - N) i j * (1 - N) j j ^ (K + 1)
  /-- So do the short paths. -/
  short : ∀ k l n, l ≠ j → n < K → coeff n (D.W⁻¹ k l) = coeff n (N⁻¹ k l)

/-- Recode the edges from `i` to `j` by rows, K + 1 times over. This turns the paths in question into edges, and the hub
subdivides them. -/
theorem exists_onCirclingPaths (h : Plain N) (hij : i ≠ j) (K : ℕ) : ∃ D, OnCirclingPaths N i j K D := by
  obtain ⟨G, hG⟩ : ∃ G, 1 - N = G := ⟨_, rfl⟩
  have edges : ∀ k l, Edges (G k l) := hG ▸ h.edges
  have hN (k l) : N k l = (if k = l then 1 else 0) - G k l := by simp [← hG, Matrix.one_apply]
  have circling (n) : Edges (G i j * G j j ^ n) :=
    (edges i j).mul_right (pow_mem (edges j j).mem n) (pow_nonneg (edges j j).nonneg n)
  obtain ⟨fewer, edges_fewer, geometric⟩ : ∃ s, Edges s ∧ s * (1 - G j j) = G i j * (1 - G j j ^ K) :=
    ⟨∑ n ∈ range K, G i j * G j j ^ n, edges_sum circling, by rw [← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]⟩
  obtain ⟨M, recoded⟩ : ∃ M, M = 𝐞 i j (fewer + G i j * G j j ^ K) * N := ⟨_, rfl⟩
  let a (l : ι) : Series := if l = j then 0 else G j l
  let b (k : ι) : Series := if k = i then G i j * G j j ^ K else 0
  have satellites (k l) : (1 - (M + vecMulVec b a)) k l =
      if k = i then (if l = j then G i j * G j j ^ (K + 1) else G i l + fewer * G j l) else G k l := by
    simp only [recoded, Matrix.sub_apply, Matrix.add_apply, letter_mul_apply, vecMulVec_apply, Matrix.one_apply, hN,
      a, b]
    by_cases hk : k = i
    · by_cases hl : l = j
      · simp only [hk, hl, ite_true]; linear_combination -geometric
      · simp only [hk, hl, Ne.symm hl, ite_true, ite_false]; ring
    · simp only [hk, ite_false]; ring
  have plainW : Plain (M + vecMulVec b a) := plain_of_edges fun k l =>
    satellites k l ▸ ((circling _).ite ((edges i l).add (edges_fewer.mul (edges j l)))).ite (edges k l)
  have plain : PlainHub ⟨0, a, b, M + vecMulVec b a⟩ :=
    ⟨.zero, fun l => Edges.zero.ite (edges j l), fun k => (circling K).ite .zero, plainW⟩
  obtain ⟨graphM, subdivide⟩ := plain.remove N
  have recode : Chain N N M N := chain_row _ h.presentation graphM (.single (edges_fewer.add (circling K)).mem)
    (separated_single hij) (by rw [recoded, transvection, one_add_mul])
  refine ⟨_, plain, (recode.trans subdivide).joined, hG ▸ ite_eq_left rfl, fun l hl => hG ▸ ite_eq_right hl,
    by rw [satellites, ite_eq_left rfl, ite_eq_left rfl, hG], fun k l n hl short => ?_⟩
  -- The edges that the hub takes over have length at least K, and the recoding changes only the paths that end at j.
  obtain ⟨E, inverse⟩ := inv_congr (z := G j j ^ K) (E := vecMulVec (fun k => if k = i then G i j else 0) a)
    graphM.acyclic.unit plainW.acyclic.unit (by rw [← smul_vecMulVec]; congr 2; funext k; simp [b, mul_comm])
  have long := (pow_dvd_pow_of_dvd (X_dvd_iff.2 (edges j j).const) K).mul_right (E k l)
  rw [inverse, Matrix.add_apply, map_add, Matrix.smul_apply, smul_eq_mul, X_pow_dvd_iff.1 long n short, add_zero,
    recoded, Matrix.mul_inv_rev, letter_inv hij, mul_letter_apply, ite_eq_right hl, add_zero]

/-- If K is large, the satellites keep enough short paths to be rich. -/
theorem hasHub_of_loop (h : Rich N) {other : ι} (ne : other ≠ j) (loop : (1 - N) j j ≠ 0) : HasHub N := by
  obtain ⟨i, hij, into⟩ := exists_edge_out h.transpose ne
  obtain ⟨o, hoj, out⟩ := exists_edge_out h ne
  obtain ⟨a, two_paths⟩ := eventually_atTop.1
    (eventually_all.2 fun i => eventually_all.2 fun j => (h.grows i j).eventually_ge_atTop 2)
  obtain ⟨D, hD⟩ := exists_onCirclingPaths h.toPlain hij (2 * (a + 1))
  have circling (n) : (1 - N) i j * (1 - N) j j ^ n ≠ 0 :=
    (mul_pos ((h.nonneg i j).lt_of_ne' (by simpa [hij] using into)) (pow_pos ((h.nonneg j j).lt_of_ne' loop) n)).ne'
  have elsewhere (k l) (hl : l ≠ j) : Grows (D.W⁻¹ k l) :=
    grows_of_window hD.plain.W a.succ_pos (fun k n _ short => hD.short k l n hl short ▸ two_paths n (by omega) k l) k
  refine ⟨ι, _, _, D, ⟨hD.plain, fun k l => ?_, Function.ne_iff.2 ⟨o, ?_⟩, Function.ne_iff.2 ⟨i, ?_⟩⟩, hD.joined⟩
  · obtain rfl | hl := eq_or_ne l j
    exacts [grows_of_edge hD.plain.W (elsewhere k i hij) (hD.bypass ▸ circling _), elsewhere k l hl]
  · simpa [hD.exit o hoj, hoj.symm] using out
  · exact hD.entrance ▸ circling _

/-! ## A graph with one vertex

Its loops are c, and its paths are v = 1 + c v. -/

variable {c v e e' : Series}

/-- There is more than one loop, or else there would be at most one path of each length. -/
theorem exists_two_loops (hc : Edges c) (hv : v = 1 + c * v) (grows : Grows v) :
    ∃ e e', Edges e ∧ Edges e' ∧ e ≠ 0 ∧ e' ≠ 0 ∧ c = e + e' := by
  obtain ⟨K, two⟩ := eventually_atTop.1 (grows.eventually_ge_atTop 2)
  obtain ⟨k, hk⟩ := exists_coeff_pos hc.nonneg fun zero => by
    simpa [zero, coeff_one] using (two (K + 1) K.le_succ).trans_eq (congrArg _ hv)
  have pos : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp [hc.const] at hk)
  have first := edges_X_pow pos
  have rest : Edges (c - X ^ k) :=
    ⟨sub_mem hc.mem first.mem, sub_nonneg.2 (X_pow_le hc.nonneg hk), by rw [map_sub, hc.const, first.const, sub_zero]⟩
  refine ⟨_, _, first, rest, (X_pow_pos k).ne', fun single => ?_, by ring⟩
  have one (n) : coeff (k * n) v = 1 := by
    induction n with
    | zero => rw [hv]; simp [hc.const]
    | succ n ih =>
      rw [hv, sub_eq_zero.1 single, map_add, Nat.mul_succ, coeff_X_pow_mul, ih, coeff_one, ite_eq_right (by omega), zero_add]
  linarith [one K, two (k * K) (Nat.le_mul_of_pos_left K pos)]

/-- The vertex with loops e + e', split along e. The edges e lead to one copy and the edges e' to the other. -/
def splitGraph (e e' : Series) : SeriesMatrix (Option (Fin 1)) := of fun _ j => j.elim e fun _ => e'

theorem rich_splitGraph (he : Edges e) (he' : Edges e') (ne : e ≠ 0) (ne' : e' ≠ 0) (hv : v = 1 + (e + e') * v)
    (nonneg : 0 ≤ v) (grows : Grows v) : Rich (1 - splitGraph e e') := by
  have edges : ∀ i j, Edges (splitGraph e e' i j) ∧ splitGraph e e' i j ≠ 0 := by
    rintro i (_ | j); exacts [⟨he, ne⟩, ⟨he', ne'⟩]
  have square : splitGraph e e' * splitGraph e e' = (e + e') • splitGraph e e' :=
    Matrix.ext fun i j => by simp [splitGraph, Matrix.mul_apply, Fintype.sum_option]; ring
  have paths : (1 - splitGraph e e')⁻¹ = 1 + v • splitGraph e e' := inv_eq_right_inv <| by
    rw [sub_mul, one_mul, mul_add, mul_one, Matrix.mul_smul, square]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination splitGraph e e' i j * hv
  refine ⟨plain_of_edges fun i j => by rw [sub_sub_cancel]; exact (edges i j).1, fun i j => ?_⟩
  refine (grows.mul_left nonneg (edges i j).1.nonneg (edges i j).2).mono ?_
  rw [paths, mul_comm]
  exact le_add_of_nonneg_left (EntriesNonneg.one i j)

/-- To split the vertex, subdivide the loops e at a new vertex, and add the old row to the new one. -/
theorem joined_splitGraph {N : SeriesMatrix (Fin 1)} (he : Edges e) (he' : Edges e') (loops : (1 - N) 0 0 = e + e')
    (split : Presentation (1 - splitGraph e e')) : JoinedByChain (1 - splitGraph e e') N := by
  let D : Hub (Fin 1) := ⟨0, fun _ => 1, fun _ => e, 1 - of fun _ _ => e'⟩
  have subdivided : Presentation D.mat := by
    refine ⟨Hub.IsPolynomial.mat ⟨zero_mem _, fun _ => one_mem _, fun _ => he.mem, MatrixIn.one.sub fun _ _ => he'.mem⟩,
      ?_, fun i => i.elim 1 fun _ => 0, ?_⟩
    all_goals simp only [Hub.one_sub_mat, D, sub_sub_cancel]; rintro (_ | i) (_ | j)
    exacts [le_rfl, zero_le_one, he.nonneg, he'.nonneg,
      fun _ => map_zero _, by simp, fun _ => he.const, fun _ => he'.const]
  have addRow : JoinedByChain (1 - splitGraph e e') D.mat := Chain.joined (m := splitGraph e e') <|
    chain_row (single none (some 0) (-1)) split subdivided (by mem) (separated_single (by simp)) <| Matrix.ext <| by
      rintro (_ | i) (_ | j) <;> simp [D, splitGraph, Hub.mat, Matrix.one_apply, Fin.fin_one_eq_zero]
      ring
  simp only [Hub.mat, D, sub_zero] at subdivided addRow
  refine addRow.trans ?_
  convert (subdivided.remove N).2.joined using 1
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sub_apply, one_apply_eq] at loops
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp [vecMulVec_apply]
  linear_combination -loops

theorem hasHub_of_one_vertex {N : SeriesMatrix (Fin 1)} (h : Rich N) : HasHub N := by
  have paths := congrFun₂ h.acyclic.inv_eq 0 0
  rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, one_apply_eq] at paths
  obtain ⟨e, e', he, he', ne, ne', loops⟩ := exists_two_loops (h.edges 0 0) paths (h.grows 0 0)
  have rich := rich_splitGraph he he' ne ne' (loops ▸ paths) (h.inv_nonneg 0 0) (h.grows 0 0)
  exact (joined_splitGraph he he' loops rich.presentation).symm.hasHub
    (hasHub_of_loop rich (Option.some_ne_none 0) (by rwa [sub_sub_cancel]))

/-! ## Removing the vertices without loops -/

/-- Removing a vertex without loops does not change the paths between the other vertices. -/
theorem exists_smaller {n : ℕ} {N : SeriesMatrix (Fin (n + 1))} (h : Rich N) (loopless : N 0 0 = 1) :
    ∃ M : SeriesMatrix (Fin n), Rich M ∧ JoinedByChain N M := by
  have blocks : N.submatrix (finSuccEquiv n).symm (finSuccEquiv n).symm =
      bordered 1 (fun j => N 0 j.succ) (fun i => N i.succ 0) (N.submatrix Fin.succ Fin.succ) :=
    Matrix.ext (by rintro (_ | i) (_ | j) <;> simp [loopless])
  obtain ⟨renumbered, renumber⟩ := blocks ▸ h.presentation.submatrix (finSuccEquiv n).symm N
  obtain ⟨smaller, remove⟩ := renumbered.remove (0 : SeriesMatrix _)
  refine ⟨_, ⟨⟨smaller.polys, smaller.nonneg, fun i j => ?_⟩, ?_⟩, renumber.joined.trans remove.joined⟩
  · simp [vecMulVec_apply, h.const_apply, Matrix.one_apply, Fin.succ_ne_zero]
  rw [inv_eq_right_inv (B := N⁻¹.submatrix Fin.succ Fin.succ) (Matrix.ext fun i j => ?_)]
  · exact fun i j => h.grows _ _
  have row := congrFun₂ h.acyclic.mul_inv i.succ j.succ
  have firstRow := congrFun₂ h.acyclic.mul_inv 0 j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at row firstRow
  rw [one_apply_ne (Fin.succ_ne_zero j).symm, loopless] at firstRow
  simp only [Matrix.mul_apply, Matrix.sub_apply, submatrix_apply, vecMulVec_apply, sub_mul, sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum, Matrix.one_apply, Fin.succ_inj] at row ⊢
  linear_combination row - N i.succ 0 * firstRow

theorem hasHub_of_numbered {n : ℕ} {N : SeriesMatrix (Fin (n + 1))} (h : Rich N) : HasHub N := by
  induction n with
  | zero => exact hasHub_of_one_vertex h
  | succ n ih =>
    by_cases loopless : N 0 0 = 1
    · obtain ⟨M, rich, joined⟩ := exists_smaller h loopless
      exact joined.hasHub (ih rich)
    · exact hasHub_of_loop h (Fin.succ_ne_zero 0) (by rwa [Matrix.sub_apply, one_apply_eq, sub_ne_zero, ne_comm])

end FirstHub

/-- **Every rich graph is joined by a chain to a rich hub.** -/
theorem first_hub [Nonempty ι] (h : Rich N) : HasHub N := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  refine (Chain.pad (m := N) e.toEmbedding h.presentation).joined.hasHub
    (FirstHub.hasHub_of_numbered ⟨h.toPlain.pad _, ?_⟩)
  rw [pad_inv h.acyclic.unit, pad_equiv]
  exact fun _ _ => h.grows _ _

end
end ShiftConjugacy
