import MonotoneMatching.LowerBound
import MonotoneMatching.Circuits.Projection
import MonotoneMatching.Consequences.SpanInLogSpace
import MonotoneMatching.Consequences.SpanPrograms

/-!
# An explicit function of `N` bits that needs monotone circuits of size `2 ^ Ω(N)`

Let `n = N / 3`. Each left vertex of the graph `Γ n` of degree three gets three of the `N` bits, which say which of its edges
are present. The function is that of Corollary 5.2, applied to this subgraph.
-/

noncomputable section

namespace MonotoneMatching

open Function

/-! ## One variable for each edge -/

open Classical in
/-- The number of the variable of the edge `uw` is `3 u` plus the number of earlier neighbors of `u`. -/
def edgeNumber (Adj : ℕ → ℕ → Prop) (u w : ℕ) : ℕ := 3 * u + Nat.count (Adj u) w

/-- The subgraph that has the edges whose variables are in `X`. -/
def subgraphOf (Adj : ℕ → ℕ → Prop) (n : ℕ) {N : ℕ} (X : Set (Fin N)) : BipartiteGraph (Fin n) :=
  {p | Adj p.1 p.2 ∧ ∃ i ∈ X, i.val = edgeNumber Adj p.1 p.2}

/-- In a graph of degree three, different edges have different variables, and `3 n` variables are enough. -/
theorem exists_variables {Adj : ℕ → ℕ → Prop} {n N : ℕ} {Γ : BipartiteGraph (Fin n)} (same : ∀ u w : Fin n, (u, w) ∈ Γ ↔ Adj u w)
    (degree : DegreeAtMost Γ 3) (enough : 3 * n ≤ N) :
    ∃ var : Γ → Fin N, Injective var ∧ ∀ X p, p ∈ subgraphOf Adj n X ↔ ∃ h : p ∈ Γ, var ⟨p, h⟩ ∈ X := by
  classical
  have own_three {u w : Fin n} (edge : (u, w) ∈ Γ) : edgeNumber Adj u w / 3 = u := by
    have three := (degreeAtMost_iff.1 degree).1 u
    have before := Nat.count_strict_mono ((same u w).1 edge) w.isLt
    simp only [same, ncard_fin_eq_count] at three
    unfold edgeNumber
    omega
  have fits {u w : Fin n} (edge : (u, w) ∈ Γ) : edgeNumber Adj u w < N := by have := own_three edge; omega
  refine ⟨fun p => ⟨_, fits p.2⟩, ?_, fun X p => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨u, w⟩, edge⟩ ⟨⟨u', w'⟩, edge'⟩ eq
    replace eq : edgeNumber Adj u w = edgeNumber Adj u' w' := Fin.mk.inj eq
    obtain rfl : u = u' := Fin.ext (by rw [← own_three edge, ← own_three edge', eq])
    obtain rfl : w = w' := Fin.ext (Nat.count_injective ((same u w).1 edge) ((same u w').1 edge') (Nat.add_left_cancel eq))
    rfl
  · rintro ⟨adj, ⟨i, _⟩, present, rfl : i = _⟩
    exact ⟨(same _ _).2 adj, present⟩
  · exact fun ⟨edge, present⟩ => ⟨(same _ _).1 edge, _, present, rfl⟩

/-! ## Span programs with one vector for each variable -/

/-- Gives the vectors of a span program the labels `var`, and adds a zero vector for each other variable. -/
def SpanProgram.spread {F ι : Type} [Field F] (S : SpanProgram F ι) {N : ℕ} (var : Fin S.size → Fin N) : SpanProgram F (Fin N) :=
  { S with size := N, vector := extend var S.vector 0, label := id }

theorem SpanProgram.accepts_spread {F ι : Type} [Field F] (S : SpanProgram F ι) {N : ℕ} {var : Fin S.size → Fin N}
    (distinct : Injective var) {X : Set (Fin N)} {Y : Set ι} (agree : ∀ r, S.label r ∈ Y ↔ var r ∈ X) :
    (S.spread var).Accepts X ↔ S.Accepts Y := by
  suffices same : Submodule.span F (extend var S.vector 0 '' X) = Submodule.span F (S.vector '' {r | S.label r ∈ Y}) from
    iff_of_eq (congrArg (S.target ∈ ·) same)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨i, present, rfl⟩
    by_cases used : ∃ r, var r = i
    · obtain ⟨r, rfl⟩ := used
      exact Submodule.subset_span ⟨r, (agree r).2 present, (distinct.extend_apply ..).symm⟩
    · rw [extend_apply' _ _ _ used]
      exact Submodule.zero_mem _
  · rintro _ ⟨r, present, rfl⟩
    exact ⟨var r, (agree r).1 present, distinct.extend_apply ..⟩

/-! ## The function -/

/-- The function on `N` bits. For `N < 3` there is no graph, and it rejects. -/
def hardFunction (F : Type) [Field F] (Adj : ℕ → ℕ → ℕ → Prop) (N : ℕ) (X : Set (Fin N)) : Prop :=
  3 ≤ N ∧ SpansOnes F (subgraphOf (Adj (N / 3)) (N / 3) X)

variable (F : Type) [Field F] {Adj : ℕ → ℕ → ℕ → Prop} {Γ : ∀ n, BipartiteGraph (Fin n)}

theorem hardFunction_mono {N : ℕ} {X Y : Set (Fin N)} (le : X ⊆ Y) : hardFunction F Adj N X → hardFunction F Adj N Y :=
  have more : subgraphOf (Adj (N / 3)) (N / 3) X ⊆ subgraphOf (Adj (N / 3)) (N / 3) Y :=
    fun _ ⟨adj, i, present, eq⟩ => ⟨adj, i, le present, eq⟩
  And.imp_right fun spans => Submodule.span_mono (Set.image_mono more) spans

/-- Part (a). -/
theorem hardFunction_spanProgram (same : ∀ n (u w : Fin n), (u, w) ∈ Γ n ↔ Adj n u w) (degree : ∀ n, DegreeAtMost (Γ n) 3)
    (N : ℕ) : ∃ S : SpanProgram F (Fin N), S.label.Bijective ∧ ∀ X, S.Accepts X ↔ hardFunction F Adj N X := by
  obtain small | large := lt_or_ge N 3
  · refine ⟨⟨N, 1, 0, id, 1, one_ne_zero⟩, bijective_id, fun X => iff_of_false (fun accepts => ?_) fun h => small.not_ge h.1⟩
    refine one_ne_zero ((Submodule.mem_bot F).1 (Submodule.span_le.2 ?_ accepts))
    rintro _ ⟨_, _, rfl⟩
    exact Submodule.zero_mem _
  obtain ⟨var, distinct, present⟩ := exists_variables (same (N / 3)) (degree _) (Nat.mul_div_le N 3)
  obtain ⟨S, size, labels, correct⟩ := exists_spanProgram F (by omega) (Γ (N / 3))
  have edge (r : Fin S.size) : S.label r ∈ Γ (N / 3) := labels ▸ Set.mem_range_self r
  have once : Injective S.label :=
    Set.injOn_univ.1 (Set.injOn_of_ncard_image_eq (by rw [Set.image_univ, labels, ← size, Set.ncard_univ, Nat.card_fin]))
  refine ⟨S.spread fun r => var ⟨_, edge r⟩, bijective_id, fun X => ?_⟩
  rw [hardFunction, and_iff_right large, ← correct _ fun p hp => ((present X p).1 hp).1]
  exact S.accepts_spread (fun _ _ eq => once (Subtype.mk.inj (distinct eq))) fun r => by
    simp only [present, edge r, exists_true_left]

open Classical in
/-- Part (b). -/
theorem hardFunction_mem_logSpace
    (hAdj : ∀ k n u w, LogFun k n → LogFun k u → LogFun k w → LogPred k fun e => Adj (n e) (u e) (w e)) :
    Complexity.Lang.ofFamily (fun N x => hardFunction F Adj N {i | x i}) ∈ Complexity.LOGSPACE := by
  have spans := LogPred.spansOnes F (k := 0) (n := fun e => e.input.length / 3)
    (fun e u w => Adj (e.input.length / 3) u w ∧ e.input[edgeNumber (Adj (e.input.length / 3)) u w]? = some true)
    (by logspace) (by unfold edgeNumber; logspace)
  have bit (x : List Bool) (j : ℕ) : (∃ i ∈ {i | x.get i = true}, i.val = j) ↔ x[j]? = some true := by
    rw [List.getElem?_eq_some_iff]
    exact ⟨fun ⟨i, one, eq⟩ => eq ▸ ⟨i.2, one⟩, fun ⟨lt, one⟩ => ⟨⟨j, lt⟩, one, rfl⟩⟩
  refine LogPred.mem_logSpace (((LogPred.le (.const 3) .length).and spans).congr fun e => decide_eq_true_iff.trans ?_)
  simp only [hardFunction, subgraphOf, bit]

/-- Part (c). A circuit for the function is, with its variables renamed, a circuit as in Theorem 4.1(a). -/
theorem hardFunction_hard (same : ∀ n (u w : Fin n), (u, w) ∈ Γ n ↔ Adj n u w) (degree : ∀ n, DegreeAtMost (Γ n) 3)
    (hard : NeedsExponentialSize fun n C => C.Separates (Γ n)) :
    NeedsExponentialSize fun N C => C.Decides (hardFunction F Adj N) := by
  obtain ⟨c, pos, n₀, bound⟩ := hard
  refine ⟨c / 5, by positivity, 3 * n₀ + 3, fun N large C decides => ?_⟩
  obtain ⟨var, distinct, present⟩ := exists_variables (same (N / 3)) (degree _) (Nat.mul_div_le N 3)
  obtain ⟨C', size, accepts⟩ := C.exists_projection (Φ := fun Y : BipartiteGraph _ => var '' {p | p.1 ∈ Y}) fun i => by
    by_cases used : ∃ p, var p = i
    · obtain ⟨p, rfl⟩ := used
      exact .inr ⟨p, fun Y => distinct.mem_set_image⟩
    · exact .inl ⟨False, fun Y => iff_false_intro fun ⟨p, _, eq⟩ => used ⟨p, eq⟩⟩
  have renamed : C'.DecidesWithin (Γ (N / 3)) (SpansOnes F) := fun Y inside => by
    have back : subgraphOf (Adj (N / 3)) (N / 3) (var '' {p | p.1 ∈ Y}) = Y := Set.ext fun p => by
      simp only [present, distinct.mem_set_image]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨inside h, h⟩⟩
    rw [accepts, decides, hardFunction, back, and_iff_right (by omega)]
  have third : (N : ℝ) ≤ 5 * (N / 3 : ℕ) := by exact_mod_cast (by omega : N ≤ 5 * (N / 3))
  calc (2 : ℝ) ^ (c / 5 * N) ≤ 2 ^ (c * (N / 3 : ℕ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [mul_le_mul_of_nonneg_left third pos.le])
    _ ≤ C.size := size ▸ bound _ (by omega) C' renamed.separates_of_spansOnes

/-- **Corollary 5.2**, for a function of `N` bits. -/
theorem explicit_function : ExplicitFunction := by
  classical
  obtain ⟨Γ, degree, ⟨Adj, same, hAdj⟩, hard⟩ := exists_hard_graph
  refine ⟨Γ, ⟨degree, LogAdjacency.logSpace ⟨Adj, same, hAdj⟩⟩, hard, fun F _ => ?_⟩
  refine ⟨fun N x => hardFunction F Adj N {i | x i}, fun N large => ?_, fun N x y le => ?_, fun N => ?_,
    hardFunction_mem_logSpace F hAdj, ?_⟩
  · obtain ⟨var, distinct, present⟩ := exists_variables (same (N / 3)) (degree _) (Nat.mul_div_le N 3)
    refine ⟨⟨var, distinct⟩, fun x => decide_eq_true_iff.trans ((and_iff_right large).trans ?_)⟩
    exact iff_of_eq (congrArg (SpansOnes F) (Set.ext (present {i | x i})))
  · simp only [Bool.le_iff_imp, decide_eq_true_iff]
    exact hardFunction_mono F fun i => Bool.le_iff_imp.1 (le i)
  · obtain ⟨S, labels, correct⟩ := hardFunction_spanProgram F same degree N
    exact ⟨S, labels, fun x => (correct _).trans decide_eq_true_iff.symm⟩
  · exact (hardFunction_hard F same degree hard).mono fun N C computes X => by simpa using computes fun i => i ∈ X

end MonotoneMatching
