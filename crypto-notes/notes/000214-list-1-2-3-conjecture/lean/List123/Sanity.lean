import List123.Applications.AlonTarsi
import List123.Applications.Hypergraphs
import List123.Applications.Orientations
import List123.Applications.Permanents
import List123.Triangle

/-!
# Tests of the definitions

Agreement with the usual wording and with Mathlib, small objects that meet the hypotheses of the statements, and small objects
that fail their conclusions. Nothing depends on them.
-/

open Finset MvPolynomial

namespace List123

/-- A graph has no isolated edge exactly if none of its components has two vertices. -/
theorem noIsolatedEdge_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    NoIsolatedEdge G ↔ ∀ c : G.ConnectedComponent, c.supp.ncard ≠ 2 := by
  classical
  have leaf {u v w : V} (adj : G.Adj u v) (h : G.degree u < 2) (adj' : G.Adj u w) : w = v :=
    card_le_one.1 (Nat.le_of_lt_succ h) w (by simpa) v (by simpa)
  constructor
  · intro hG c hc
    obtain ⟨u, v, ne, supp⟩ := Set.ncard_eq_two.1 hc
    have mem {w} : G.connectedComponentMk w = c ↔ w = u ∨ w = v := by
      rw [← c.mem_supp_iff, supp]; simp
    have step {w x} (hw : w = u ∨ w = v) (adj : G.Adj w x) : x = u ∨ x = v :=
      mem.1 ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans (mem.2 hw))
    have adj : G.Adj u v := by
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact ((mem.2 (.inl rfl)).trans (mem.2 (.inr rfl)).symm)
      obtain ⟨x, hx, -⟩ := p.exists_eq_cons_of_ne ne
      obtain rfl | rfl := step (.inl rfl) hx
      exacts [hx.ne rfl |>.elim, hx]
    have small {w x} (hw : w = u ∨ w = v) (h : ∀ y, y = u ∨ y = v → y = w ∨ y = x) : G.degree w ≤ 1 :=
      (card_le_card (t := {x}) fun y hy => by
        have adj : G.Adj w y := by simpa using hy
        simpa [adj.ne'] using h y (step hw adj)).trans_eq (card_singleton x)
    have := small (.inl rfl) fun _ => id
    have := small (.inr rfl) fun _ => Or.symm
    have := hG u v adj
    omega
  · intro hG u v adj
    by_contra! h
    refine hG (G.connectedComponentMk u) (Set.ncard_eq_two.2 ⟨u, v, adj.ne, ?_⟩)
    ext w
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun reach => ?_, by rintro (rfl | rfl); exacts [.rfl, adj.symm.reachable]⟩
    replace reach := (G.reachable_iff_reflTransGen u w).1 reach.symm
    induction reach with
    | refl => exact .inl rfl
    | tail _ step ih =>
      obtain rfl | rfl := ih
      exacts [.inr (leaf adj h.1 step), .inl (leaf adj.symm h.2 step)]

/-- The sum at a vertex is the sum over Mathlib's set of the edges at that vertex. -/
theorem vertexSum_eq_sum_incidenceFinset {K V : Type*} [AddCommMonoid K] [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : Sym2 V → K) (v : V) : vertexSum G y v = ∑ e ∈ G.incidenceFinset v, y e := by
  refine sum_bij (fun w _ => s(v, w)) (fun w hw => by simpa using hw) (fun w _ w' _ h => Sym2.congr_right.1 h)
    (fun e he => ?_) fun _ _ => rfl
  rw [SimpleGraph.mem_incidenceFinset] at he
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 he.2
  exact ⟨w, by simpa using he.1, rfl⟩

/-- A polynomial has a monomial dividing `y ^ c` exactly if it is outside the ideal of the powers `y i ^ (c i + 1)`. -/
theorem hasMonomialDividing_iff {K σ : Type*} [Field K] (p : MvPolynomial σ K) (c : σ → ℕ) :
    HasMonomialDividing p c ↔ p ∉ Ideal.span (Set.range fun i => (X i : MvPolynomial σ K) ^ (c i + 1)) := by
  have : (Set.range fun i => (X i : MvPolynomial σ K) ^ (c i + 1)) =
      (fun d => monomial d 1) '' Set.range fun i => Finsupp.single i (c i + 1) := by
    rw [← Set.range_comp]; simp [Function.comp_def, X_pow_eq_monomial]
  simp [-Finsupp.single_add, this, mem_ideal_span_monomial_image, HasMonomialDividing, Finsupp.single_le_iff, Nat.lt_succ_iff]

/-- Only a matrix with a nonzero generalized diagonal can split, so the hypothesis of Theorem 1.3 is necessary. -/
theorem Splits.hasNonzeroDiagonal {K ι : Type*} [Field K] {A : Matrix ι ι K} (h : Splits A) : HasNonzeroDiagonal A := by
  obtain ⟨k, l, rows, cols, det, per⟩ := h
  obtain ⟨π, hπ⟩ := hasNonzeroDiagonal_of_det_ne_zero det
  obtain ⟨ρ, -, hρ⟩ := exists_ne_zero_of_sum_ne_zero per
  refine ⟨rows.symm.trans ((π.sumCongr ρ.symm).trans cols), rows.forall_congr_right.1 ?_⟩
  rintro (r | r)
  · simpa using hπ r
  · simpa using prod_ne_zero_iff.1 hρ (ρ.symm r) (mem_univ _)

/-- With lists of three the triangle meets the hypothesis of Theorem 1.2. With lists of two its conditions cannot be met. -/
theorem triangle_lists :
    (∀ J : Finset (Fin 3), 2 * #J - 1 ≤ spareValues triangle (fun _ => {1, 2, 3}) J) ∧
      ¬ CanBeMet triangle 0 fun _ => {1, 2} := by
  refine ⟨fun J => ?_, ?_⟩
  · have := triangle_cancels.1.card_le_card_occurring J
    have three : #({1, 2, 3} : Finset ℚ) = 3 := by decide +kernel
    simp only [spareValues, three, sum_const, smul_eq_mul]
    omega
  · rintro ⟨y, hy, hne⟩
    have h₀ := hne 0
    have h₁ := hne 1
    have h₂ := hne 2
    simp [triangle, dotProduct, Fin.sum_univ_three] at h₀ h₁ h₂ hy
    rcases hy 0 with a | a <;> rcases hy 1 with b | b <;> rcases hy 2 with c | c <;> simp [a, b, c] at h₀ h₁ h₂

/-- Corollary 6.4 fails in characteristic 3. Three copies of the edge `{1, 2, 3}` have edge density 1, and the product
`(y₁ + y₂ - y₃)³` has Alon–Tarsi number 4. -/
theorem cube_in_characteristic_three : let A : Matrix (Fin 3) (Fin 3) (ZMod 3) := .of fun _ => ![1, 1, -1]
    (∀ e v, A e v ≠ 0) ∧ (∀ U : Finset (Fin 3), #{_e : Fin 3 | univ ⊆ U} ≤ #U) ∧
      (¬ HasMonomialDividing (∏ e, rowForm A e) fun _ => 2) ∧ HasMonomialDividing (∏ e, rowForm A e) fun _ => 3 := by
  intro A
  refine ⟨fun _ => (by decide : ∀ v, ![1, 1, (-1 : ZMod 3)] v ≠ 0), by decide, fun h => ?_, ?_⟩
  · obtain ⟨y, -, hne⟩ := h.exists_ne (fun e => e) (fun _ => univ) (by simp)
    exact hne (![1, 1, -1] ⬝ᵥ y) (mem_univ _) rfl
  · obtain ⟨d, hd⟩ := ne_zero_iff.1 (prod_ne_zero_iff.2 fun e (_ : e ∈ univ) (h : rowForm A e = 0) => by
      simpa [A, rowForm_eq_sum, Fin.sum_univ_three] using congrArg (eval ![1, 0, 0]) h)
    have : d.degree = 3 := by_contra fun h => hd ((isHomogeneous_prod_rowForm A univ).coeff_eq_zero h)
    exact ⟨d, hd, fun i => (d.le_degree i).trans_eq this⟩

/-- Four parallel edges can be oriented with no out-degree 2, by Corollary 6.2. In a triangle, where `d(v)/2 = 1`, the single
out-degree 1 cannot be avoided. -/
theorem orientation_examples :
    (∃ D, IsOrientation D (⟨fun _ => 0, fun _ => 1⟩ : Multigraph (Fin 2) (Fin 4)) ∧ ∀ v, outDegree D v ≠ 2) ∧
      ∀ D, IsOrientation D (⟨id, (· + 1)⟩ : Multigraph (Fin 3) (Fin 3)) → ∃ v, outDegree D v = 1 := by
  refine ⟨?_, fun ⟨tail, head⟩ => ?_⟩
  · obtain ⟨D, hD, h⟩ := forbidden_out_degrees (Fin 2) (Fin 4) ⟨fun _ => 0, fun _ => 1⟩ (fun _ => by simp) (fun _ => {2})
      fun v => .inr (by fin_cases v <;> simp [Multigraph.degree_eq] <;> norm_num)
    exact ⟨D, hD, fun v hv => h v (by simp [hv])⟩
  · unfold IsOrientation Multigraph.ends outDegree
    revert tail head
    decide +kernel

/-- On `K₃` the labels 1, 2, 3 are an additive coloring and the labels 1, 1, 2 are not. The degrees add up to 6. -/
theorem additive_examples : IsAdditiveColoring (⊤ : SimpleGraph (Fin 3)) ![1, 2, 3] ∧
    ¬ IsAdditiveColoring (⊤ : SimpleGraph (Fin 3)) ![1, 1, 2] ∧ #((⊤ : SimpleGraph (Fin 3)).interedges univ univ) = 6 := by
  unfold IsAdditiveColoring
  decide

/-- The four triples on four vertices meet the hypotheses of Corollaries 6.6 and 6.7, and equal weights give equal sums. -/
theorem hypergraph_example : let H : Fin 4 → Finset (Fin 4) := fun e => {e}ᶜ
    (∀ e, #(H e) = 3) ∧ H.Injective ∧ (∀ e, ∃ e' ≠ e, (H e ∩ H e').Nonempty) ∧
      (∀ u v, (∀ e, u ∈ H e ↔ v ∈ H e) → u = v) ∧ ∀ v, hyperSum H (fun _ => 1) v = 3 := by
  unfold hyperSum
  decide

/-- The variables and the rows of the triangle, as one family of six forms. -/
abbrev triangleFamily : Arrangement ℚ (Fin 3) (Fin 3 ⊕ Fin 3) where
  f := Sum.elim (fun i => Pi.single i 1) fun j => triangle j
  f_ne_zero := by decide +kernel
  spans := top_unique <| (Pi.basisFun ℚ (Fin 3)).span_eq.ge.trans <| Submodule.span_mono <|
    Set.range_subset_iff.2 fun i => ⟨.inl i, by simp⟩

attribute [local instance] triangleFamily in
/-- This family meets the hypotheses of Lemma 5.4 and of the identity (3.1). -/
theorem triangleFamily_canExchange : IsBasis (variableBasis : Finset (Fin 3 ⊕ Fin 3)) ∧
    CanExchange (variableBasis : Finset (Fin 3 ⊕ Fin 3)) (target 1 1) :=
  ⟨isBasis_variableBasis (A := triangle) rfl,
    canExchange_of_hall (A := triangle) rfl (by simpa using triangle_cancels.1.card_le_card_occurring)⟩

/-- Operators act on rational functions by differentiation. -/
theorem X_smul_ofPoly {K σ : Type*} [Field K] (i : σ) (p : MvPolynomial σ K) :
    (X i : DiffOp σ K) • ofPoly p = ofPoly (pderiv i p) := by
  rw [X_smul, partialDeriv_ofPoly]

end List123
