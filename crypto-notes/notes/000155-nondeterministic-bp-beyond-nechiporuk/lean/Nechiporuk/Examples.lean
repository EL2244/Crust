import Nechiporuk.TwoEqualWords
import Nechiporuk.Ceiling.BooleanInputs
import Shared.Algebra.MvPolynomial.Multilinear

/-!
# The definitions, tried out

Nothing else depends on this file.
-/

noncomputable section

namespace Nechiporuk

open Finset MvPolynomial Relation

/-! ## Two parallel edges compute OR as a nondeterministic program, and XOR as a parity program -/

/-- Two edges from the source to the sink, labelled by the two variables. -/
abbrev twoEdges : Network Bool where
  Node := Bool
  Edge := Bool
  source := false
  sink := true
  tail _ := false
  head _ := true
  label e := some (e, true)

theorem twoEdges_spec : twoEdges.Acyclic ∧ twoEdges.size = 2 ∧
    ∀ x, (twoEdges.Accepts x ↔ x false ∨ x true) ∧ (Odd (twoEdges.pathCount x) ↔ x false ≠ x true) := by
  have acyclic : twoEdges.Acyclic := Graph.acyclic_of_rank (G := twoEdges.toGraph) Bool.toNat fun _ => Nat.one_pos
  refine ⟨acyclic, by simp [Network.size_eq_sum], fun x => ?_⟩
  have sub := Network.acyclic_subgraph acyclic x
  have count : twoEdges.pathCount x = (x true).toNat + (x false).toNat :=
    (Network.pathCount_eq_walkSum (R := ℕ) sub).trans <| Network.walkSum_subgraph_unique sub (fun _ => 1)
      (bif · then 1 else (x true).toNat + (x false).toNat)
      (by cases h : x true <;> cases h' : x false <;> simp [h, h', filter_insert, filter_singleton]) _
  rw [Network.accepts_iff_pathCount_ne_zero sub, count]
  cases x true <;> cases x false <;> decide

/-! ## With the weights 1 and -1, the same two edges cancel -/

theorem twoEdges_cancel (x : Bool → Bool) :
    ArithmeticProgram.value (K := ℚ) ⟨twoEdges, twoEdges_spec.1, (bif · then 1 else -1)⟩ x =
      (x true).toNat - (x false).toNat :=
  Network.walkSum_subgraph_unique (R := ℚ) (Network.acyclic_subgraph twoEdges_spec.1 x) (bif · then 1 else -1)
    (bif · then 1 else (x true).toNat - (x false).toNat)
    (by cases h : x true <;> cases h' : x false <;> simp [h, h']) _

/-! ## A graph is acyclic if and only if no node can be reached from itself by one or more edges -/

theorem Graph.acyclic_iff (G : Graph) :
    G.Acyclic ↔ ∀ v, ¬ TransGen (fun a b => ∃ e, G.tail e = a ∧ G.head e = b) v v := by
  refine ⟨fun hG v cycle => ?_, fun h v p => ?_⟩
  · obtain ⟨u, reach, e, ends⟩ := TransGen.tail'_iff.1 cycle
    obtain ⟨p⟩ := Graph.nonempty_walk_iff.2 reach
    exact p.cons_ne_nil ⟨e, ends⟩ (hG _ _)
  · obtain _ | ⟨p, e⟩ := p
    exacts [rfl, (h v (.tail' (Graph.nonempty_walk_iff.1 ⟨p⟩) ⟨e.1, e.2⟩)).elim]

/-! ## Two equal words can be found by comparing all pairs, with O(n² / log n) edges -/

theorem twoEqualWords_iff {b : ℕ} (x : Fin (2 ^ b) × Fin (2 * b) → Bool) :
    twoEqualWords b x ↔ ¬ Function.Injective fun j i => x (j, i) := by
  simp [twoEqualWords, Function.not_injective_iff, _root_.funext_iff, and_comm]

open Classical in
theorem NBP_twoEqualWords_le (b : ℕ) : NBP (twoEqualWords b) ≤ (2 ^ b) ^ 2 * (8 * b) := by
  let Pair := {p : Fin (2 ^ b) × Fin (2 ^ b) // p.1 ≠ p.2}
  let agree (p : Pair) (n : ℕ) : Counts (Fin (2 ^ b) × Fin (2 * b)) Unit := fun x _ =>
    if ∀ i : Fin (2 * b), i < n → x (p.1.1, i) = x (p.1.2, i) then 1 else 0
  have compare (p : Pair) (n : ℕ) (hn : n ≤ 2 * b) : Builds {1} {agree p n} (n * 4) := by
    induction n with
    | zero => exact (Builds.of_mem (Set.mem_singleton 1)).congr fun x => funext fun _ => by simp [agree]
    | succ n ih =>
      have step := ((Readable.bit (p.1.2, (⟨n, hn⟩ : Fin (2 * b)))).inTree (Set.mem_singleton (agree p n))).trans
        ((Readable.bit (p.1.1, (⟨n, hn⟩ : Fin (2 * b)))).outTree _ Set.mem_range_self)
      refine (((ih (by omega)).trans step).mono (by omega)).congr fun x => funext fun _ => ?_
      simp only [agree, ite_apply, Pi.zero_apply, ← ite_and]
      refine if_congr ⟨fun h i hi => ?_, fun h => ⟨(h _ n.lt_succ_self).symm, fun i hi => h i (by omega)⟩⟩ rfl rfl
      obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      exacts [h.2 i lt, h.1.symm]
  obtain ⟨G, acyclic, size, count⟩ :=
    ((Builds.range fun p => compare p _ le_rfl).trans (.sum Set.mem_range_self)).exists_program
  refine (NBP_le acyclic fun x => ?_).trans (size.trans ?_)
  · rw [G.accepts_iff_pathCount_ne_zero (G.acyclic_subgraph acyclic x), count]
    simp [agree, twoEqualWords, Pair]
  · have : Fintype.card Pair ≤ (2 ^ b) ^ 2 := (Fintype.card_subtype_le _).trans (by simp [sq])
    calc _ ≤ (2 ^ b) ^ 2 * (2 * b * 4) := by rw [add_zero]; gcongr
      _ = _ := by ring

/-! ## The 2 × 2 determinant has a program with four occurrences -/

/-- Four edges compute X₀₀X₁₁ + c X₀₁X₁₀, which is the determinant only with the right sign. -/
theorem determinant_two (K : Type) [Field K] {c : K} (hc : c ≠ 0) :
    ∃ P : AlgebraicProgram K (Fin 2 × Fin 2), P.occurrences = 4 ∧
      P.polynomial = X (0, 0) * X (1, 1) + C c * X (0, 1) * X (1, 0) ∧ (P.polynomial = (genericMatrix K 2).det ↔ c = -1) := by
  let P : AlgebraicProgram K (Fin 2 × Fin 2) :=
    { Node := Fin 4, Edge := Fin 4, source := 0, sink := 3, tail := ![0, 1, 0, 2], head := ![1, 3, 2, 3], constant := 0
      coefficient := ![.single (0, 0) 1, .single (1, 1) 1, .single (0, 1) c, .single (1, 0) 1]
      acyclic := Graph.acyclic_of_rank (α := Fin 4) id (by decide) }
  have value : P.polynomial = X (0, 0) * X (1, 1) + C c * X (0, 1) * X (1, 0) := by
    refine P.acyclic.walkSum_unique ![_, X (1, 1), X (1, 0), 1] (fun u : Fin 4 => ?_) (0 : Fin 4)
    fin_cases u <;> simp [P, Fin.sum_univ_four, AlgebraicProgram.label, sumSMulX, smul_eq_C_mul]
  refine ⟨P, by simp [P, AlgebraicProgram.occurrences, Fin.sum_univ_four, Finsupp.support_single_ne_zero _ hc], value, ?_⟩
  rw [value, Matrix.det_fin_two]
  exact ⟨fun h => by simpa using congrArg (eval fun e => if e.1 = e.2 then 0 else 1) h,
    by rintro rfl; simp [sub_eq_add_neg]⟩

/-! ## The k × k determinant has a program with O(k⁴) edges, each with at most one variable -/

/-- Bird's recurrence for the determinant, which Mathlib proves for arrays. -/
private theorem det_eq_iterate {R : Type} [CommRing R] {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) R) :
    A.det = (-1) ^ k * (BirdDet.Spec.stepEntry A)^[k] A 0 0 := by
  let a : Array R := .ofFn fun p : Fin ((k + 1) * (k + 1)) => A p.divNat p.modNat
  have lt (i j : Fin (k + 1)) : (k + 1) * i + j < (k + 1) * (k + 1) := by nlinarith [i.2, j.2]
  have get (i j : Fin (k + 1)) : BirdDet.get (k + 1) a i j = A i j := by
    simp [BirdDet.get, a, lt, Fin.divNat, Fin.modNat, Nat.mul_add_div, Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2]
  have sumFrom (f : ℕ → R) (n : ℕ) : BirdDet.sumFrom (k + 1) n f = ∑ l : Fin (k + 1) with n ≤ l.val, f l := by
    induction n using BirdDet.sumFrom_induct (k + 1) with
    | step n lt ih =>
      rw [BirdDet.sumFrom_step _ _ _ lt, ih,
        ← sum_insert (a := (⟨n, lt⟩ : Fin (k + 1))) (f := fun l => f l.val) (by simp)]
      exact sum_congr (by ext l; simp [Fin.ext_iff]; omega) fun _ _ => rfl
    | stop n ge => rw [BirdDet.sumFrom_stop _ _ _ ge, sum_eq_zero fun l hl => by simp at hl; omega]
  have iterate (t : ℕ) (i j : Fin (k + 1)) :
      (BirdDet.stepEntry (k + 1) a)^[t] (BirdDet.get (k + 1) a) i j = (BirdDet.Spec.stepEntry A)^[t] A i j := by
    induction t generalizing i j with
    | zero => exact get i j
    | succ t ih =>
      simp only [Function.iterate_succ_apply', BirdDet.stepEntry_eq, BirdDet.Spec.stepEntry_eq, sumFrom, ih, get,
        Matrix.of_apply]
      have later : ({l | i.val + 1 ≤ l.val} : Finset (Fin (k + 1))) = Ioi i := by ext; simp
      rw [later]
  have same : Matrix.ofArray a (by simp [a]) = A := by
    ext i j
    rw [← get]
    simp [Matrix.ofArray, BirdDet.get, a, lt]
  rw [← same, BirdDet.det_eq_birdDet, BirdDet.birdDet_succ, same]
  exact congrArg _ (iterate k 0 0)

/-- The program follows Bird's recurrence. -/
theorem determinant_upper_bound (K : Type) [Field K] {k : ℕ} (hk : 0 < k) :
    ∃ P : AlgebraicProgram K (Fin k × Fin k), P.polynomial = (genericMatrix K k).det ∧
      Fintype.card P.Edge ≤ 2 * k ^ 4 ∧ (∀ e, #(P.coefficient e).support ≤ 1) ∧ P.occurrences ≤ 2 * k ^ 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk
  let I := Fin (k + 1)
  let F (t : ℕ) := (BirdDet.Spec.stepEntry (genericMatrix K (k + 1)))^[t] (genericMatrix K (k + 1))
  -- The node (t, i, j) computes the entry (i, j) of the t-th matrix in the recurrence.
  let P : AlgebraicProgram K (I × I) :=
    { Node := Bool ⊕ I × I × I, Edge := Unit ⊕ (I × I) ⊕ Fin k × I × I × I × Bool, source := .inl true, sink := .inl false
      tail := Sum.elim (fun _ => .inl true) <| Sum.elim (fun e => .inr (0, e)) fun (t, i, j, _) => .inr (t.succ, i, j)
      head := Sum.elim (fun _ => .inr (.last k, 0, 0)) <| Sum.elim (fun _ => .inl false) fun (t, i, _, l, c) =>
        .inr (t.castSucc, bif c then l else i, l)
      constant := Sum.elim (fun _ => (-1) ^ k) 0
      coefficient := Sum.elim 0 <| Sum.elim (.single · 1) fun (_, i, j, l, c) =>
        if i < l then bif c then .single (i, j) (-1) else .single (l, j) 1 else 0
      acyclic := Graph.acyclic_of_rank (α := ℕ) (Sum.elim (bif · then 0 else k + 2) fun v => k + 1 - v.1) <| by
        rintro (_ | _ | ⟨t, _⟩) <;> simp <;> omega }
  have edges : Fintype.card P.Edge ≤ 2 * (k + 1) ^ 4 := by
    have : Fintype.card P.Edge = 1 + ((k + 1) * (k + 1) + k * ((k + 1) * ((k + 1) * ((k + 1) * 2)))) := by
      simp [P, I]
    rw [this]; ring_nf; omega
  have one (e) : #(P.coefficient e).support ≤ 1 := by
    obtain _ | _ | ⟨_, i, j, l, _ | _⟩ := e <;> simp only [P, Sum.elim_inl, Sum.elim_inr] <;>
      (try split_ifs) <;> simp [Finsupp.support_single_ne_zero]
  refine ⟨P, ?_, edges, one, (sum_le_card_nsmul _ _ 1 fun e _ => one e).trans (by simpa using edges)⟩
  refine (P.acyclic.walkSum_unique
    (Sum.elim (bif · then (-1) ^ k * F k 0 0 else 1) fun v => F v.1 v.2.1 v.2.2) ?_ (.inl true)).trans (det_eq_iterate _).symm
  rintro ((_ | _) | ⟨t, i, j⟩)
  · simp [P, Fintype.sum_sum_type]
  · simp [P, Fintype.sum_sum_type, AlgebraicProgram.label]
  induction t using Fin.cases with
  | zero => simp [P, F, I, Fintype.sum_sum_type, AlgebraicProgram.label, sumSMulX]
  | succ t =>
    simp [P, F, I, Fintype.sum_sum_type, Fintype.sum_prod_type, AlgebraicProgram.label, sumSMulX, (Fin.succ_ne_zero _).symm,
      Function.iterate_succ_apply', BirdDet.Spec.stepEntry_eq, ite_and, apply_ite]
    simp [← sum_filter, filter_lt_eq_Ioi, sum_add_distrib, mul_sum, mul_comm]

/-! ## A sum of products of distinct variables is multilinear -/

theorem isMultilinear_sumOfProducts {ι : Type} (K : Type) [Field K] (formula : List (Finset ι)) :
    (sumOfProducts K formula).IsMultilinear := by
  induction formula with
  | nil => simpa [sumOfProducts] using isMultilinear_C (σ := ι) (0 : K)
  | cons S formula ih => exact (isMultilinear_prod_X S).add ih

/-! ## A triangle is a clique of three vertices -/

theorem triangle_iff {k : ℕ} (x : {e : Fin k × Fin k // e.1 < e.2} → Bool) :
    triangle k x ↔ ¬ (SimpleGraph.fromRel fun u v => ∃ h : u < v, x ⟨(u, v), h⟩).CliqueFree 3 := by
  rw [SimpleGraph.CliqueFree, not_forall]
  simp only [not_not, SimpleGraph.is3Clique_iff, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨u, v, w, uv, vw, a, b, c⟩
    exact ⟨_, u, v, w, ⟨uv.ne, .inl ⟨uv, a⟩⟩, ⟨(uv.trans vw).ne, .inl ⟨_, c⟩⟩, ⟨vw.ne, .inl ⟨vw, b⟩⟩, rfl⟩
  · -- The three vertices come in one of six orders.
    rintro ⟨_, u, v, w, ⟨-, ⟨_, a⟩ | ⟨_, a⟩⟩, ⟨-, ⟨_, b⟩ | ⟨_, b⟩⟩, ⟨-, ⟨_, c⟩ | ⟨_, c⟩⟩, -⟩ <;> first
      | omega
      | exact ⟨_, _, _, _, _, a, b, c⟩ | exact ⟨_, _, _, _, _, a, c, b⟩ | exact ⟨_, _, _, _, _, b, a, c⟩
      | exact ⟨_, _, _, _, _, b, c, a⟩ | exact ⟨_, _, _, _, _, c, a, b⟩ | exact ⟨_, _, _, _, _, c, b, a⟩

/-! ## The paper's conditions on the source and the sink cost nothing -/

namespace Network

variable {ι : Type} (G : Network ι)

/-- A new source and a new sink, joined to the old ones by unlabelled edges. -/
abbrev withTerminals : Network ι where
  Node := G.Node ⊕ Bool
  Edge := G.Edge ⊕ Bool
  source := .inr false
  sink := .inr true
  tail := Sum.elim (.inl ∘ G.tail) (bif · then .inl G.sink else .inr false)
  head := Sum.elim (.inl ∘ G.head) (bif · then .inr true else .inl G.source)
  label := Sum.elim G.label fun _ => none

private def extendRank (rank : G.Node → ℕ) : G.Node ⊕ Bool → ℕ :=
  Sum.elim (rank · + 1) (bif · then rank G.sink + 2 else 0)

theorem accepts_withTerminals (x : ι → Bool) : G.withTerminals.Accepts x ↔ G.Accepts x := by
  simp only [accepts_iff_reachable]
  refine ⟨ReflTransGen.lift' (Sum.elim id (bif · then G.sink else G.source)) ?_ _ _, fun h => ?_⟩
  · rintro _ _ ⟨e | _ | _, consistent, rfl, rfl⟩
    exacts [.single ⟨e, consistent, rfl, rfl⟩, .refl, .refl]
  · refine .head ⟨.inr false, trivial, rfl, rfl⟩ (.tail (ReflTransGen.lift Sum.inl ?_ _ _ h) ⟨.inr true, trivial, rfl, rfl⟩)
    rintro _ _ ⟨e, consistent, rfl, rfl⟩
    exact ⟨.inl e, consistent, rfl, rfl⟩

theorem size_withTerminals : G.withTerminals.size = G.size := by
  simp only [size_eq_sum]
  exact Fintype.sum_sum_type _

theorem acyclic_withTerminals (hG : G.Acyclic) : G.withTerminals.Acyclic :=
  have ⟨rank, increases⟩ := hG.exists_rank
  Graph.acyclic_of_rank (G := G.withTerminals.toGraph) (G.extendRank rank) (by simp [extendRank, increases])

variable {G} {x : ι → Bool}

theorem acyclic_subgraph_withTerminals (hG : (G.subgraph x).Acyclic) : (G.withTerminals.subgraph x).Acyclic := by
  obtain ⟨rank, increases⟩ := hG.exists_rank
  refine Graph.acyclic_of_rank (G := G.withTerminals.subgraph x) (G.extendRank rank) ?_
  rintro ⟨e | _ | _, consistent⟩
  exacts [Nat.succ_lt_succ (increases ⟨e, consistent⟩), Nat.succ_pos _, Nat.lt_succ_self _]

/-- If the two new edges have the weight 1, then the sum over the accepting paths is unchanged. -/
theorem pathSum_withTerminals {R : Type} [CommSemiring R] (hG : (G.subgraph x).Acyclic) (w : G.Edge ⊕ Bool → R)
    (one : ∀ b, w (.inr b) = 1) :
    (G.withTerminals.subgraph x).pathSum (fun e => w e) = (G.subgraph x).pathSum fun e => w (.inl e) := by
  classical
  let sum (u : G.Node) : R := (G.subgraph x).walkSum (fun e => w (.inl e)) u G.sink
  have recurrence (u) : sum u = (if u = G.sink then 1 else 0) +
      ∑ e, if Consistent x (G.label e) then (if G.tail e = u then w (.inl e) * sum (G.head e) else 0) else 0 :=
    (hG.walkSum_eq _ _ _).trans (congrArg _ (sum_subgraph fun e => if G.tail e = u then w (.inl e) * sum (G.head e) else 0))
  refine walkSum_subgraph_unique (acyclic_subgraph_withTerminals hG) w (Sum.elim sum (bif · then 1 else sum G.source)) ?_
    (.inr false)
  rintro (u | _ | _)
  · refine (recurrence u).trans ?_
    simp [one, eq_comm (a := u), add_comm]
    exact congrArg _ (sum_congr rfl fun e _ => by by_cases h : Consistent x (G.label e) <;> simp [h])
  all_goals simp [one]

theorem exists_proper_terminals (G : Network ι) : ∃ G' : Network ι,
    G'.source ≠ G'.sink ∧ (∀ e, G'.head e ≠ G'.source ∧ G'.tail e ≠ G'.sink) ∧ G'.size = G.size ∧ (G.Acyclic → G'.Acyclic) ∧
    ∀ x, (G'.Accepts x ↔ G.Accepts x) ∧
      ((G.subgraph x).Acyclic → (G'.subgraph x).Acyclic ∧ G'.pathCount x = G.pathCount x) := by
  refine ⟨G.withTerminals, by simp, by simp, G.size_withTerminals, G.acyclic_withTerminals,
    fun x => ⟨G.accepts_withTerminals x, fun hG => ?_⟩⟩
  have hG' := acyclic_subgraph_withTerminals hG
  exact ⟨hG', ((pathCount_eq_walkSum (R := ℕ) hG').trans (pathSum_withTerminals hG (fun _ => 1) fun _ => rfl)).trans
    (pathCount_eq_walkSum (R := ℕ) hG).symm⟩

end Network

theorem ArithmeticProgram.exists_proper_terminals {K ι : Type} [Field K] (P : ArithmeticProgram K ι) :
    ∃ P' : ArithmeticProgram K ι,
      P'.source ≠ P'.sink ∧ (∀ e, P'.head e ≠ P'.source ∧ P'.tail e ≠ P'.sink) ∧ P'.size = P.size ∧ P'.value = P.value :=
  ⟨⟨P.withTerminals, P.acyclic_withTerminals P.acyclic, Sum.elim P.weight 1⟩, by simp, by simp, P.size_withTerminals,
    funext fun x => P.pathSum_withTerminals (P.acyclic_subgraph P.acyclic x) (Sum.elim P.weight 1) fun _ => rfl⟩

/-! ## Programs whose nodes query the variables

In another common model the labelled edges that leave a node all read one variable, and the size is the number of nodes that
read a variable. Such a program becomes one of ours with two labelled edges for each of these nodes. So the lower bounds for
nondeterministic, parity and arithmetic programs carry over up to a factor of two. -/

theorem Network.exists_size_eq_two_mul_nodes {ι : Type} (G : Network ι) (hG : G.Acyclic) (var : G.Node → ι)
    (queries : ∀ e i b, G.label e = some (i, b) → i = var (G.tail e)) :
    ∃ G' : Network ι, G'.Acyclic ∧ G'.size = 2 * (G.tail '' {e | G.label e ≠ none}).ncard ∧
      (∀ x, (G'.Accepts x ↔ G.Accepts x) ∧ G'.pathCount x = G.pathCount x) ∧
      ∀ (K : Type) [Field K] (w : G.Edge → K), ∃ w' : G'.Edge → K,
        ∀ x, (G'.subgraph x).pathSum (fun e => w' e) = (G.subgraph x).pathSum fun e => w e := by
  classical
  let Answer := G.tail '' {e | G.label e ≠ none} × Bool
  let G' : Network ι :=
    { Node := G.Node ⊕ G.Node × Bool, Edge := Answer ⊕ G.Edge, source := .inl G.source, sink := .inl G.sink
      tail := Sum.elim (fun a => .inl a.1) fun e => (G.label e).elim (.inl (G.tail e)) fun l => .inr (G.tail e, l.2)
      head := Sum.elim (fun a => .inr (a.1, a.2)) fun e => .inl (G.head e)
      label := Sum.elim (fun a => some (var a.1, a.2)) fun _ => none }
  obtain ⟨rank, increases⟩ := hG.exists_rank
  have hG' : G'.Acyclic := Graph.acyclic_of_rank (G := G'.toGraph) (Sum.elim (2 * rank ·) (2 * rank ·.1 + 1)) <| by
    rintro (a | e)
    · exact Nat.lt_succ_self _
    · have := increases e
      cases h : G.label e <;> simp [G', h] <;> omega
  have sum {R : Type} [CommSemiring R] (w : G.Edge → R) (w' : G'.Edge → R) (new : ∀ a, w' (.inl a) = 1)
      (old : ∀ e, w' (.inr e) = w e) (x) :
      (G'.subgraph x).pathSum (fun e => w' e) = (G.subgraph x).pathSum fun e => w e := by
    let passing (e : G.Edge) : R := if Consistent x (G.label e) then w e else 0
    let paths (u : G.Node) : R := G.walkSum passing u G.sink
    refine .trans ?_ (walkSum_subgraph hG w _ _).symm
    refine walkSum_subgraph_unique (acyclic_subgraph hG' x) w' (Sum.elim paths fun a =>
      ∑ e, if G.tail e = a.1 ∧ (G.label e).map (·.2) = some a.2 then w e * paths (G.head e) else 0) ?_ (.inl G.source)
    rintro (u | ⟨u, c⟩)
    · refine (hG.walkSum_eq passing u G.sink).trans ?_
      rw [Fintype.sum_sum_type]
      simp only [G', new, old, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, mul_sum, ite_sum_zero]
      rw [sum_comm, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun e _ => ?_)
      obtain h | ⟨⟨i, b⟩, h⟩ := (G.label e).eq_none_or_eq_some
      · simp [h, passing, paths]
      obtain rfl := queries e i b h
      rw [Fintype.sum_eq_single (⟨_, e, by simp [h], rfl⟩, b)]
      · simp [h, passing, paths]
      · rintro ⟨⟨v, hv⟩, c⟩ ne
        have : ¬ (G.tail e = v ∧ b = c) := by rintro ⟨rfl, rfl⟩; exact ne rfl
        simp [h, this]
    · rw [Fintype.sum_sum_type]
      simp only [G', old, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false, sum_const_zero, zero_add]
      exact sum_congr rfl fun e _ => by cases G.label e <;> simp
  refine ⟨G', hG', ?_, fun x => ?_, fun K _ w => ⟨Sum.elim 1 w, sum w _ (fun _ => rfl) fun _ => rfl⟩⟩
  · rw [size_eq_sum, Fintype.sum_sum_type]
    simp [G', Answer, ← Nat.card_coe_set_eq, mul_comm]
  have sub := acyclic_subgraph hG x
  have sub' := acyclic_subgraph hG' x
  have count : G'.pathCount x = G.pathCount x := (pathCount_eq_walkSum (R := ℕ) sub').trans <|
    (sum (fun _ => 1) (fun _ => 1) (fun _ => rfl) (fun _ => rfl) x).trans (pathCount_eq_walkSum (R := ℕ) sub).symm
  exact ⟨by rw [accepts_iff_pathCount_ne_zero sub, accepts_iff_pathCount_ne_zero sub', count], count⟩

/-! ## Cycles can be unrolled: NBP ≤ RS², and connectivity has a program of size k³ -/

/-- One copy of the network for each node at which a labelled edge ends. -/
theorem Network.NBP_le_mul_size {ι : Type} (G : Network ι) :
    NBP G.Accepts ≤ (G.head '' {e | G.label e ≠ none}).ncard * G.size := by
  classical
  set ends := G.head '' {e | G.label e ≠ none}
  let Free := ReflTransGen fun u v => ∃ e, G.label e = none ∧ G.tail e = u ∧ G.head e = v
  -- Each round first follows unlabelled edges, and then takes one more edge or none.
  let G' : Network ι :=
    { Node := Fin (ends.ncard + 1) × G.Node × Bool, source := (0, G.source, false), sink := (.last _, G.sink, true)
      Edge := Fin (ends.ncard + 1) × {p : G.Node × G.Node // Free p.1 p.2} ⊕ Fin ends.ncard × (G.Edge ⊕ G.Node)
      tail := Sum.elim (fun (t, p) => (t, p.1.1, false)) fun (t, e) => (t.castSucc, e.elim G.tail id, true)
      head := Sum.elim (fun (t, p) => (t, p.1.2, true)) fun (t, e) => (t.succ, e.elim G.head id, false)
      label := Sum.elim (fun _ => none) fun (_, e) => e.elim G.label fun _ => none }
  have acyclic : G'.Acyclic := Graph.acyclic_of_rank (G := G'.toGraph) (fun v => 2 * v.1.val + v.2.2.toNat) <| by
    rintro (_ | _) <;> simp [G'] <;> omega
  refine (NBP_le acyclic fun x => ?_).trans_eq <| by
    rw [size_eq_sum, size_eq_sum, Fintype.sum_sum_type, Fintype.sum_prod_type (α₁ := Fin _) (α₂ := G.Edge ⊕ _)]
    simp [G', Fintype.sum_sum_type, -sum_boole]
    exact Fin.sum_const _ (∑ e, if (G.label e).isSome then 1 else 0)
  simp only [accepts_iff_reachable]
  refine ⟨ReflTransGen.lift' (fun v : G'.Node => v.2.1) ?_ _ _, fun accepts => ?_⟩
  · rintro _ _ ⟨⟨t, p⟩ | ⟨t, e | u⟩, consistent, rfl, rfl⟩
    exacts [ReflTransGen.mono (fun _ _ ⟨e, h, ends⟩ => ⟨e, h ▸ trivial, ends⟩) _ _ p.2, .single ⟨e, consistent, rfl, rfl⟩, .refl]
  let reached (t) := {v | ReflTransGen (fun a b => ∃ e, Consistent x (G'.label e) ∧ G'.tail e = a ∧ G'.head e = b)
    G'.source (t, v, true)}
  have next (t : Fin ends.ncard) (e : G.Edge ⊕ G.Node) (consistent : Consistent x (e.elim G.label fun _ => none))
      (h : e.elim G.tail id ∈ reached t.castSucc) : e.elim G.head id ∈ reached t.succ :=
    (h.tail ⟨.inr (t, e), consistent, rfl, rfl⟩).tail ⟨.inl (_, ⟨(_, _), .refl⟩), trivial, rfl, rfl⟩
  have start (t) : G.source ∈ reached t := by
    induction t using Fin.induction with
    | zero => exact .single ⟨.inl (_, ⟨(_, _), .refl⟩), trivial, rfl, rfl⟩
    | succ t ih => exact next t (.inr _) trivial ih
  -- Until the sink is reached, some labelled edge leads to a new node.
  have new (t) (h : G.sink ∉ reached t) :
      ∃ e, Consistent x (G.label e) ∧ G.tail e ∈ reached t ∧ G.head e ∈ ends \ reached t := by
    by_contra! closed
    refine h ?_
    clear h
    generalize G.sink = v at accepts
    induction accepts with
    | refl => exact start t
    | tail _ last ih =>
      obtain ⟨e, consistent, rfl, rfl⟩ := last
      by_cases free : G.label e = none
      · obtain same | ⟨_, before, ⟨_, p⟩ | _, -, rfl, same⟩ := ih.cases_tail <;> simp [G'] at same
        obtain ⟨rfl, same⟩ := same
        exact before.tail ⟨.inl (_, ⟨(_, G.head e), p.2.tail ⟨e, free, same.symm, rfl⟩⟩), trivial, rfl, rfl⟩
      · exact not_not.1 fun out => closed e consistent ih ⟨⟨e, free, rfl⟩, out⟩
  have grows (t) (h : G.sink ∉ reached t) : t.val ≤ (ends ∩ reached t).ncard := by
    induction t using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have sub : reached t.castSucc ⊆ reached t.succ := fun v => next t (.inr v) trivial
      obtain ⟨e, consistent, before, isEnd, out⟩ := new _ (mt (@sub _) h)
      exact (ih (mt (@sub _) h)).trans_lt <| Set.ncard_lt_ncard
        ⟨Set.inter_subset_inter_right _ sub, fun back => out (back ⟨isEnd, next t (.inl e) consistent before⟩).2⟩
  by_contra h
  obtain ⟨e, -, -, isEnd, out⟩ := new (.last _) h
  exact (grows (.last _) h).not_gt (Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun back => out (back isEnd).2⟩)

theorem NBP_le_RS_sq {ι : Type} [Fintype ι] (f : BooleanFunction ι) : NBP f ≤ RS f ^ 2 := by
  obtain ⟨G, computes, size⟩ := ((least_sizes_are_attained ℚ ι).1 f).1
  obtain rfl : G.Accepts = f := funext fun x => propext (computes x)
  rw [← size, sq]
  exact G.NBP_le_mul_size.trans (Nat.mul_le_mul_right _ (Set.ncard_image_le (Set.toFinite _)))

theorem NBP_connectivity_le {k : ℕ} (hk : 0 < k) : NBP (connectivity k) ≤ k ^ 3 := by
  let G : Network (Fin k × Fin k) :=
    { Node := Fin k, Edge := Fin k × Fin k, source := ⟨0, hk⟩, sink := ⟨k - 1, by omega⟩, tail := (·.1), head := (·.2)
      label := fun e => some (e, true) }
  have computes : G.Accepts = connectivity k := funext fun x => propext <| by
    have arcs : (fun u v => ∃ e, Consistent x (G.label e) ∧ G.tail e = u ∧ G.head e = v) = fun u v => x (u, v) = true := by
      ext; simp [G]
    rw [Network.accepts_iff_reachable, arcs]
    exact ⟨fun h => ⟨_, _, rfl, rfl, h⟩, fun ⟨⟨_, _⟩, ⟨_, _⟩, rfl, rfl, h⟩ => h⟩
  calc _ ≤ _ := computes ▸ G.NBP_le_mul_size
    _ ≤ k * (k * k) := Nat.mul_le_mul ((Set.ncard_le_card _).trans (by simp [G])) (by simp [Network.size_eq_sum, G])
    _ = _ := by ring

/-! ## The quantities that the method measures are large for two equal words, so its ceiling is reached -/

section Method

variable {K ι S : Type} [Field K] [Fintype ι] [Fintype S] {f : BooleanFunction ι} {Y : Set ι} {r : ℕ}

/-- The cover number is that of a cover. -/
theorem hasCover_coverNumber (f : BooleanFunction ι) (Y : Set ι) (r : ℕ) : HasCover f Y r (coverNumber f Y r) :=
  Nat.sInf_mem (s := {N | HasCover f Y r N})
    ⟨_, hasCover_of_family (fun ρ => {ρ}) (fun ρ => {y | ∀ j, f (combine Y ρ (y j))}) (by simp)⟩

/-- If each subfunction is the only one to accept its list, then M_r contains a diagonal matrix. -/
theorem card_le_of_diagonal [DecidableEq ι] {P : (ι → Bool) → K} (computes : ∀ x, P x ≠ 0 ↔ f x) (ρ : S → ι → Bool)
    (y : S → Fin r → ι → Bool) (diagonal : ∀ s s', (∀ j, f (combine Y (ρ s) (y s' j))) ↔ s = s') :
    Fintype.card S ≤ (productMatrix P Y r).rank ∧ Fintype.card S ≤ coverNumber f Y r := by
  have entry (s s') : productMatrix P Y r (ρ s) (y s') ≠ 0 ↔ s = s' := by
    simp only [productMatrix, Matrix.of_apply, prod_ne_zero_iff, mem_univ, true_implies, computes, diagonal]
  constructor
  · have independent : LinearIndependent K fun s => (productMatrix P Y r).col (y s) :=
      Fintype.linearIndependent_iff.2 fun c zero s => by
        have row := congrFun zero (ρ s)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply] at row
        rw [Fintype.sum_eq_single s fun s' ne => by rw [not_not.1 (mt (entry s s').1 ne.symm), mul_zero]] at row
        exact (mul_eq_zero.1 row).resolve_right ((entry s s).2 rfl)
    rw [Matrix.rank_eq_finrank_span_cols, ← finrank_span_eq_card independent]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range y _))
  · obtain ⟨rows, columns, cover⟩ := hasCover_coverNumber f Y r
    choose i row column using fun s => (cover _ _).1 ((diagonal s s).2 rfl)
    simpa using Fintype.card_le_of_injective i fun s s' same =>
      (diagonal s s').1 ((cover _ _).2 ⟨i s, row s, same ▸ column s'⟩)

/-- With one word as the block, the rank and the cover number are at least the number of sets of m - 1 words. -/
theorem choose_le_rank_twoEqualWords {b : ℕ} {P : (Fin (2 ^ b) × Fin (2 * b) → Bool) → K}
    (computes : ∀ x, P x ≠ 0 ↔ twoEqualWords b x) (j : Fin (2 ^ b)) :
    (2 ^ (2 * b)).choose (2 ^ b - 1) ≤ (productMatrix P {v | v.1 = j} (2 ^ b - 1)).rank ∧
      (2 ^ (2 * b)).choose (2 ^ b - 1) ≤ coverNumber (twoEqualWords b) {v | v.1 = j} (2 ^ b - 1) := by
  let Sets := {S : Finset (Word (2 * b)) // #S = 2 ^ b - 1}
  choose ρ accepts using fun S : Sets => exists_subfunction_mem j S.2
  let member (S : Sets) : Fin (2 ^ b - 1) ≃ S.1 := Fintype.equivOfCardEq (by simp [S.2])
  have bound := card_le_of_diagonal (Y := {v | v.1 = j}) computes ρ (fun S i v => (member S i).1 v.2) fun S S' =>
    ⟨fun all => ?_, by rintro rfl i; exact (accepts S _).2 (coe_mem _)⟩
  · simpa [Sets] using bound
  · have sub : S'.1 ⊆ S.1 := fun y hy => by simpa using (accepts S _).1 (all ((member S').symm ⟨y, hy⟩))
    exact Subtype.ext (eq_of_subset_of_card_le sub (by rw [S.2, S'.2])).symm

/-- The space 𝒱_r has finite dimension, which is at least the rank of M_r for the values of the polynomial on bits. -/
theorem rank_le_finrank_productSpace [DecidableEq ι] (f : MvPolynomial ι K) (Y : Set ι) (hr : 1 ≤ r) :
    FiniteDimensional K (productSpace f Y r) ∧
      (productMatrix (fun x => eval (cubePoint x) f) Y r).rank ≤ Module.finrank K (productSpace f Y r) := by
  obtain ⟨P, rfl⟩ := (least_sizes_are_attained K ι).2.2 f
  have finite := (dimension_bound K ι P Y r hr).1
  let values : MvPolynomial ι K →ₗ[K] (ι → Bool) → K := .pi fun ρ => (aeval (cubePoint ρ)).toLinearMap
  refine ⟨finite, le_trans ?_ (Submodule.finrank_map_le values _)⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  refine Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun y => ?_))
  refine ⟨_, Submodule.subset_span ⟨fun j => cubePoint (y j), rfl⟩, funext fun ρ => ?_⟩
  simp only [values, LinearMap.pi_apply, AlgHom.toLinearMap_apply, map_prod, aeval_bind₁, productMatrix, Matrix.col_apply,
    Matrix.of_apply]
  refine prod_congr rfl fun j _ => congrArg (eval · P.polynomial) (funext fun i => ?_)
  by_cases h : i ∈ Y <;> simp [combine_apply, h, cubePoint]

end Method

end Nechiporuk
