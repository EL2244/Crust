import MatrixMortality.Background.Computing

/-!
# Tests of the definitions

An undecidability theorem could hold for a bad reason, if the algorithms could not read their inputs. So this file
proves that an algorithm can recover from an input the natural numbers that write it down, and that the problem of
Theorem 1.1 is decidable for the empty set `S`. It also proves that each of the problems is computably enumerable: some
algorithm halts exactly on the instances whose answer is yes.
-/

namespace MatrixMortality

open Complexity Relation Matrix

/-! ## The inputs can be read -/

theorem computable_int : Computable fun k : ℤ => (k.toNat, (-k).toNat) := TuringComputable.computable (by computable)

theorem computable_rat : Computable fun x : ℚ => (x.num, x.den) := Rat.computable_num_den

theorem computable_point : Computable toOption := Computable.encode_iff.1 .encode

theorem computable_entry {n : ℕ} {R : Type} [Primcodable R] (i j : Fin n) : Computable fun A : Mat n R => A i j :=
  have rows : Computable fun A : Mat n R => fun i j => A i j := Computable.encode_iff.1 .encode
  Computable.fin_app.comp (Computable.fin_app.comp rows (.const i)) (.const j)

/-! ## Small instances -/

/-- Nonsingular matrices, or none at all, are not mortal. -/
theorem not_mortal_of_det_ne_zero {S : Set (Mat 2 ℤ)} (nonsingular : ∀ A ∈ S, A.det ≠ 0) : ¬Mortal S := fun mortal =>
  Subsemigroup.closure_induction (p := fun A _ => A.det ≠ 0) nonsingular
    (fun _ _ _ _ hA hB => by rw [det_mul]; exact mul_ne_zero hA hB) mortal (by simp)

/-- A single matrix is mortal if and only if its square is zero. -/
theorem mortal_singleton_iff {R : Mat 2 ℤ} : Mortal {R} ↔ R * R = 0 := by
  have mem := Subsemigroup.subset_closure (s := {R}) rfl
  refine ⟨fun mortal => ?_, fun h => by simpa only [Mortal, h] using mul_mem mem mem⟩
  have power (A) (h : A ∈ Subsemigroup.closure {R}) : ∃ k, A = R ^ k := by
    induction h using Subsemigroup.closure_induction with
    | mem _ h => exact ⟨1, by simpa using h⟩
    | mul _ _ _ _ hA hB =>
      obtain ⟨k, rfl⟩ := hA
      obtain ⟨l, rfl⟩ := hB
      exact ⟨k + l, (pow_add ..).symm⟩
  obtain ⟨k, hk⟩ := power 0 mortal
  have trace := (isNilpotent_trace_of_isNilpotent ⟨k, hk.symm⟩).eq_zero
  have det : R.det = 0 := by_contra fun ne => not_mortal_of_det_ne_zero (by simpa) mortal
  rw [trace_fin_two] at trace
  rw [det_fin_two] at det
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> grind

/-- So the problem of Theorem 1.1 is decidable for the empty set `S`. -/
theorem computablePredOn_mortal_empty : ComputablePredOn {R : Mat 2 ℤ | R.rank = 1} fun R => Mortal (∅ ∪ {R}) := by
  simp only [Set.empty_union, mortal_singleton_iff]
  exact ComputablePred.computablePredOn (computablePred_iff_isDecidable.2 (by computable)) _

/-- The edges `x ↦ x + 1` from 0 to 1 and `x ↦ 2x - 2` from 1 to 2 send 0 to 0 at the vertex 2, and at no other. -/
theorem register_example (q : ℕ) :
    TransGen (AffineGraph.Step [(0, (1, 1), 1), (1, (2, -2), 2)]) (0, 0) (q, 0) ↔ q = 2 := by
  have reached {z} (h : TransGen (AffineGraph.Step [(0, (1, 1), 1), (1, (2, -2), 2)]) (0, 0) z) :
      z = (1, 1) ∨ z = (2, 0) := by
    induction h with
    | @single z step => obtain ⟨a, b, mem, eq⟩ := step; grind
    | @tail _ z _ step ih => rcases ih with rfl | rfl <;> obtain ⟨a, b, mem, eq⟩ := step <;> grind
  exact ⟨fun h => by simpa using reached h,
    by rintro rfl; exact .tail (b := (1, 1)) (.single ⟨1, 1, by simp, by norm_num⟩) ⟨2, -2, by simp, by norm_num⟩⟩

/-- The two actions in Theorem 1.2: on column vectors, and by Möbius transformations. -/
theorem smul_formulas (W : GL (Fin 2) ℚ) (v : Fin 2 → ℚ) (x : ℚ) : W • v = W.val *ᵥ v ∧
    W • (x : OnePoint ℚ) = (if W 1 0 * x + W 1 1 = 0 then .infty else ↑((W 0 0 * x + W 0 1) / (W 1 0 * x + W 1 1))) ∧
    W • (.infty : OnePoint ℚ) = if W 1 0 = 0 then .infty else ↑(W 0 0 / W 1 0) :=
  ⟨rfl, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite W⟩

theorem collatz_example : (List.range 6).map (collatz^[·] 3) = [3, 5, 8, 4, 2, 1] := by decide

/-! ## Searching -/

variable {α β : Type} [Coded α] [Coded β]

/-- Breadth-first search. -/
theorem isEnumerable_search {next : α → β → List β} {start : α → β} {goal : α → β → Prop}
    (hnext : TuringComputable fun p : α × β => next p.1 p.2) (hstart : TuringComputable start)
    (hgoal : IsDecidable {p : α × β | goal p.1 p.2}) :
    IsEnumerable {a | ∃ b, TransGen (fun x y => y ∈ next a x) (start a) b ∧ goal a b} := by
  refine isEnumerable_iff.2
    ⟨{p | ∃ b ∈ (fun l => l.flatMap fun x => next p.1 x)^[p.2] (next p.1 (start p.1)), goal p.1 b},
    by computable, fun a => ?_⟩
  suffices ∀ b, TransGen (fun x y => y ∈ next a x) (start a) b ↔
      ∃ k, b ∈ (fun l => l.flatMap (next a))^[k] (next a (start a)) by
    simp only [Set.mem_ofPred_eq, this]
    grind
  refine fun b => ⟨fun h => ?_, ?_⟩
  · induction h with
    | single step => exact ⟨0, step⟩
    | tail _ step ih =>
      obtain ⟨k, ih⟩ := ih
      exact ⟨k + 1, by rw [Function.iterate_succ_apply']; exact List.mem_flatMap.2 ⟨_, ih, step⟩⟩
  · rintro ⟨k, h⟩
    induction k generalizing b with
    | zero => exact .single h
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at h
      obtain ⟨x, hx, step⟩ := List.mem_flatMap.1 h
      exact (ih x hx).tail step

/-- One can search through the products of a finite set for one that passes a test. -/
theorem rePred_product [Primcodable α] [ComputablyCoded α] [Monoid β] (L : α → List β) {goal : α → β → Prop}
    (hL : TuringComputable fun p : α × β => (L p.1).map fun A => A * p.2)
    (hgoal : IsDecidable {p : α × β | goal p.1 p.2}) :
    REPred fun a => ∃ W ∈ Subsemigroup.closure {A | A ∈ L a}, goal a W := by
  suffices ∀ a W, W ∈ Subsemigroup.closure {A | A ∈ L a} ↔ TransGen (fun X Y => Y ∈ (L a).map (· * X)) 1 W by
    simpa only [rePred_iff_isEnumerable, this] using
      isEnumerable_search (next := fun a X => (L a).map (· * X)) (start := fun _ => 1) hL (by computable) hgoal
  intro a W
  simp only [List.mem_map]
  constructor
  · intro h
    suffices ∀ X, TransGen (fun X Y => ∃ A ∈ L a, A * X = Y) X (W * X) by simpa using this 1
    induction h using Subsemigroup.closure_induction with intro X
    | mem A hA => exact .single ⟨A, hA, rfl⟩
    | mul A B _ _ hA hB => exact mul_assoc A B X ▸ (hB X).trans (hA _)
  · intro h
    induction h with
    | single step => exact Subsemigroup.subset_closure (by simpa using step)
    | tail _ step ih =>
      obtain ⟨A, hA, rfl⟩ := step
      exact mul_mem (Subsemigroup.subset_closure hA) ih

/-- The same search, for a fixed set of generators. -/
theorem rePred_product_fixed [Primcodable α] [ComputablyCoded α] [Monoid β] {S : Set β} (finite : S.Finite)
    {goal : α → β → Prop} (mul : TuringComputable fun p : β × β => p.1 * p.2)
    (hgoal : IsDecidable {p : α × β | goal p.1 p.2}) : REPred fun a => ∃ W ∈ Subsemigroup.closure S, goal a W := by
  simpa using rePred_product (fun _ => finite.toFinset.toList) (by computable) hgoal

/-! ## The problems of the statements are computably enumerable -/

theorem rePred_mortal : REPred fun L : List (Mat 2 ℤ) => Mortal {A | A ∈ L} := by
  simpa [Mortal] using rePred_product (fun L : List (Mat 2 ℤ) => L) (goal := fun _ W => W = 0)
    (by computable) (by computable)

theorem rePred_mortal_union {S : Set (Mat 2 ℤ)} (finite : S.Finite) : REPred fun R => Mortal (S ∪ {R}) :=
  REPred.of_eq (rePred_mortal.comp (Computable.list_cons.comp .id (.const finite.toFinset.toList)))
    (by simp [Set.insert_def])

theorem rePred_mem_integer {S : Set (Mat 3 ℤ)} (finite : S.Finite) : REPred (· ∈ Subsemigroup.closure S) := by
  simpa using rePred_product_fixed finite (goal := fun T W => W = T) (by computable) (by computable)

variable {S : Set (GL (Fin 2) ℚ)}

theorem rePred_mem_rational (finite : S.Finite) : REPred fun T : Mat 2 ℚ => ∃ W ∈ Subsemigroup.closure S, W.val = T :=
  rePred_product_fixed finite (by computable) (by computable)

theorem rePred_vector (finite : S.Finite) :
    REPred fun ((v, v') : (Fin 2 → ℚ) × (Fin 2 → ℚ)) => ∃ W ∈ Subsemigroup.closure S, W • v = v' :=
  rePred_product_fixed finite (by computable) (by computable)

theorem rePred_point (finite : S.Finite) :
    REPred fun ((x, y) : OnePoint ℚ × OnePoint ℚ) => ∃ W ∈ Subsemigroup.closure S, W • x = y :=
  rePred_product_fixed finite (by computable) (by computable)

theorem rePred_register : REPred fun ((G, p, q) : AffineGraph × ℕ × ℕ) => TransGen G.Step (p, 0) (q, 0) := by
  rw [rePred_iff_isEnumerable]
  have step (G : AffineGraph) :
      G.Step = fun x y => y ∈ (G.filter fun e => e.1 = x.1).map fun e => (e.2.2, e.2.1.1 * x.2 + e.2.1.2) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [AffineGraph.Step, List.mem_map, List.mem_filter, Prod.exists]
    grind
  simpa only [exists_eq_right, ← step] using isEnumerable_search (α := AffineGraph × ℕ × ℕ) (β := ℕ × ℚ)
    (next := fun i x => (i.1.filter fun e => e.1 = x.1).map fun e => (e.2.2, e.2.1.1 * x.2 + e.2.1.2))
    (start := fun i => (i.2.1, 0)) (goal := fun i y => y = (i.2.2, 0)) (by computable) (by computable) (by computable)

end MatrixMortality
