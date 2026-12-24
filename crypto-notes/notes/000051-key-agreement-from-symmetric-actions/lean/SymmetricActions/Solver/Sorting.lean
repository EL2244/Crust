import SymmetricActions.Solver.Marks
import SymmetricActions.Solver.Guesses

/-! # Some list of guesses sorts the points

Each round of guesses halves the classes of some points and costs a fixed price for each of them. A class can be halved only
so often, which bounds the total (Lemmas 13.3 and 13.8). In the end the solver matches the classes of the two objects, and
what is left is a search inside small classes. -/

noncomputable section
namespace SymmetricActions.Solver
open Equiv Finset

variable {n k s j : ℕ} {Color : Type} (I : Input n k Color) {marks : List (Finset (Fin n))} {allowed : Claim n}

/-! ## Correct guesses -/

/-- These sets, and perhaps others, have been marked in agreement with some solution. No mark has more than `s` points. -/
def Input.HasMarked (s : ℕ) (marks : List (Finset (Fin n))) (allowed : Claim n) : Prop :=
  ∃ g ∈ I.K, ∃ all, marks ⊆ all ∧ (∀ M ∈ all, #M ≤ s) ∧ allowed = allowedBy (I.solution * g) all

/-- No free mark is left. -/
def Input.Settled (allowed : Claim n) : Prop := ∀ z, ¬IsFree I.same I.symmetries allowed z

variable {I}

theorem Input.HasMarked.settle (h : I.HasMarked s marks allowed) (one : 1 ≤ s) :
    I.HasMarked s marks (settle I.same I.symmetries allowed) := by
  refine Function.Iterate.rec (I.HasMarked s marks) h ?_ _
  rintro _ ⟨g, hg, all, sub, small, rfl⟩
  rcases first_cases (IsFree I.same I.symmetries (allowedBy (I.solution * g) all)) with ⟨eq, -⟩ | ⟨z, eq, free⟩ <;>
    rw [markFreely, eq]
  · exact ⟨g, hg, all, sub, small, rfl⟩
  · obtain ⟨g', hg', marked⟩ := I.exists_of_isFree hg free
    exact ⟨g', hg', {z.1} :: all, fun _ hM => .tail _ (sub hM), List.forall_mem_cons.2 ⟨by simpa using one, small⟩, marked⟩

/-- The images of any new marks can be guessed correctly. -/
theorem Input.HasMarked.exists_guesses (h : I.HasMarked s marks allowed) (settled : I.Settled allowed) (one : 1 ≤ s)
    (new : List (Finset (Fin n))) (small : ∀ M ∈ new, #M ≤ s) :
    ∃ l : List (Mark n), l.map Prod.fst = new ∧ (∀ m ∈ l, #m.2 = #m.1) ∧
      I.HasMarked s (marks ++ new) (follow I.same I.symmetries allowed l) ∧
      I.Settled (follow I.same I.symmetries allowed l) := by
  induction new generalizing marks allowed with
  | nil => exact ⟨[], rfl, by simp, by rwa [List.append_nil], settled⟩
  | cons M new ih =>
    obtain ⟨g, hg, all, sub, bounded, rfl⟩ := h
    rw [List.forall_mem_cons] at small
    have next : I.HasMarked s (marks ++ [M]) (mark (allowedBy (I.solution * g) all) (M, M.image ⇑(I.solution * g))) :=
      ⟨g, hg, M :: all, by grind, List.forall_mem_cons.2 ⟨small.1, bounded⟩, mark_allowedBy M⟩
    obtain ⟨l, rfl, sizes, marked, settled⟩ := ih (next.settle one) (not_isFree_settle _ _ _) small.2
    rw [List.append_assoc] at marked
    exact ⟨(M, M.image ⇑(I.solution * g)) :: l, rfl,
      List.forall_mem_cons.2 ⟨card_image_of_injective _ (Equiv.injective _), sizes⟩, marked, settled⟩

/-! ## Counting the halvings -/

/-- How often a class of `c` points can be halved before it has at most `n / 2 ^ j` points. -/
def halvings (n j c : ℕ) : ℕ := #{i ∈ range j | n < 2 ^ (i + 1) * c}

theorem halvings_mono {c c' : ℕ} (le : c' ≤ c) : halvings n j c' ≤ halvings n j c :=
  card_le_card fun _ hi => mem_filter.2 ((mem_filter.1 hi).imp_right fun lt => lt.trans_le (Nat.mul_le_mul_left _ le))

theorem halvings_lt {c c' : ℕ} (half : 2 * c' ≤ c) (le : c ≤ n) (large : n < 2 ^ j * c) :
    halvings n j c' < halvings n j c := by
  obtain ⟨i, lt, below, above⟩ : ∃ i < j, 2 ^ i * c ≤ n ∧ n < 2 ^ (i + 1) * c := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : n < 2 ^ j * c
      · exact (ih h).imp fun i hi => ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩
      · exact ⟨j, Nat.lt_succ_self j, not_lt.1 h, large⟩
  refine card_lt_card ⟨fun _ hi => mem_filter.2 ((mem_filter.1 hi).imp_right fun lt =>
    lt.trans_le (Nat.mul_le_mul_left _ (by omega))), fun sub => ?_⟩
  have still := (mem_filter.1 (sub (mem_filter.2 ⟨mem_range.2 lt, above⟩))).2
  rw [pow_succ, mul_assoc] at still
  exact absurd ((Nat.mul_le_mul_left _ half).trans below) (not_le.2 still)

/-- The number of halvings for which the solver may still have to pay, summed over the points. -/
def potential (j : ℕ) (L : LocalSymmetries (Fin n) k) : ℕ := ∑ p, halvings n j #(L.classOf p)

theorem potential_le (L : LocalSymmetries (Fin n) k) : potential j L ≤ n * j :=
  (sum_le_sum fun _ _ => card_filter_le _ _).trans (by simp)

/-- Halving the classes of the points of `H` lowers the potential by their number. -/
theorem potential_add_card_le {L L' : LocalSymmetries (Fin n) k} {H : Finset (Fin n)}
    (finer : ∀ F σ, L'.Holds F σ → L.Holds F σ) (halved : ∀ p ∈ H, 2 * #(L'.classOf p) ≤ #(L.classOf p))
    (large : ∀ p ∈ H, n < 2 ^ j * #(L.classOf p)) : potential j L' + #H ≤ potential j L := by
  rw [show #H = ∑ p, if p ∈ H then 1 else 0 by simp, potential, ← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  split_ifs with hp
  · exact halvings_lt (halved p hp) (card_finset_fin_le _) (large p hp)
  · exact halvings_mono (card_le_card fun q hq => LocalSymmetries.mem_classOf.2
      ((LocalSymmetries.mem_classOf.1 hq).imp fun σ h => ⟨finer _ _ h.1, h.2⟩))

/-! ## The end of the sorting -/

variable (I) in
/-- The marks agree with some solution, and leave classes of at most `b` points. -/
def Input.Sorted (b : ℝ) (allowed : Claim n) : Prop :=
  ∃ g ∈ I.K, ∃ marks, allowed = allowedBy (I.solution * g) marks ∧ ∀ p, (#((I.refined marks).classOf p) : ℝ) ≤ b

/-- **If the object is sortable, then some list of cost `2 ^ b` sorts it.** -/
theorem Input.exists_sorted {looksTrue : Claim n → Prop} {b : ℝ} (sortable : Sortable I.K looksTrue k b)
    (colors : ∀ (F : Finset (Fin n)) (σ : Perm (Fin n)),
      (∀ u, (∀ i, u i ∈ F) → I.color (fun i => σ (u i)) = I.color u) → looksTrue (agrees σ F)) :
    ∃ l, CostsAtMost l (2 ^ b) ∧ I.Sorted b (follow I.same I.symmetries (settle I.same I.symmetries univ) l) := by
  obtain ⟨s, j, price, one, nonneg, budget, progress⟩ := sortable
  suffices ∀ (N : ℕ) marks allowed, I.HasMarked s marks allowed → I.Settled allowed → potential j (I.refined marks) ≤ N →
      ∃ l, CostsAtMost l (2 ^ (price * N)) ∧ I.Sorted b (follow I.same I.symmetries allowed l) by
    have start : I.HasMarked s [] univ := ⟨1, I.K.one_mem, [], fun _ h => h, by simp, by simp [allowedBy]⟩
    obtain ⟨l, cost, sorted⟩ := this (n * j) [] _ (start.settle one) (not_isFree_settle _ _ _) (potential_le _)
    exact ⟨l, ⟨cost.1, cost.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))⟩, sorted⟩
  intro N
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  rintro earlier _ ⟨g, hg, marks, sub, small, rfl⟩ settled le
  by_cases sorted : ∀ p, (#((I.refined marks).classOf p) : ℝ) ≤ b
  · exact ⟨[], ⟨by simp, by simpa [guesses] using Real.one_le_rpow (x := 2) (by norm_num) (by positivity)⟩,
      g, hg, marks, rfl, sorted⟩
  rcases progress marks (I.refined marks) small (I.respects_refined fun _ h => h)
    (fun F σ holds => colors F σ (I.isCoarsest_refined.sound F σ holds).2.2) (by simpa using sorted) with
    free | ⟨new, H, small', nonempty, halves, large, cost⟩
  · exact (I.exists_isFree hg free).elim fun z free => absurd free (settled z)
  -- Guess the images of the new marks. The potential drops by the number of points that pay for them.
  obtain ⟨l, rfl, sizes, marked, settled'⟩ :=
    Input.HasMarked.exists_guesses ⟨g, hg, marks, fun _ h => h, small, rfl⟩ settled one new small'
  have finer := I.refined_anti (List.subset_append_left marks (l.map Prod.fst))
  have drop := potential_add_card_le finer (halves _ finer (I.respects_refined (List.subset_append_right _ _))) large
  have before := potential_add_card_le (j := j) (H := ∅) (I.refined_anti sub) (by simp) (by simp)
  have pos := card_pos.2 nonempty
  obtain ⟨N, rfl⟩ : ∃ N', N = #H + N' := ⟨N - #H, by omega⟩
  obtain ⟨l', cost', sorted'⟩ := ih N (by omega) _ _ marked settled' (by omega)
  refine ⟨l ++ l', ⟨List.forall_mem_append.2 ⟨sizes, cost'.1⟩, ?_⟩, by rwa [follow, List.foldl_append]⟩
  rw [List.map_append, guesses_append, Nat.cast_mul, Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
  exact mul_le_mul cost cost'.2 (by positivity) (by positivity)

/-- Names the class of a point by its first candidate. -/
def className (E : Claim n) (p : Fin n) : Fin n := (first fun q => (p, q) ∈ E).getD p

/-- The classical part of the solver: a coloring of the points, and a permutation that matches the classes. -/
def sort (same : Comparison n k) (symmetries : Finset (Perm (Fin n))) (guessed : List (Mark n)) :
    (Fin n → Fin n) × Perm (Fin n) :=
  let E := candidates same (follow same symmetries (settle same symmetries univ) guessed)
  (className E, matching E)

/-- Once the points are sorted, some solution differs from the matching only inside small classes. -/
theorem Input.Sorted.inside_classes {b : ℝ} (sorted : I.Sorted b allowed) (nonneg : 0 ≤ b) :
    (∀ i, (#{p | className (candidates I.same allowed) p = i} : ℝ) ≤ b) ∧ ∃ g ∈ I.K, ∀ p,
      className (candidates I.same allowed) (((matching (candidates I.same allowed))⁻¹ * (I.solution * g)) p) =
        className (candidates I.same allowed) p := by
  obtain ⟨g, hg, marks, rfl, small⟩ := sorted
  obtain ⟨pairs, mem⟩ := I.candidates_eq (marks := marks) hg
  generalize candidates I.same (allowedBy (I.solution * g) marks) = E at pairs mem ⊢
  have solves (p) : (p, (I.solution * g) p) ∈ E := (mem p p).2 (LocalSymmetries.self_mem_classOf I.pos)
  have named (p) : first (fun q => (p, q) ∈ E) = some (className E p) ∧ (p, className E p) ∈ E := by
    rcases first_cases (fun q => (p, q) ∈ E) with ⟨-, none⟩ | ⟨q, eq, hq⟩
    · exact absurd (solves p) (none _)
    · simpa [className, eq] using hq
  refine ⟨fun i => ?_, g, hg, fun p => ?_⟩
  · by_cases used : ∃ p, className E p = i
    · obtain ⟨p, rfl⟩ := used
      refine le_trans (Nat.cast_le.2 (card_le_card fun q hq => (mem p q).1 ?_)) (small p)
      exact pairs _ _ _ _ (named p).2 ((mem_filter.1 hq).2 ▸ (named q).2) (solves q)
    · simpa [not_exists.1 used] using nonneg
  · generalize eq : ((matching E)⁻¹ * (I.solution * g)) p = p'
    have common : (p', (I.solution * g) p) ∈ E := by simpa [← eq] using pairs.matching_mem _ solves p'
    have rows : (fun q => (p', q) ∈ E) = fun q => (p, q) ∈ E :=
      funext fun q => propext ⟨pairs _ _ _ _ (solves p) common, pairs _ _ _ _ common (solves p)⟩
    exact Option.some.inj ((named p').1.symm.trans (rows ▸ (named p).1))

end SymmetricActions.Solver
