import QuantumEntropy.CopyLemma
import QuantumEntropy.Pippenger.ThreeSystems

/-!
# Checks on the definitions

Marginals, entropies, the basic inequalities and the expression ZY agree with their usual forms. An entangled state has perfect
spares, and meets the inequality with equality. A Bell pair has no good spares, and nothing imitates its second sample.
-/

namespace QuantumEntropy
open Shared.Quantum Finset Label
variable {α : Type} [DecidableEq α]

/-! ## The usual forms -/

/-- The marginal on `X` gives each operator `M` on `X` the expectation that the state gives M ⊗ 1. -/
theorem State.trace_marginal_mul [Fintype α] (ρ : State α) (X : Finset α) (M : Op (∀ a : X, Fin (ρ.dim a))) :
    (marginal ρ.matrix X * M).trace = (ρ.matrix * Matrix.of fun x y : ∀ a, Fin (ρ.dim a) =>
      if ∀ a ∉ X, x a = y a then M (X.restrict x) (X.restrict y) else 0).trace := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun a => Fin (ρ.dim a)
  have entry (i j) : marginal ρ.matrix X i j = ∑ k, ρ.matrix (e.symm (i, k)) (e.symm (j, k)) := rfl
  have kept (i k) : X.restrict (e.symm (i, k)) = i := by ext a; simp [e, restrict]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, entry, Matrix.of_apply, sum_mul]
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type, kept]
  refine sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_)
  rw [sum_eq_single k (fun l _ ne => ?_) (by simp), ite_eq_left fun a ha => by simp [e, ha]]
  rw [ite_eq_right fun h => ne (funext fun a => by simpa [e, a.2] using h a a.2), mul_zero]

/-- The entropy of a set of systems is the Shannon entropy of the eigenvalues of its marginal. -/
theorem State.entropy_eq_sum_eigenvalues [Fintype α] (ρ : State α) (X : Finset α) :
    ρ.entropy X = -∑ i, (ρ.isDensity.marginal X).isHermitian.eigenvalues i *
      Real.logb 2 ((ρ.isDensity.marginal X).isHermitian.eigenvalues i) :=
  vonNeumannEntropy_eq_sum_eigenvalues _

/-- The basic inequalities, written for two sets that may overlap. -/
theorem basic_iff {S : Finset α → ℝ} : Basic S ↔
    S ∅ = 0 ∧ (∀ I J, S (I ∪ J) + S (I ∩ J) ≤ S I + S J) ∧ ∀ I J, S (I \ J) + S (J \ I) ≤ S I + S J := by
  refine ⟨fun basic => ⟨basic.empty, fun I J => ?_, fun I J => ?_⟩, fun ⟨empty, strong, weak⟩ => ⟨empty, ?_, ?_⟩⟩
  · have := basic.strong_subadditivity (I \ J) (J \ I) (I ∩ J) (by sets) (by sets) (by sets)
    rw [condInfo, condEntropy, condEntropy, show I \ J ∪ (J \ I ∪ I ∩ J) = I ∪ J by sets, show I \ J ∪ I ∩ J = I by sets,
      show J \ I ∪ I ∩ J = J by sets] at this
    linarith
  · have := basic.weak_monotonicity (I ∩ J) (I \ J) (J \ I) (by sets) (by sets) (by sets)
    rw [condEntropy, condEntropy, show I ∩ J ∪ I \ J = I by sets, show I ∩ J ∪ J \ I = J by sets] at this
    linarith
  · intro X Y Z _ _ _
    have := strong (X ∪ Z) (Y ∪ Z)
    rw [show X ∪ Z ∪ (Y ∪ Z) = X ∪ (Y ∪ Z) by sets, show (X ∪ Z) ∩ (Y ∪ Z) = Z by sets] at this
    unfold condInfo condEntropy
    linarith
  · intro X Y Z _ _ _
    have := weak (X ∪ Y) (X ∪ Z)
    rw [show (X ∪ Y) \ (X ∪ Z) = Y by sets, show (X ∪ Z) \ (X ∪ Y) = Z by sets] at this
    unfold condEntropy
    linarith

/-- The inequality of Zhang and Yeung is often written 2 I(c;d) ≤ I(a;b) + I(a;cd) + 3 I(c;d|a) + I(c;d|b). -/
theorem ZY_eq (S : Finset α → ℝ) (a b c d : α) : ZY S a b c d =
    info S {a} {b} + info S {a} {c, d} + 3 * condInfo S {c} {d} {a} + condInfo S {c} {d} {b} - 2 * info S {c} {d} := by
  simp only [ZY, info, condInfo, condEntropy, union_empty]
  simp only [insert_eq, union_assoc, union_comm, union_left_comm]
  ring

/-! ## States with good spares and with bad ones -/

/-- The pure state |0…0⟩ + |1…1⟩ of all the systems has perfect spares, and one bit of entropy across every cut. -/
theorem exists_perfect_copies {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {n : V → ℕ} (three : ∀ v, 3 ≤ n v) :
    ∃ ρ : State (Families n), ρ.entropy univ = 0 ∧ CopiesUpTo ρ.entropy 0 ∧ penalty ρ.entropy = 0 ∧
      ∀ X : Finset (Families n), X.Nonempty → X ≠ univ → ρ.entropy X = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨ρ, hρ⟩ := exists_ghzState (W := (univ : Finset (Families n))) ⟨⟨v, 0, by have := three v; omega⟩, mem_univ _⟩
  have one (X : Finset (Families n)) (some : X.Nonempty) (proper : X ≠ univ) : ρ.entropy X = 1 := by
    rw [hρ, ghz, ite_eq_right (not_or.2 ⟨mt univ_subset_iff.1 proper, not_disjoint_iff.2 (some.imp fun x hx => ⟨mem_univ x, hx⟩)⟩)]
  have few (X : Finset (Families n)) (small : #X ≤ 2) : X ≠ univ := by
    rintro rfl
    rw [card_univ, Fintype.card_sigma] at small
    have := single_le_sum (f := fun v => Fintype.card (Fin (n v))) (fun _ _ => Nat.zero_le _) (mem_univ v)
    have := three v
    simp only [Fintype.card_fin] at *
    omega
  have term (x y : Families n) : condEntropy ρ.entropy {x} {y} = 0 := by
    rw [condEntropy, one _ (by simp) (few _ (card_union_le _ _)), one _ (by simp) (few _ (by simp)), sub_self]
  exact ⟨ρ, by rw [hρ, ghz, ite_eq_left (.inl subset_rfl)], fun _ _ _ _ => (term _ _).le,
    by simp only [penalty, term, sum_const_zero], one⟩

/-- On the 28 systems that state has I(c₁;d₁) = 1 and no penalty, and it meets the inequality with equality. -/
theorem exists_tight_state : ∃ ρ : State System, ρ.entropy univ = 0 ∧ info ρ.entropy {original c} {original d} = 1 ∧
    penalty ρ.entropy = 0 ∧ penalizedZY (10 ^ 5) ρ.entropy = 0 := by
  obtain ⟨ρ, pure, -, none, one⟩ := exists_perfect_copies (n := familySize) (by decide)
  refine ⟨ρ, pure, ?_, none, ?_⟩
  all_goals
    simp only [penalizedZY, none, ZY, info, condInfo, condEntropy, union_empty, ρ.basic.empty]
    simp (disch := decide) only [one]
    norm_num

/-- A single term of the penalty can be negative. -/
theorem exists_negative_term : ∃ ρ : State System, condEntropy ρ.entropy {⟨a, 0, by decide⟩} {⟨a, 1, by decide⟩} = -1 := by
  obtain ⟨ρ, hρ⟩ := exists_ghzState (W := ({⟨a, 0, by decide⟩, ⟨a, 1, by decide⟩} : Finset System)) (insert_nonempty _ _)
  refine ⟨ρ, ?_⟩
  rw [condEntropy, hρ, ghz, ghz, ite_eq_left (by decide), ite_eq_right (by decide), zero_sub]

/-- For the entropies of a Bell pair of `x` in `A` and `y` in `B`, parts (i) and (ii) of the copy lemma force an error of at
least 1/4. -/
theorem no_copy_of_bell_pair {V : Type} [DecidableEq V] {A B : Finset V} {x y : V} (hx : x ∈ A) (hy : y ∈ B) (ne : x ≠ y)
    {S : Finset (V ⊕ V) → ℝ} (basic : Basic S) {err : ℝ}
    (first : ∀ X ⊆ A, ∀ Y ⊆ B, |S (unprimed X ∪ unprimed Y) - ghz {x, y} (X ∪ Y)| ≤ err)
    (second : ∀ X ⊆ A, ∀ Y ⊆ B, |S (primed X ∪ unprimed Y) - ghz {x, y} (X ∪ Y)| ≤ (4 * Y.card + 1) * err) :
    1 / 4 ≤ err := by
  have both : ghz {x, y} ({x} ∪ {y}) = 0 := ite_eq_left (.inl (by rw [insert_eq]))
  have half : ghz {x, y} ({x} ∪ ∅) = 1 := ite_eq_right (by simp [subset_iff, ne.symm])
  have one := singleton_subset_iff.2 hx
  have parts := And.intro
    (And.intro (abs_le.1 (first {x} one {y} (singleton_subset_iff.2 hy))).2 (abs_le.1 (first {x} one ∅ (empty_subset B))).1)
    (And.intro (abs_le.1 (second {x} one {y} (singleton_subset_iff.2 hy))).2 (abs_le.1 (second {x} one ∅ (empty_subset B))).1)
  have weak := basic.weak_monotonicity {.inl y} {.inl x} {.inr x} (by simp [ne.symm]) (by simp) (by simp)
  rw [both, half] at parts
  simp only [primed, unprimed, image_singleton, image_empty, union_empty, card_singleton, card_empty, Nat.cast_one,
    Nat.cast_zero] at parts
  rw [condEntropy, condEntropy, union_comm, union_comm {Sum.inl y}] at weak
  linarith [parts.1.1, parts.1.2, parts.2.1, parts.2.2]

/-- **The copy lemma needs good spares.** For some state of the families, parts (i) and (ii) force an error of at least 1/4. -/
theorem copy_lemma_needs_spares {V : Type} [Fintype V] [DecidableEq V] {n : V → ℕ} [∀ v, NeZero (n v)] {A B : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) (ne : x ≠ y) : ∃ ρ : State (Families n), ∀ (N : ℕ) (ω : State (V ⊕ V)) (err : ℝ),
      (∀ X ⊆ A, ∀ Y ⊆ B, |ω.entropy (unprimed X ∪ unprimed Y) / N - ρ.entropy (originals (X ∪ Y))| ≤ err) →
      (∀ X ⊆ A, ∀ Y ⊆ B,
        |ω.entropy (primed X ∪ unprimed Y) / N - ρ.entropy (originals (X ∪ Y))| ≤ (4 * Y.card + 1) * err) → 1 / 4 ≤ err := by
  obtain ⟨ρ, hρ⟩ := exists_ghzState (W := ({⟨x, 0⟩, ⟨y, 0⟩} : Finset (Families n))) (insert_nonempty _ _)
  have table (W : Finset V) : ρ.entropy (originals W) = ghz {x, y} W := by
    simp [hρ, ghz, originals, insert_subset_iff, disjoint_insert_left]
  refine ⟨ρ, fun N ω err first second => ?_⟩
  simp only [table] at first second
  have basic : Basic (ω.entropy · / N) := by simpa only [inv_mul_eq_div] using ω.basic.smul (inv_nonneg.2 N.cast_nonneg)
  exact no_copy_of_bell_pair hx hy ne basic first second

end QuantumEntropy
