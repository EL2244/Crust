import Shared.ProofSystems.Algebraic.SimulatesResolution
import Shared.ProofSystems.Algebraic.Soundness
/-!
# Proofs by case analysis

The simplest way to refute a CNF is to split on one variable after another, until each case falsifies a clause. Resolution,
sum-of-squares and polynomial calculus can all do this.
-/
namespace CircuitBounds.CaseAnalysis
open ProofSystems
variable {V I : Type} {Φ : CNF V} {A C C' : Clause V} {c c' m : ℕ}

/-- A tree of cases with at most `c` nodes proves the clause `C`. Think of `C` as denying the assumptions made so far. -/
inductive Derives (Φ : CNF V) : Clause V → ℕ → Prop
  | clause {A C : Clause V} {c : ℕ} : A ∈ Φ → A ⊆ C → 0 < c → Derives Φ C c
  | split (v : V) {C : Clause V} {a b c : ℕ} :
    Derives Φ ((v, true) :: C) a → Derives Φ ((v, false) :: C) b → a + b < c → Derives Φ C c

theorem Derives.mono (h : Derives Φ C c) (more : C ⊆ C') (le : c ≤ c') : Derives Φ C' c' := by
  induction h generalizing C' c' with
  | clause mem sub pos => exact .clause mem (List.Subset.trans sub more) (pos.trans_le le)
  | split v _ _ size one zero =>
    exact .split v (one (List.cons_subset_cons _ more) le_rfl) (zero (List.cons_subset_cons _ more) le_rfl) (size.trans_le le)

/-! ## Splitting on clauses -/

/-- One may assume that some literal of `A` is true, at the price of a factor `m` in size. -/
def Splits (Φ : CNF V) (A : Clause V) (m : ℕ) : Prop :=
  ∀ C c, 0 < c → (∀ l ∈ A, Derives Φ ((l.1, !l.2) :: C) c) → Derives Φ C (m * c)

theorem splits_variable (v : V) (le : 3 ≤ m) : Splits Φ [(v, false), (v, true)] m := fun C c pos each =>
  .split v (each (v, false) (by simp)) (each (v, true) (by simp)) (by nlinarith)

theorem splits_clause (mem : A ∈ Φ) (le : 2 * A.length + 1 ≤ m) : Splits Φ A m := by
  intro C c pos each
  -- Split on the variables of A one by one.
  have remove (B : Clause V) (sub : B ⊆ A) (b) (start : Derives Φ (B ++ C) b) : Derives Φ C (b + B.length * (c + 1)) := by
    induction B generalizing b with
    | nil => simpa using start
    | cons l B ih =>
      obtain ⟨first, rest⟩ := List.cons_subset.1 sub
      refine (ih rest (b + (c + 1)) ?_).mono (List.Subset.refl _) (by rw [List.length_cons]; linarith)
      have other := (each l first).mono (List.cons_subset_cons _ (List.subset_append_right B C)) le_rfl
      rcases l with ⟨v, _ | _⟩
      · exact .split v other start (by omega)
      · exact .split v start other (by omega)
  exact (remove A (List.Subset.refl _) 1 (.clause mem (by simp) Nat.one_pos)).mono (List.Subset.refl _) (by nlinarith)

/-- Split on a whole family of clauses. -/
theorem split_all [Fintype I] (A : I → Clause V) (splits : ∀ i, Splits Φ (A i) m) (hm : 0 < m) (hc : 0 < c)
    (each : ∀ C', C ⊆ C' → (∀ i, ∃ l ∈ A i, (l.1, !l.2) ∈ C') → Derives Φ C' c) :
    Derives Φ C (m ^ Fintype.card I * c) := by
  suffices h : ∀ (todo : List I) (C), (∀ C', C ⊆ C' → (∀ i ∈ todo, ∃ l ∈ A i, (l.1, !l.2) ∈ C') → Derives Φ C' c) →
      Derives Φ C (m ^ todo.length * c) by
    simpa using h Finset.univ.toList C fun C' more chosen => each C' more fun i => chosen i (by simp)
  intro todo
  induction todo with
  | nil => exact fun C each => by simpa using each C (List.Subset.refl _) nofun
  | cons i todo ih =>
    intro C each
    rw [List.length_cons, pow_succ', mul_assoc]
    refine splits i C _ (by positivity) fun l mem => ih _ fun C' more chosen => ?_
    obtain ⟨new, old⟩ := List.cons_subset.1 more
    exact each C' old (List.forall_mem_cons.2 ⟨⟨l, mem, new⟩, chosen⟩)

/-! ## Case analysis in the three systems -/

theorem Derives.toResolution (h : Derives Φ [] c) : ∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ c := by
  have derive {C c} (h : Derives Φ C c) : DerivableAtCost (Resolution.Infers Φ) (fun _ => 1) [] C c := by
    induction h with
    | clause mem sub pos => exact (DerivableAtCost.infer₀ (Resolution.Infers.clause mem sub)).mono pos
    | split v _ _ size one zero =>
      exact (DerivableAtCost.infer₂ (Resolution.Infers.resolve v (List.Subset.refl _) (List.Subset.refl _)) one zero).mono size
  obtain ⟨lines, derivation, -, last, size⟩ := derive h [] .nil (List.Subset.refl _)
  rw [sum_map_one] at size
  exact ⟨lines, ⟨derivation, last⟩, by simpa using size⟩

/-- Each split adds one literal, so the refutation is also narrow. -/
theorem Derives.toNarrowResolution (h : Derives Φ [] c) :
    ∃ lines, Resolution.Refutation Φ lines ∧ lines.length ≤ c ^ 2 ∧ lines.WidthAtMost (c ^ 2) := by
  have derive {C c} (h : Derives Φ C c) : DerivableAtCost (Resolution.Infers Φ) (·.length + 1) [] C (c * (C.length + c)) := by
    induction h with
    | clause mem sub pos => exact (DerivableAtCost.infer₀ (Resolution.Infers.clause mem sub)).mono (by nlinarith)
    | @split v C a b c _ _ size one zero =>
      refine (DerivableAtCost.infer₂ (Resolution.Infers.resolve v (List.Subset.refl _) (List.Subset.refl _)) one zero).mono ?_
      simp only [List.length_cons]
      nlinarith [Nat.mul_le_mul size (Nat.add_le_add_left size C.length), Nat.zero_le (a * b)]
  obtain ⟨lines, derivation, -, last, size⟩ := derive h [] .nil (List.Subset.refl _)
  replace size : (lines.map (·.length + 1)).sum ≤ c ^ 2 := by simpa [sq] using size
  refine ⟨lines, ⟨derivation, last⟩, le_trans ?_ size, fun C mem =>
    (Nat.le_succ _).trans ((List.le_sum_of_mem (List.mem_map_of_mem mem)).trans size)⟩
  rw [← sum_map_one]
  exact List.sum_le_sum fun _ _ => Nat.le_add_left _ _

open MvPolynomial PolynomialCalculus
variable [DecidableEq V]

theorem card_support_add_le {K : Type} [Field K] (p q : MvPolynomial (Literal V) K) :
    (p + q).support.card ≤ p.support.card + q.support.card :=
  (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

/-- The monomials of the final cases add up to 1, and each is a multiple of the monomial of a clause. No square is needed. -/
theorem Derives.toSumOfSquares (h : Derives Φ [] c) : ∃ R : SumOfSquares Φ, R.size ≤ c := by
  have derive {C c} (h : Derives Φ C c) : ∃ P : Fin Φ.length → MvPolynomial (Literal V) ℝ, ∑ j, (P j).support.card ≤ c ∧
      ∀ x, eval (twinPoint x) (∑ j, P j * Clause.twinMonomial ℝ (Φ.get j)) = -eval (twinPoint x) (C.twinMonomial ℝ) := by
    induction h with
    | @clause A C c mem sub pos =>
      obtain ⟨i, rfl⟩ := List.get_of_mem mem
      refine ⟨fun j => if j = i then -C.twinMonomial ℝ else 0, ?_, fun x => ?_⟩ <;>
        rw [Fintype.sum_eq_single i fun j ne => by simp [ne]] <;> simp only [ite_true]
      · rw [support_neg]
        exact (card_allFalse _).trans pos
      · rw [map_mul, map_neg, Clause.eval_twinMonomial, Clause.eval_twinMonomial]
        by_cases holds : C.Holds x
        · rw [ite_eq_left holds, neg_zero, zero_mul]
        · rw [ite_eq_right holds, ite_eq_right fun h : Clause.Holds (Φ.get i) x => holds (h.mono sub), mul_one]
    | @split v C _ _ _ _ _ size one zero =>
      obtain ⟨⟨P, fewP, hP⟩, Q, fewQ, hQ⟩ := And.intro one zero
      refine ⟨fun j => P j + Q j, (Finset.sum_le_sum fun j _ => card_support_add_le _ _).trans ?_, fun x => ?_⟩
      · rw [Finset.sum_add_distrib]
        omega
      · simp only [add_mul, Finset.sum_add_distrib, map_add, hP, hQ, Clause.eval_twinMonomial]
        by_cases holds : C.Holds x <;> cases value : x v <;> simp [holds, value]
  obtain ⟨P, few, identity⟩ := derive h
  refine ⟨⟨[], P, fun x => ?_⟩, by simpa [SumOfSquares.size, monomialCount, List.sum_ofFn] using few⟩
  rw [List.map_nil, List.sum_nil, zero_add]
  exact (identity x).trans (by simp [Clause.twinMonomial])

/-- In polynomial calculus a node costs a few monomials for each assumption, and there are fewer than `c` assumptions. -/
theorem Derives.toPolynomialCalculus (h : Derives Φ [] c) (K : Type) [Field K] :
    ∃ lines, PolynomialCalculus.Refutation (Φ.twinEquations K) lines ∧ monomialCount lines ≤ 6 * c ^ 2 := by
  let Costs (C : Clause V) := DerivableAtCost (Infers (Φ.twinEquations K)) (·.support.card) [] (allFalse K C.toFinset)
  have same {A C : Clause V} {c} (h : Costs A c) (e : ∀ l, l ∈ A ↔ l ∈ C) : Costs C c := by
    rwa [show Costs C = Costs A by simp only [Costs, show A.toFinset = C.toFinset from Finset.ext (by simpa using e)]]
  have derive {C c} (h : Derives Φ C c) : Costs C (6 * c * (C.length + c)) := by
    induction h with
    | @clause A C c mem sub pos =>
      have weaken (B : Clause V) : Costs (B ++ A) (B.length + 1) := by
        induction B with
        | nil =>
          exact (DerivableAtCost.infer₀ (l := allFalse K A.toFinset) (.given (CNF.twinEquations.clause mem))).mono
            (card_allFalse _)
        | cons l B ih =>
          by_cases old : l ∈ B ++ A
          · exact same (ih.mono (Nat.le_succ _)) (by grind)
          refine (DerivableAtCost.infer₁ ?_ ih).mono (Nat.add_le_add_left (card_allFalse _) _)
          rw [List.cons_append, List.toFinset_cons, allFalse_insert (by rwa [List.mem_toFinset])]
          exact .multiply _ _
      exact same ((weaken C).mono (by nlinarith)) fun l => by simpa using @sub l
    | @split v C a b c _ _ size one zero =>
      have total : 6 * a * (C.length + 1 + a) + 6 * b * (C.length + 1 + b) + (3 * C.length + 6) ≤ 6 * c * (C.length + c) :=
        le_trans (by nlinarith) (Nat.mul_le_mul (Nat.mul_le_mul_left 6 size) (Nat.add_le_add_left size C.length))
      rw [List.length_cons] at one zero
      by_cases ht : (v, true) ∈ C
      · exact same (one.mono (by omega)) (by grind)
      by_cases hf : (v, false) ∈ C
      · exact same (zero.mono (by omega)) (by grind)
      -- Add the two cases, and subtract a multiple of the axiom v + ¬v - 1.
      set p := allFalse K ((v, true) :: C).toFinset with hp
      set q := allFalse K ((v, false) :: C).toFinset with hq
      have add : Infers (Φ.twinEquations K) [p, q] (p + q) := by
        simpa using Infers.combine (Axiom := Φ.twinEquations K) 1 1 p q
      have subtract : Infers (Φ.twinEquations K) [p + q, allFalse K C.toFinset * (X (v, true) + X (v, false) - 1)]
          (allFalse K C.toFinset) := by
        refine cast (congrArg _ ?_) (Infers.combine 1 (-1) (p + q) (allFalse K C.toFinset * (X (v, true) + X (v, false) - 1)))
        rw [hp, hq, List.toFinset_cons, List.toFinset_cons, allFalse_insert (by simpa using ht),
          allFalse_insert (by simpa using hf)]
        simp only [map_neg, map_one, Bool.not_true, Bool.not_false]
        ring
      refine (DerivableAtCost.infer₂ subtract (.infer₂ add one zero) (derive_allFalse_mul_twin Φ _ _ v)).mono ?_
      have := (card_support_add_le p q).trans (Nat.add_le_add (card_allFalse _) (card_allFalse _))
      have := card_allFalse (K := K) C.toFinset
      have := C.toFinset_card_le
      omega
  obtain ⟨lines, derivation, -, last, size⟩ := derive h [] .nil (List.Subset.refl _)
  exact ⟨lines, ⟨derivation, by simpa [allFalse] using last⟩, size.trans_eq (by simp; ring)⟩

end CircuitBounds.CaseAnalysis
