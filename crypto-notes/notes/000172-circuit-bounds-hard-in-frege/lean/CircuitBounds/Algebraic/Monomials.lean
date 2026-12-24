import Shared.ProofSystems.Algebraic.Soundness
import Shared.ProofSystems.Resolution.Basic
/-!
# What it takes to fool a refutation with few monomials

Modulo the Boolean axioms, a polynomial is a function of the assignment. A refutation of size `S` uses a set `𝓜` of at
most `2S` monomials. A pseudo-expectation for `𝓜` excludes it in sum-of-squares, and a pseudo-ideal for `𝓜` excludes it in
polynomial calculus and in resolution. Both may be chosen after `𝓜` is known.
-/
noncomputable section
namespace CircuitBounds.Algebraic
open ProofSystems MvPolynomial
variable {V K K' : Type} [Field K] [Field K']

/-! ## Monomials as functions -/

/-- A product of variables and twin variables, given by its literals. -/
abbrev Monomial (V : Type) := Finset (Literal V)

def Monomial.Holds (m : Monomial V) (x : V → Bool) : Prop := ∀ l ∈ m, x l.1 = l.2

open Classical in
def Monomial.value (K : Type) [Field K] (m : Monomial V) (x : V → Bool) : K := if m.Holds x then 1 else 0

/-- The polynomials all of whose monomials are in `𝓜`. -/
def combinations (K : Type) [Field K] (𝓜 : Finset (Monomial V)) : Submodule K ((V → Bool) → K) :=
  Submodule.span K (Monomial.value K '' (𝓜 : Set (Monomial V)))

theorem value_mem_combinations {𝓜 : Finset (Monomial V)} {m : Monomial V} (h : m ∈ 𝓜) : m.value K ∈ combinations K 𝓜 :=
  Submodule.subset_span ⟨m, h, rfl⟩

variable [DecidableEq V] {Φ : CNF V} {𝓜 : Finset (Monomial V)}

/-- The monomial that is 1 where the clause is false. -/
def Monomial.ofClause (A : Clause V) : Monomial V := A.toFinset.image fun l => (l.1, !l.2)

@[simp] theorem Monomial.holds_ofClause (A : Clause V) (x : V → Bool) : (ofClause A).Holds x ↔ ¬A.Holds x := by
  simp only [Holds, ofClause, Finset.forall_mem_image, List.mem_toFinset, Clause.Holds, not_exists, not_and, Bool.eq_not]

/-- Some one clause of `Φ` is false wherever the monomial is 1. -/
def Monomial.Contradicts (m : Monomial V) (Φ : CNF V) : Prop := ∃ A ∈ Φ, ∀ x, A.Holds x → ¬m.Holds x

theorem Monomial.ofClause_contradicts {A C : Clause V} (mem : A ∈ Φ) (sub : A ⊆ C) : (ofClause C).Contradicts Φ :=
  ⟨A, mem, fun x holds => by simpa using holds.mono sub⟩

/-- On the monomials `𝓜`, the functional `E` behaves like an average over satisfying assignments. -/
structure PseudoExpectation (Φ : CNF V) (𝓜 : Finset (Monomial V)) (E : ((V → Bool) → ℝ) →ₗ[ℝ] ℝ) : Prop where
  one : E 1 = 1
  square : ∀ Q ∈ combinations ℝ 𝓜, 0 ≤ E (Q * Q)
  clause : ∀ m ∈ 𝓜, m.Contradicts Φ → ∀ P ∈ combinations ℝ 𝓜, E (P * m.value ℝ) = 0

/-- On the monomials `𝓜`, the space `I` behaves like a proper ideal that contains the clauses. -/
structure PseudoIdeal (Φ : CNF V) (𝓜 : Finset (Monomial V)) (I : Submodule K ((V → Bool) → K)) : Prop where
  proper : 1 ∉ I
  clause : ∀ m ∈ 𝓜, m.Contradicts Φ → m.value K ∈ I
  multiply : ∀ m ∈ 𝓜, ∀ P ∈ combinations K 𝓜, P ∈ I → m.value K * P ∈ I

/-! ## Formal polynomials -/

/-- A polynomial as a function of the assignment, with values in an extension field. -/
def onCube (ι : K →+* K') : MvPolynomial (Literal V) K →+* (V → Bool) → K' := RingHom.pi fun x => ι.comp (eval (twinPoint x))

omit [DecidableEq V] in
@[simp] theorem onCube_apply (ι : K →+* K') (p) (x : V → Bool) : onCube ι p x = ι (eval (twinPoint x) p) := rfl

def monomialsOf (p : MvPolynomial (Literal V) K) : Finset (Monomial V) := p.support.image Finsupp.support

theorem onCube_mem (ι : K →+* K') {p : MvPolynomial (Literal V) K} (sub : monomialsOf p ⊆ 𝓜) :
    onCube ι p ∈ combinations K' 𝓜 := by
  have power (e : Literal V →₀ ℕ) (x) : ∏ l ∈ e.support, (twinPoint x l : K) ^ e l = Monomial.value K e.support x := by
    unfold Monomial.value
    split_ifs with holds
    · exact Finset.prod_eq_one fun l hl => by simp [twinPoint, holds l hl]
    · obtain ⟨l, hl, wrong⟩ := not_forall₂.1 holds
      exact Finset.prod_eq_zero hl (by simp [twinPoint, wrong, Finsupp.mem_support_iff.1 hl])
  have expand : onCube ι p = ∑ e ∈ p.support, ι (p.coeff e) • Monomial.value K' e.support := funext fun x => by
    rw [onCube_apply, eval_eq, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [power]
    by_cases h : Monomial.Holds e.support x <;> simp [Monomial.value, h]
  rw [expand]
  exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (value_mem_combinations (sub (Finset.mem_image_of_mem _ he)))

theorem onCube_clause (ι : K →+* K') (A : Clause V) : onCube ι (A.twinMonomial K) = (Monomial.ofClause A).value K' :=
  funext fun x => by by_cases h : A.Holds x <;> simp [Clause.eval_twinMonomial, Monomial.value, h]

theorem exists_monomials (ps : List (MvPolynomial (Literal V) K)) :
    ∃ 𝓜 : Finset (Monomial V), 𝓜.card ≤ monomialCount ps ∧ ∀ p ∈ ps, monomialsOf p ⊆ 𝓜 := by
  induction ps with
  | nil => exact ⟨∅, by simp⟩
  | cons p ps ih =>
    obtain ⟨𝓜, few, all⟩ := ih
    exact ⟨monomialsOf p ∪ 𝓜, (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le few),
      List.forall_mem_cons.2 ⟨Finset.subset_union_left, fun q hq => (all q hq).trans Finset.subset_union_right⟩⟩

/-! ## Sum-of-squares -/

/-- A pseudo-expectation would turn the identity into `-1 ≥ 0`. -/
theorem no_pseudoExpectation (R : SumOfSquares Φ) :
    ∃ 𝓜 : Finset (Monomial V), 𝓜.card ≤ 2 * R.size ∧ ∀ E, ¬PseudoExpectation Φ 𝓜 E := by
  obtain ⟨written, few, all⟩ := exists_monomials (R.squared ++ List.ofFn R.multiplier)
  -- The clauses with a nonzero multiplier are not counted in the size, but their number is at most the size.
  let used := Finset.univ.biUnion fun j => (R.multiplier j).support.image fun _ => Monomial.ofClause (Φ.get j)
  have fewUsed : used.card ≤ R.size := calc
    used.card ≤ ∑ j, (R.multiplier j).support.card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
    _ ≤ R.size := by simp [SumOfSquares.size, monomialCount, List.sum_ofFn]
  refine ⟨written ∪ used, (Finset.card_union_le _ _).trans (two_mul R.size ▸ Nat.add_le_add few fewUsed), fun E fools => ?_⟩
  let fn := onCube (V := V) (RingHom.id ℝ)
  have small {p} (hp : p ∈ R.squared ++ List.ofFn R.multiplier) : fn p ∈ combinations ℝ (written ∪ used) :=
    onCube_mem _ ((all p hp).trans Finset.subset_union_left)
  have squares : 0 ≤ E (fn (R.squared.map (· ^ 2)).sum) := by
    simp only [map_list_sum, List.map_map]
    refine List.sum_nonneg (List.forall_mem_map.2 fun q hq => ?_)
    simpa [sq] using fools.square _ (small (List.mem_append_left _ hq))
  have clauses (j) : E (fn (R.multiplier j) * fn (Clause.twinMonomial ℝ (Φ.get j))) = 0 := by
    by_cases zero : R.multiplier j = 0
    · simp [zero]
    obtain ⟨e, he⟩ := support_nonempty.2 zero
    rw [onCube_clause]
    refine fools.clause _ (Finset.mem_union_right _ ?_)
      (Monomial.ofClause_contradicts (List.get_mem _ _) (List.Subset.refl _)) _ (small (by simp))
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image.2 ⟨e, he, rfl⟩⟩
  have identity : E (fn _) = E (-1) := congrArg E (funext R.identity)
  simp only [map_add, map_sum, map_mul, clauses, map_neg, fools.one, Finset.sum_const_zero] at identity
  linarith

/-! ## Polynomial calculus resolution -/

/-- An inference stays inside a pseudo-ideal, if `𝓜` contains one more monomial: its clause, or the variable that it
multiplies by. -/
theorem infers_mem (ι : K →+* K') {premises q} (rule : PolynomialCalculus.Infers (Φ.twinEquations K) premises q) :
    ∃ m : Monomial V, ∀ 𝓜 I, PseudoIdeal Φ 𝓜 I → m ∈ 𝓜 → (∀ p ∈ premises, monomialsOf p ⊆ 𝓜 ∧ onCube ι p ∈ I) →
      onCube ι q ∈ I := by
  have same {I : Submodule K' ((V → Bool) → K')} {P Q} (h : P ∈ I) (e : ∀ x, Q x = P x) : Q ∈ I := funext e ▸ h
  cases rule with
  | given isAxiom =>
    cases isAxiom with
    | @clause A hA =>
      exact ⟨.ofClause A, fun 𝓜 I ideal mem _ =>
        onCube_clause ι A ▸ ideal.clause _ mem (Monomial.ofClause_contradicts hA (List.Subset.refl _))⟩
    | boolean v => exact ⟨∅, fun _ I _ _ _ => same I.zero_mem fun x => by cases h : x v <;> simp [twinPoint, h]⟩
    | twin v => exact ⟨∅, fun _ I _ _ _ => same I.zero_mem fun x => by cases h : x v <;> simp [twinPoint, h]⟩
  | combine a b p q =>
    refine ⟨∅, fun _ I _ _ ih => ?_⟩
    exact same (I.add_mem (I.smul_mem (ι a) (ih p (by simp)).2) (I.smul_mem (ι b) (ih q (by simp)).2)) (by simp)
  | multiply l p =>
    refine ⟨{l}, fun 𝓜 I ideal mem ih => ?_⟩
    have ⟨small, inIdeal⟩ := ih p (by simp)
    refine same (ideal.multiply _ mem _ (onCube_mem ι small) inIdeal) fun x => ?_
    have holds : Monomial.Holds {l} x ↔ x l.1 = l.2 := by simp only [Monomial.Holds, Finset.mem_singleton, forall_eq]
    by_cases h : x l.1 = l.2 <;> simp [twinPoint, Monomial.value, holds, h]

/-- A pseudo-ideal would contain every line, and so the last line 1. -/
theorem no_pseudoIdeal_of_polynomialCalculus (ι : K →+* K') {lines}
    (refutation : PolynomialCalculus.Refutation (Φ.twinEquations K) lines) :
    ∃ 𝓜 : Finset (Monomial V), 𝓜.card ≤ 2 * monomialCount lines ∧ ∀ I : Submodule K' _, ¬PseudoIdeal Φ 𝓜 I := by
  obtain ⟨derivation, last⟩ := refutation
  suffices h : ∃ 𝓜₀ : Finset (Monomial V), 𝓜₀.card ≤ 2 * monomialCount lines ∧
      ∀ 𝓜 I, 𝓜₀ ⊆ 𝓜 → PseudoIdeal Φ 𝓜 I → ∀ p ∈ lines, monomialsOf p ⊆ 𝓜 ∧ onCube ι p ∈ I by
    obtain ⟨𝓜, few, all⟩ := h
    exact ⟨𝓜, few, fun I ideal => ideal.proper (map_one (onCube (V := V) ι) ▸ (all 𝓜 I subset_rfl ideal 1 last).2)⟩
  clear last
  induction derivation with
  | nil => exact ⟨∅, by simp⟩
  | @cons earlier premises q _ rule sub ih =>
    obtain ⟨𝓜₀, few, all⟩ := ih
    rw [show monomialCount (q :: earlier) = q.support.card + monomialCount earlier from rfl]
    obtain rfl | nonzero := eq_or_ne q 0
    · exact ⟨𝓜₀, by omega, fun 𝓜 I has ideal => List.forall_mem_cons.2 ⟨by simp [monomialsOf], all 𝓜 I has ideal⟩⟩
    obtain ⟨m, step⟩ := infers_mem ι rule
    refine ⟨insert m (monomialsOf q ∪ 𝓜₀), ?_, fun 𝓜 I has ideal => ?_⟩
    · have : 0 < q.support.card := (support_nonempty.2 nonzero).card_pos
      have : (monomialsOf q).card ≤ q.support.card := Finset.card_image_le
      have := Finset.card_insert_le m (monomialsOf q ∪ 𝓜₀)
      have := Finset.card_union_le (monomialsOf q) 𝓜₀
      omega
    · rw [Finset.insert_subset_iff, Finset.union_subset_iff] at has
      have old := all 𝓜 I has.2.2 ideal
      exact List.forall_mem_cons.2 ⟨⟨has.2.1, step 𝓜 I ideal has.1 fun p hp => old p (sub hp)⟩, old⟩

/-! ## Resolution -/

/-- A pseudo-ideal would contain the monomial of every line. As we may multiply by a whole monomial at once, the number of
variables plays no part. -/
theorem no_pseudoIdeal_of_resolution {lines} (refutation : Resolution.Refutation Φ lines) :
    ∃ 𝓜 : Finset (Monomial V), 𝓜.card ≤ lines.length ∧ ∀ I : Submodule K _, ¬PseudoIdeal Φ 𝓜 I := by
  refine ⟨lines.toFinset.image .ofClause, Finset.card_image_le.trans (List.toFinset_card_le _), fun I ideal => ?_⟩
  let falsity (A : Clause V) := (Monomial.ofClause A).value K
  have mem {A} (h : A ∈ lines) := Finset.mem_image_of_mem Monomial.ofClause (List.mem_toFinset.2 h)
  have same {P Q} (h : P ∈ I) (e : ∀ x, Q x = P x) : Q ∈ I := funext e ▸ h
  suffices all : ∀ C ∈ lines, falsity C ∈ I from
    ideal.proper (same (all [] refutation.2) fun x => by simp [falsity, Monomial.value, Clause.Holds])
  refine refutation.1.forall_mem_within (P := (falsity · ∈ I)) fun premises C rule hC sub ih => ?_
  have times {A} (h : A ∈ premises) : falsity C * falsity A ∈ I :=
    ideal.multiply _ (mem hC) _ (value_mem_combinations (mem (sub h))) (ih A h)
  have weakening {A} (h : A ∈ premises) (weaker : A ⊆ C) : falsity C ∈ I := same (times h) fun x => by
    by_cases holds : C.Holds x
    · simp [falsity, Monomial.value, holds]
    · simp [falsity, Monomial.value, holds, mt (Clause.Holds.mono · weaker) holds]
  cases rule with
  | clause hA weaker => exact ideal.clause _ (mem hC) (Monomial.ofClause_contradicts hA weaker)
  | weaken weaker => exact weakening (by simp) weaker
  | @resolve A B _ v hA hB =>
    by_cases inA : (v, true) ∈ A
    case neg => exact weakening (A := A) (by simp) fun l hl => (List.mem_cons.1 (hA hl)).resolve_left fun e => inA (e ▸ hl)
    by_cases inB : (v, false) ∈ B
    case neg => exact weakening (A := B) (by simp) fun l hl => (List.mem_cons.1 (hB hl)).resolve_left fun e => inB (e ▸ hl)
    -- Where the resolvent is false, exactly one premise is false.
    refine same (I.add_mem (times (A := A) (by simp)) (times (A := B) (by simp))) fun x => ?_
    by_cases holds : C.Holds x
    · simp [falsity, Monomial.value, holds]
    have premise {A : Clause V} {b} (sub : A ⊆ (v, b) :: C) (has : (v, b) ∈ A) : A.Holds x ↔ x v = b := by
      refine ⟨fun ⟨l, hl, e⟩ => ?_, fun e => ⟨_, has, e⟩⟩
      obtain rfl | hl := List.mem_cons.1 (sub hl)
      exacts [e, (holds ⟨l, hl, e⟩).elim]
    cases e : x v <;> simp [falsity, Monomial.value, holds, premise hA inA, premise hB inB, e]

end CircuitBounds.Algebraic
