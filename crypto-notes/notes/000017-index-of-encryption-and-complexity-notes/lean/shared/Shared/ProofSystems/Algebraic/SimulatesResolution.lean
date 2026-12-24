import Shared.ProofSystems.Algebraic
import Shared.ProofSystems.Resolution.Simulation
import Shared.Algebra.MvPolynomial.Basic
/-!
# Polynomial calculus resolution simulates resolution

With twin variables a clause is one monomial, and a step of resolution takes a number of monomials that is linear in the
number of variables (Alekhnovich, Ben-Sasson, Razborov and Wigderson).
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
open MvPolynomial Finset
variable {V : Type} (K : Type) [Field K] [DecidableEq V]

/-- The monomial that is 1 where all the literals in `s` are false. -/
def allFalse (s : Finset (Literal V)) : MvPolynomial (Literal V) K := ∏ l ∈ s, X (l.1, !l.2)

variable {K}

theorem allFalse_insert {s : Finset (Literal V)} {l : Literal V} (h : l ∉ s) :
    allFalse K (insert l s) = X (l.1, !l.2) * allFalse K s := prod_insert h

theorem allFalse_eq_monomial (s : Finset (Literal V)) : ∃ e, allFalse K s = monomial e 1 :=
  ⟨_, (monomial_sum_one s fun l => Finsupp.single (l.1, !l.2) 1).symm⟩

private theorem card_monomial {σ : Type} (e : σ →₀ ℕ) (a : K) : (MvPolynomial.support (monomial e a)).card ≤ 1 :=
  (card_le_card support_monomial_subset).trans (card_singleton _).le

private theorem card_add {p q : MvPolynomial (Literal V) K} {a b : ℕ} (hp : p.support.card ≤ a) (hq : q.support.card ≤ b) :
    (MvPolynomial.support (p + q)).card ≤ a + b :=
  (card_le_card support_add).trans ((card_union_le _ _).trans (add_le_add hp hq))

theorem card_allFalse (s : Finset (Literal V)) : (allFalse K s).support.card ≤ 1 := by
  obtain ⟨e, he⟩ := allFalse_eq_monomial (K := K) s
  rw [he]; exact card_monomial e 1

theorem card_allFalse_mul_twin (s : Finset (Literal V)) (v : V) :
    (MvPolynomial.support (allFalse K s * (X (v, true) + X (v, false) - 1))).card ≤ 3 := by
  obtain ⟨e, he⟩ := allFalse_eq_monomial (K := K) s
  rw [he, mul_sub, mul_add, mul_one, X, X, monomial_mul_monomial, monomial_mul_monomial, sub_eq_add_neg, ← map_neg]
  exact card_add (card_add (card_monomial ..) (card_monomial ..)) (card_monomial ..)

/-- The axiom `v + ¬v - 1` is multiplied by a monomial, one variable at a time. -/
theorem derive_allFalse_mul_twin (Φ : CNF V) (given) (s : Finset (Literal V)) (v : V) :
    DerivableAtCost (Infers (Φ.twinEquations K)) (fun p => p.support.card) given
      (allFalse K s * (X (v, true) + X (v, false) - 1)) (3 * s.card + 3) := by
  induction s using Finset.induction with
  | empty =>
    refine (DerivableAtCost.infer₀ (.given ?_)).mono ((card_allFalse_mul_twin ∅ v).trans (by simp))
    simpa [allFalse] using CNF.twinEquations.twin (K := K) (Φ := Φ) v
  | insert l s h ih =>
    refine (DerivableAtCost.infer₁ ?_ ih).mono ?_
    · rw [allFalse_insert h, mul_assoc]; exact .multiply _ _
    · have := card_allFalse_mul_twin (K := K) (insert l s) v
      rw [card_insert_of_notMem h]; omega

theorem imitation [Fintype V] (Φ : CNF V) :
    Resolution.Imitation Φ (Infers (Φ.twinEquations K)) (fun p => p.support.card) (fun A => allFalse K A.toFinset)
      1 (6 * Fintype.card V + 6) where
  congr A B h := congrArg _ (by ext l; simp only [List.mem_toFinset, h])
  clause A h :=
    (DerivableAtCost.infer₀ (l := allFalse K A.toFinset) (.given (CNF.twinEquations.clause h))).mono
      ((card_allFalse _).trans (by omega))
  add_literal A l h := by
    refine (DerivableAtCost.infer ?_ (List.Subset.refl _)).mono (card_allFalse _)
    rw [List.toFinset_cons, allFalse_insert (by simpa using h)]; exact .multiply _ _
  cut A v ht hf := by
    -- Add the two premises, and subtract the product of the conclusion with `v + ¬v - 1`.
    set p := allFalse K ((v, true) :: A).toFinset with hp
    set q := allFalse K ((v, false) :: A).toFinset with hq
    have add : Infers (Φ.twinEquations K) [p, q] (p + q) := by simpa using Infers.combine (Axiom := Φ.twinEquations K) 1 1 p q
    have subtract : Infers (Φ.twinEquations K) [p + q, allFalse K A.toFinset * (X (v, true) + X (v, false) - 1)]
        (allFalse K A.toFinset) := by
      refine cast (congrArg _ ?_) (Infers.combine 1 (-1) (p + q) (allFalse K A.toFinset * (X (v, true) + X (v, false) - 1)))
      rw [hp, hq, List.toFinset_cons, List.toFinset_cons, allFalse_insert (by simpa using ht),
        allFalse_insert (by simpa using hf)]
      simp only [map_neg, map_one, Bool.not_true, Bool.not_false]; ring
    refine (DerivableAtCost.infer₂ subtract (.infer add (List.Subset.refl _)) (derive_allFalse_mul_twin Φ _ _ v)).mono ?_
    have h₁ : (MvPolynomial.support (p + q)).card ≤ 1 + 1 := card_add (card_allFalse _) (card_allFalse _)
    have h₂ := card_allFalse (K := K) A.toFinset
    have h₃ : A.toFinset.card ≤ Fintype.card V * 2 := by simpa using card_le_univ A.toFinset
    omega

/-- A resolution refutation with `S` lines, of a CNF in `n` variables, gives a PCR refutation with at most
`(10 n + 6) S` monomials. -/
theorem _root_.ProofSystems.Resolution.Refutation.toPCR [Fintype V] {Φ R : CNF V} (h : Resolution.Refutation Φ R)
    (K : Type) [Field K] :
    ∃ lines, PolynomialCalculus.Refutation (Φ.twinEquations K) lines ∧
      monomialCount lines ≤ (10 * Fintype.card V + 6) * R.length := by
  obtain ⟨lines, hd, hmem, hlen⟩ := (imitation (K := K) Φ).refutation (literals := univ.toList) (by simp) h
  exact ⟨lines, ⟨hd, by simpa [allFalse] using hmem⟩, hlen.trans (Nat.mul_le_mul_right _ (by simp; omega))⟩

end ProofSystems.PolynomialCalculus
