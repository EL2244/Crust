import DegreeFalls.Regularity.Rename
import DegreeFalls.Transfer

/-!
# Combining examples

Theorem 2.1 is also a means of combining examples. Each bilinear example shows that almost all bilinear systems are
regular in its bidegree, so one system is regular in all these bidegrees at once. As a list of quadratic forms, that
system is regular up to a total degree.
-/

namespace DegreeFalls
open Finset Λ

/-- Some list of `M` binary bilinear forms in `m + n` variables is regular up to `(a, b)`. -/
def HasBilinearExample (M m n a b : ℕ) : Prop := ∃ f : Bilinears M m n, f.RegularUpTo a b

/-- Some list of `M` binary quadratic forms in `n` variables is regular up to `D`. -/
def HasQuadraticExample (M n D : ℕ) : Prop := ∃ f : Quadratics M n, f.RegularUpTo D

variable {M M' m n a b D s : ℕ}

/-! ## The lowest degrees, and fewer forms -/

theorem Bilinears.regularUpTo_of_zero (f : Bilinears M m n) (zero : a = 0 ∨ b = 0) : f.RegularUpTo a b :=
  Bilinears.regularUpTo_iff.2 <| .of_no_multipliers fun _ _ _ le => by
    simp only [Set.mem_Iic, Prod.le_def, Prod.fst_add, Prod.snd_add] at le
    omega

theorem Quadratics.regularUpTo_of_lt (f : Quadratics M n) (lt : D < 2) : f.RegularUpTo D :=
  Quadratics.regularUpTo_iff.2 <| .of_no_multipliers fun _ _ _ (le : _ + 2 ≤ D) => by omega

theorem HasBilinearExample.of_le : HasBilinearExample M' m n a b → M ≤ M' → HasBilinearExample M m n a b :=
  fun ⟨f, reg⟩ le => ⟨fun i => f (Fin.castLE le i), Bilinears.regularUpTo_iff.2 <|
    (Bilinears.regularUpTo_iff.1 reg).comp f.graded (isLowerSet_Iic _) (Fin.castLE le) (by simp) (by simp)⟩

/-- A regular system is still regular if some of its equations are dropped. -/
theorem Quadratics.RegularUpTo.sublist {f : Quadratics M' n} (reg : f.RegularUpTo D) {φ : Fin M → Fin M'}
    (injective : Function.Injective φ) : Quadratics.RegularUpTo (fun i => f (φ i)) D :=
  Quadratics.regularUpTo_iff.2 <|
    (Quadratics.regularUpTo_iff.1 reg).comp f.graded (isLowerSet_Iic _) φ (by simp) fun _ _ _ _ eq => injective eq

theorem HasQuadraticExample.of_le : HasQuadraticExample M' n D → M ≤ M' → HasQuadraticExample M n D :=
  fun ⟨_, reg⟩ le => ⟨_, reg.sublist (Fin.castLE_injective le)⟩

/-! ## From examples to random forms -/

theorem HasQuadraticExample.pr_le (h : HasQuadraticExample (M + s) n D) :
    (unif (Quadratics M n)).pr (fun f => ¬ f.RegularUpTo D) ≤ monomialsUpTo n D / 2 ^ s := by
  obtain lt | le := lt_or_ge D 2
  · rw [Law.pr_eq_zero _ fun f => not_not.2 (Quadratics.regularUpTo_of_lt f lt)]
    positivity
  · exact one_example_is_enough.1 n M s D le h

/-- The union bound over a set `B` of bidegrees, each with its own example and with at most `ρ` monomials. -/
theorem pr_exists_not_regularUpTo_le (B : Finset (ℕ × ℕ)) {ρ : ℕ}
    (few : ∀ d ∈ B, monomialsUpTo m d.1 * monomialsUpTo n d.2 ≤ ρ)
    (examples : ∀ d ∈ B, HasBilinearExample (M + s) m n d.1 d.2) :
    (unif (Bilinears M m n)).pr (fun f => ∃ d ∈ B, ¬ f.RegularUpTo d.1 d.2) ≤ (#B * ρ : ℕ) / 2 ^ s := by
  rw [Nat.cast_mul, mul_div_assoc]
  refine Law.pr_exists_mem_le_card_mul _ _ fun d hd => ?_
  by_cases zero : d.1 = 0 ∨ d.2 = 0
  · rw [Law.pr_eq_zero _ fun f => not_not.2 (Bilinears.regularUpTo_of_zero f zero)]
    positivity
  · refine (one_example_is_enough.2 m n M s d.1 d.2 (by omega) (by omega) (examples d hd)).trans ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast few d hd) (by positivity)

/-! ## From bilinear to quadratic forms -/

/-- Bilinear forms that are regular in all bidegrees of total degree `D` are a quadratic example, once their variables
are numbered consecutively. -/
theorem Bilinears.hasQuadraticExample (f : Bilinears M m n) (reg : ∀ a b, a + b = D → f.RegularUpTo a b) :
    HasQuadraticExample M (m + n) D := by
  let e := finSumFinEquiv (m := m) (n := n)
  let g : Quadratics M (m + n) := fun i t => coeff t.1 (rename e (f.form i))
  have form (i) : g.form i = rename e (f.form i) := by
    have quadratic : rename e (f.form i) ∈ forms 𝔽₂ (fun _ => 1) 2 :=
      rename_mem_piece (fun _ => rfl) (f.form_quadratic i)
    refine (Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun t ht => ?_) fun _ => rfl).trans
      (sum_coeff_smul_monomial (rename e (f.form i)))
    rw [mem_supported.1 quadratic t (by simpa using ht), zero_smul]
  refine ⟨g, Quadratics.regularUpTo_iff.2 ?_⟩
  rw [funext form]
  exact (Bilinears.regular_total reg).rename_equiv e fun _ => rfl

theorem monomialsUpTo_mul_le (m n a b : ℕ) : monomialsUpTo m a * monomialsUpTo n b ≤ monomialsUpTo (m + n) (a + b) := by
  have : #{t : Finset (Fin m ⊕ Fin n) | #t.toLeft ≤ a ∧ #t.toRight ≤ b} ≤
      #{t : Finset (Fin m ⊕ Fin n) | #t ≤ a + b} := by
    refine card_le_card fun t => ?_
    simp only [mem_filter, mem_univ, true_and, ← card_toLeft_add_card_toRight (u := t)]
    omega
  simpa only [card_filter_bidegree, card_filter_card_le, Fintype.card_sum, Fintype.card_fin] using this

/-- Bilinear examples for all ways of dividing the degree `D` give one quadratic example, at the cost of `s` spare
forms. -/
theorem hasQuadraticExample_of_bilinear (spare : (D + 1) * monomialsUpTo (m + n) D < 2 ^ s)
    (examples : ∀ a b, a + b = D → HasBilinearExample (M + s) m n a b) : HasQuadraticExample M (m + n) D := by
  have likely := pr_exists_not_regularUpTo_le (antidiagonal D) (ρ := monomialsUpTo (m + n) D)
    (fun d hd => mem_antidiagonal.1 hd ▸ monomialsUpTo_mul_le m n d.1 d.2)
    fun d hd => examples _ _ (mem_antidiagonal.1 hd)
  rw [Nat.card_antidiagonal] at likely
  obtain ⟨f, -, reg⟩ := Law.exists_not_of_pr_lt_one _
    (likely.trans_lt ((div_lt_one (by positivity)).2 (by exact_mod_cast spare)))
  exact f.hasQuadraticExample fun a b eq => by_contra fun bad => reg ⟨(a, b), mem_antidiagonal.2 eq, bad⟩

end DegreeFalls
