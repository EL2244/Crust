import EquivalenceEncryption.Definitions.Scheme
import EquivalenceEncryption.Definitions.Security

/-! # Hardness and reductions -/

noncomputable section
namespace EquivalenceEncryption
open Matrix Complexity Cryptography
variable {p : OddPrime} {n t : ℕ}

/-- **The assumption:** every efficient algorithm solves a random instance with negligible probability. -/
def Hard (𝓜 : Model) (G : Symmetry) (p : ℕ → OddPrime) : Prop :=
  ∀ A : ∀ k, Instance (p k) (4 * k) → Law (Table (p k) (4 * k)), 𝓜.HasAlgorithm A → Negligible fun k => success G (A k)

/-! ## How the reduction of Theorem 9.5 uses an attacker -/

/-- Replaces the entries of `U` in the cells `Z` by independent uniform values. -/
def overwrite (Z : Finset (Fin n × Fin n)) (U : Table p n) : Law (Table p n) :=
  (unif (Table p n)).map fun R => of fun i j => if (i, j) ∈ Z then R i j else U i j

/-- An encryption in which every table has been overwritten on `Z`. -/
def encryptOverwritten (B t : ℕ) (I : Instance p n) (Z : Finset (Fin n × Fin n)) : List Bool → Law (Ciphertext p n t) :=
  bitByBit t fun bit => (tableFor B I bit).bind (overwrite Z)

/-- The binary search has one test for each row and each binary digit of a column's number. -/
abbrev Test (n : ℕ) : Type := Fin n × Fin (Nat.clog 2 n)

/-- The cells of the row whose columns have a 1 in that digit. -/
def testedCells (test : Test n) : Finset (Fin n × Fin n) := {z | z.1 = test.1 ∧ z.2.val.testBit test.2.val}

/-- For each test, the results of `q` IND-CPA experiments in which its cells are overwritten. So the attacker is run
`n ⌈lg n⌉ q` times, and started anew each time. -/
def testResults (B q : ℕ) (I : Instance p n) (S : Strategy (Ciphertext p n t)) : Law (Test n → List Bool) :=
  Law.pi fun test => ((wins S (encryptOverwritten B t I (testedCells test))).iid (Fin q)).map List.ofFn

/-! ## Reductions among the three problems -/

/-- The problem for `G` reduces to the problem for `G'` in polynomial time, with one call. For `n ≥ 2¹¹` and `p ≥ 20⁴`, this lowers
the probability of success by at most `2⁻ⁿ`. The machine `ask` makes the new instance and a table to keep, and `answer` turns that
table and the solver's output into its own output. -/
def ReducesTo (G G' : Symmetry) : Prop :=
  ∃ (ask : ∀ p n, Instance p n → Law (Instance p n × Table p n)) (answer : ∀ p n, Table p n × Table p n → Table p n),
    (PPT fun a : OddPrime × ℕ => ask a.1 a.2) ∧ (Efficient fun a : OddPrime × ℕ => answer a.1 a.2) ∧
    ∀ (p : OddPrime) (n : ℕ), 4 ∣ n → 2 ^ 11 ≤ n → 20 ^ 4 ≤ p.val → ∀ A : Instance p n → Law (Table p n),
      success G' A - (1 / 2 ^ n : ℝ) ≤
        success G fun I => (ask p n I).bind fun (I', kept) => (A I').map fun M => answer p n (kept, M)

end EquivalenceEncryption
