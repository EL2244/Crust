import Nechiporuk.Definitions.Functions
import Nechiporuk.Definitions.Method
import Shared.Algebra.MvPolynomial.Defs
import Shared.Complexity.Definitions.PolyTime

/-!
# What is proved

The numbers are those of the paper. The constants of O and Ω are written out, in front of the field, since they do not depend
on it. `∀ᶠ k in atTop` means "for all large `k`".
-/

noncomputable section

namespace Nechiporuk

open Filter Real

/-- n^(3/2) / log n, the most that Nechiporuk's method can prove. -/
def nechiporukRate (n : ℝ) : ℝ := n ^ (3 / 2 : ℝ) / logb 2 n

/-- n^(3/2) / √(log n). -/
def improvedRate (n : ℝ) : ℝ := n ^ (3 / 2 : ℝ) / √(logb 2 n)

/-! ## The two theorems of the introduction -/

/-- **Theorem 1.1.** A nondeterministic or parity branching program that accepts exactly when two words are equal has size
Ω(n^(3/2) / √(log n)). -/
def TwoEqualWordsAreHard : Prop :=
  ∃ c > 0, ∀ᶠ b in atTop,
    let f := twoEqualWords b
    ∀ G : Network _, G.Acyclic → (∀ x, G.Accepts x ↔ f x) ∨ (∀ x, Odd (G.pathCount x) ↔ f x) →
      c * improvedRate (numVariables f) ≤ G.size

/-- **Theorem 1.2.** Over every field, an algebraic branching program for the determinant has Ω(k^(5/2)) occurrences of
variables. -/
def DeterminantIsHard : Prop :=
  ∃ c > 0, ∀ᶠ k : ℕ in atTop, ∀ (K : Type) [Field K] (P : AlgebraicProgram K (Fin k × Fin k)),
    P.polynomial = (genericMatrix K k).det → c * (k : ℝ) ^ (5 / 2 : ℝ) ≤ P.occurrences

/-! ## Section 4: the models -/

/-- Every Boolean function is computed in each of the five models, so the least sizes are those of actual programs. Likewise
every function to `K` is the value of an arithmetic program, and every polynomial has an algebraic program. -/
def LeastSizesAreAttained : Prop :=
  ∀ (K ι : Type) [Field K] [Fintype ι],
    (∀ f : BooleanFunction ι,
      (∃ G : Network ι, (∀ x, G.Accepts x ↔ f x) ∧ G.size = RS f) ∧
      (∃ G : Network ι, G.Acyclic ∧ (∀ x, G.Accepts x ↔ f x) ∧ G.size = NBP f) ∧
      (∃ G : Network ι, G.Acyclic ∧ (∀ x, Odd (G.pathCount x) ↔ f x) ∧ G.size = ParityBP f) ∧
      (∃ P : ArithmeticProgram K ι, (∀ x, P.value x ≠ 0 ↔ f x) ∧ P.size = AP K f) ∧
      (∃ P : SpanProgram K ι, (∀ x, P.Accepts x ↔ f x) ∧ P.size = SP K f)) ∧
    (∀ f : (ι → Bool) → K, ∃ P : ArithmeticProgram K ι, P.value = f) ∧
    ∀ f : MvPolynomial ι K, ∃ P : AlgebraicProgram K ι, P.polynomial = f

/-- **(4.1).** Arithmetic programs contain nondeterministic and parity programs. Over a finite field they can be
complemented. -/
def RelationsBetweenModels : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : BooleanFunction ι),
    RS f ≤ NBP f ∧ AP ℚ f ≤ NBP f ∧ AP (ZMod 2) f = ParityBP f ∧ ParityBP fᶜ = ParityBP f ∧
    ∀ (F : Type) [Field F] [Fintype F], AP F fᶜ ≤ (Fintype.card F - 1) * AP F f

/-- **(4.2), Nechiporuk's bound.** It holds with cycles too, and for span programs over F₂. -/
def NechiporuksBound : Prop :=
  ∀ (ι : Type) [Fintype ι] (f : BooleanFunction ι) (l : ℕ) (Y : Fin l → Set ι), DisjointBlocks Y →
    ∀ size ∈ [RS f, NBP f, ParityBP f, SP (ZMod 2) f], nechiporukSum f Y ≤ (size : ℕ)

/-- Nechiporuk's bound is the same for a function and its complement, and is never more than O(n^(3/2) / log n). -/
def NechiporuksCeiling : Prop :=
  ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (f : BooleanFunction ι) (l : ℕ) (Y : Fin l → Set ι),
    2 ≤ numVariables f → DisjointBlocks Y →
      nechiporukSum fᶜ Y = nechiporukSum f Y ∧ nechiporukSum f Y ≤ C * nechiporukRate (numVariables f)

/-! ## Section 5: the rank bound, and two equal words -/

/-- **Lemma 5.4(a), the rank bound.** If `h` edges read the block, then M_r has rank at most exp(π (h + 1) √(2r/3)). -/
def RankBound : Prop :=
  ∀ (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] (P : ArithmeticProgram K ι) (Y : Set ι) (r : ℕ), 1 ≤ r →
    (productMatrix P.value Y r).rank ≤ exp (π * (P.reads Y + 1) * √(2 * r / 3))

/-- **Lemma 5.4(b).** For a nondeterministic program, the same bound holds for the cover number of M_r. -/
def CoverBound : Prop :=
  ∀ (ι : Type) (G : Network ι) (Y : Set ι) (r : ℕ), G.Acyclic → 1 ≤ r →
    ∃ N : ℕ, N ≤ exp (π * (G.reads Y + 1) * √(2 * r / 3)) ∧ HasCover G.Accepts Y r N

/-- **Theorem 5.1**, the exact form of Theorem 1.1, over every field. -/
def TwoEqualWordsExactly : Prop :=
  ∀ (K : Type) [Field K] (b : ℕ),
    let m : ℝ := 2 ^ b
    m * (0.27 * b * √(m - 1) - 1) ≤ AP K (twoEqualWords b)

/-! ## Section 6: the table look-up -/

/-- **Theorem 6.1(a)**, the exact lower bound. -/
def StorageAccessExactly : Prop :=
  ∀ (K : Type) [Field K] (b : ℕ),
    let m : ℝ := 2 ^ b
    m * (0.27 * b * √m - 1) ≤ AP K (storageAccess b)

/-- **Theorem 6.1(a): the bound is tight.** Without cycles, the look-up has size Θ(n^(3/2) / √(log n)). -/
def StorageAccessWithoutCycles : Prop :=
  ∃ c > 0, ∃ C : ℝ, ∀ᶠ b in atTop, ∀ (K : Type) [Field K],
    let f := storageAccess b
    let rate := improvedRate (numVariables f)
    ∀ size ∈ [NBP f, ParityBP f, AP K f], c * rate ≤ (size : ℕ) ∧ (size : ℕ) ≤ C * rate

/-- **Theorem 6.1(b), (c), (d) and the remark after it: cycles defeat the bound.** With cycles the size falls back to
Nechiporuk's Θ(n^(3/2) / log n). So it does for the complement, and for span programs. -/
def StorageAccessWithCycles : Prop :=
  ∃ c > 0, ∃ C : ℝ, ∀ᶠ b in atTop,
    let f := storageAccess b
    let rate := nechiporukRate (numVariables f)
    (∀ size ∈ [RS f, NBP fᶜ, SP (ZMod 2) f], c * rate ≤ (size : ℕ) ∧ (size : ℕ) ≤ C * rate) ∧
    ∀ (K : Type) [Field K], SP K f ≤ C * rate

open Classical in
/-- **Theorem 6.1(c).** The small network has no cycle at any one input, and at most one accepting path. -/
def StorageAccessUnambiguously : Prop :=
  ∃ C : ℝ, ∀ᶠ b in atTop,
    let f := storageAccess b
    ∃ G : Network _, G.size ≤ C * nechiporukRate (numVariables f) ∧
      ∀ x, (G.subgraph x).Acyclic ∧ G.pathCount x = if f x then 1 else 0

/-! ## Section 7: the determinant -/

/-- **Theorem 7.1**, the exact form of Theorem 1.2. The program need only be right on matrices of zeros and ones. -/
def DeterminantExactly : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ) (P : ArithmeticProgram K (Fin k × Fin k)), 2 ≤ k →
    (∀ x, P.value x = (bitMatrix K x).det) ∨ (∀ x, P.value x = (bitMatrix K x).permanent) →
      let κ : ℝ := (k / 2 : ℕ)
      k * (0.27 * κ ^ 2 / √(2 * κ - 1) - 1) ≤ P.size

/-! ## Section 8: graph problems, and gaps between the models -/

/-- **Theorem 8.1.** Linear systems, no path through four layers, no triangle, and an odd number of paths. -/
def SystemsPathsAndTriangles : Prop :=
  ∀ (K : Type) [Field K] (k : ℕ), 2 ≤ k →
    (∀ size ∈ [AP K (feasibleSystem k), AP K (somePath k)ᶜ, AP K (triangle (3 * k))ᶜ],
      k * (0.27 * (k : ℝ) ^ (3 / 2 : ℝ) - 1) ≤ (size : ℕ)) ∧
    k * (0.27 * ((k : ℝ) ^ 2 - k - 1) / √k - 1) ≤ NBP (oddPaths k)

/-- **Theorem 8.2(a).** Connectivity, perfect matching and nonsingularity need size k^(5/2) / 2^O(√(log k)). -/
def ConnectivityIsHard : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ (K L : Type) [Field K] [Field L],
    ∀ size ∈ [AP K (connectivity k), AP K (perfectMatching k), AP K (singular L k)ᶜ],
      (k : ℝ) ^ (5 / 2 : ℝ) / 2 ^ (C * √(logb 2 k)) ≤ (size : ℕ)

/-- **Theorem 8.2(b) and (c)**, with the consequences for parity programs that the paper draws from it and from Theorem 7.1.
All of these need size Ω(k^(5/2)). -/
def NonConnectivityIsHard : Prop :=
  ∃ c > 0, ∀ᶠ k : ℕ in atTop, ∀ (K : Type) [Field K],
    ∀ size ∈ [AP K (connectivity k)ᶜ, AP K (perfectMatching k)ᶜ, AP K (singular ℚ k), NBP (singular (ZMod 2) k)ᶜ,
        ParityBP (connectivity k), ParityBP (perfectMatching k), ParityBP (singular (ZMod 2) k)],
      c * (k : ℝ) ^ (5 / 2 : ℝ) ≤ (size : ℕ)

/-- The functions `f k` have size O(n) in the measure `easy`, and Ω(n^(5/4)) in the measure `hard`. -/
def Separates {ι : ℕ → Type} [∀ k, Fintype (ι k)] (f : ∀ k, BooleanFunction (ι k))
    (easy hard : ∀ {κ : Type}, BooleanFunction κ → ℕ) : Prop :=
  ∃ c > 0, ∃ C : ℝ, ∀ᶠ k in atTop,
    let n : ℝ := numVariables (f k)
    easy (f k) ≤ C * n ∧ c * n ^ (5 / 4 : ℝ) ≤ hard (f k)

/-- **Corollary 8.3(c), (d), (e).** The size can rise from O(n) to Ω(n^(5/4)) when a nondeterministic program is
complemented, and when a nondeterministic or parity program is rewritten as one of the other kind. -/
def GapsBetweenModels : Prop :=
  Separates somePath NBP (fun f => NBP fᶜ) ∧
  Separates somePath NBP ParityBP ∧
  Separates oddPaths ParityBP NBP

/-- **Corollary 8.3(a).** The same can happen when a span program over F₂ is rewritten as an arithmetic program. -/
def SpanProgramsHelp : Prop :=
  ∃ c > 0, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ (K : Type) [Field K],
    let f := feasibleSystem k
    let n : ℝ := numVariables f
    SP (ZMod 2) f ≤ C * n ∧ c * n ^ (5 / 4 : ℝ) ≤ AP K f

/-- **Corollary 8.3(b).** Connectivity has size at most n with cycles, and needs n^(5/4 - o(1)) without them. -/
def CyclesHelpConnectivity : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∀ (K : Type) [Field K],
    let f := connectivity k
    let n : ℝ := numVariables f
    RS f ≤ n ∧ n ^ (5 / 4 - ε) ≤ NBP f ∧ n ^ (5 / 4 - ε) ≤ AP K f

/-! ## Section 9: multilinear polynomials -/

/-- **Lemma 9.4**, the rank bound for polynomials. -/
def DimensionBound : Prop :=
  ∀ (K ι : Type) [Field K] (P : AlgebraicProgram K ι) (Y : Set ι) (r : ℕ), 1 ≤ r →
    let V := productSpace P.polynomial Y r
    FiniteDimensional K V ∧ 0.27 * logb 2 (Module.finrank K V) / √r ≤ P.occurrencesIn Y + 1

/-- **Theorem 9.1.** A Turing machine, given `n` in unary, writes down in polynomial time a formula for a multilinear
polynomial in `n` variables that needs Ω(n^(3/2)) occurrences over every field. The formula is even a sum of monomials. -/
def MultilinearPolynomialIsHard : Prop :=
  ∃ formula : (n : ℕ) → List (Finset (Fin n)), Complexity.PolyTime formula ∧
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ (K : Type) [Field K] (P : AlgebraicProgram K (Fin n)),
      P.polynomial = sumOfProducts K (formula n) → c * (n : ℝ) ^ (3 / 2 : ℝ) ≤ P.occurrences

/-- **Theorem 9.2.** If the characteristic is not two, the permanent needs Ω(k³) occurrences. -/
def PermanentIsHard : Prop :=
  ∃ c > 0, ∀ᶠ k : ℕ in atTop, ∀ (K : Type) [Field K] (P : AlgebraicProgram K (Fin k × Fin k)), (2 : K) ≠ 0 →
    P.polynomial = (genericMatrix K k).permanent → c * (k : ℝ) ^ 3 ≤ P.occurrences

/-! ## Section 10: the ceiling of the method -/

/-- **(5.3) and Lemma 9.4, summed over disjoint blocks.** This is the method whose ceiling is found below. -/
def TheMethod : Prop :=
  ∀ (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] (l : ℕ) (Y : Fin l → Set ι) (r : Fin l → ℕ),
    DisjointBlocks Y → (∀ i, 1 ≤ r i) →
      (∀ P : ArithmeticProgram K ι, 0.27 * rankSum P.value Y r - l ≤ P.size) ∧
      (∀ G : Network ι, G.Acyclic → 0.27 * coverSum G.Accepts Y r - l ≤ G.size) ∧
      (∀ P : AlgebraicProgram K ι, 0.27 * dimensionSum P.polynomial Y r - l ≤ P.occurrences)

/-- **Proposition 10.1.** For a function `P` of `n` bits the method proves (a) no more than Theorem 1.1, and (b) no more than
n^(1/4) times the larger of `n` and Nechiporuk's Σ √(log cᵢ). A bound on the rank that holds for every program for a Boolean
function, such as that of Lemma 5.5, holds in particular when `P` is that function, with the values 0 and 1. -/
def CeilingForBooleanInputs : Prop :=
  ∃ C : ℝ, ∀ (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → K)
      (l : ℕ) (Y : Fin l → Set ι) (r : Fin l → ℕ),
    let n : ℝ := Fintype.card ι
    2 ≤ n → DisjointBlocks Y → (∀ i, 1 ≤ r i) →
      rankSum P Y r ≤ C * improvedRate n ∧
      rankSum P Y r ≤ n ^ (1 / 4 : ℝ) / 2 * (n + ∑ i, √(logb 2 (subfunctionCount P (Y i))))

/-- Proposition 10.1 with the cover number in place of the rank. -/
def CeilingForCovers : Prop :=
  ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] (f : BooleanFunction ι) (l : ℕ) (Y : Fin l → Set ι) (r : Fin l → ℕ),
    let n : ℝ := numVariables f
    2 ≤ n → DisjointBlocks Y → (∀ i, 1 ≤ r i) →
      coverSum f Y r ≤ C * improvedRate n ∧
      coverSum f Y r ≤ n ^ (1 / 4 : ℝ) / 2 * (n + ∑ i, √(logb 2 (subfunctionCount f (Y i))))

/-- **Proposition 10.3.** The method proves no more than O(n^(3/2)) for a multilinear polynomial, and no more than
O(k^(5/2)) for the determinant. -/
def CeilingForPolynomials : Prop :=
  ∃ C : ℝ, ∀ (K : Type) [Field K] (l : ℕ) (r : Fin l → ℕ), (∀ i, 1 ≤ r i) →
    (∀ (ι : Type) [Fintype ι] (f : MvPolynomial ι K) (Y : Fin l → Set ι), f.IsMultilinear → DisjointBlocks Y →
      dimensionSum f Y r ≤ C * (Fintype.card ι : ℝ) ^ (3 / 2 : ℝ)) ∧
    ∀ (k : ℕ) (Y : Fin l → Set (Fin k × Fin k)), DisjointBlocks Y →
      dimensionSum (genericMatrix K k).det Y r ≤ C * (k : ℝ) ^ (5 / 2 : ℝ)

end Nechiporuk
