import AverageThreeSum.Definitions.Problems
import Shared.LinearAlgebra.Definitions.Growth
import Shared.LinearAlgebra.Definitions.Tensors

/-!
# What is proved

Numbers refer to the paper. As there, `n` is the size of a random instance and `N` that of a worst-case instance. Each
statement about `cost` is proved both for time and for circuit size.
-/

noncomputable section
namespace AverageThreeSum
open Complexity Filter Shared

/-! ## Random lists of integers (Section 1) -/

/-- Find three entries with sum zero among `n` uniform integers in `[-n³, n³]`. -/
abbrev randomThreeSum (n : ℕ) : Problem := search (integerSum (n ^ 3) n)

/-- **Theorem 1.1.** If random lists are solved with constant probability at the cost `n ^ (2 - ε)`, then all lists of
polynomially bounded integers are solved at a cost of about `N ^ (2 - ε / 6)`. -/
def Main : Prop :=
  ∀ (cost : Cost) (ε p : ℝ), 0 < ε → ε ≤ 1 → 0 < p → HasSolver cost randomThreeSum (2 - ε) (fun _ => p) →
    ∀ ε' < ε / 6, ∀ c, Solvable cost (threeSum c) (2 - ε')

/-- The same for 3XOR, from random lists of vectors with `3 ⌊log n⌋` bits. -/
def MainForXor : Prop :=
  ∀ (cost : Cost) (ε p : ℝ), 0 < ε → ε ≤ 1 → 0 < p →
    HasSolver cost (fun n => search (tripleSum (Fin (3 * n.log2) → ZMod 2) n)) (2 - ε) (fun _ => p) →
    ∀ ε' < ε / 6, ∀ c, Solvable cost (threeXor c) (2 - ε')

/-- The solver could work modulo a power of two near `n ^ ρ`, and merely tell a planted list from a uniform one. The 6
then becomes `2 ρ`. Here `ρ` is a whole number, and `Sums` below allows any real `ρ ≥ 3`. -/
def MainForDistinguishers : Prop :=
  ∀ (cost : Cost) (ρ : ℕ) (ε p : ℝ), 3 ≤ ρ → 0 < ε → ε ≤ 1 → 0 < p →
    HasSolver cost (fun n => plantedDecision (tripleSum (ZMod (2 ^ (ρ * n.log2))) n)) (2 - ε) (fun _ => p) →
    ∀ ε' < ε / (2 * ρ), ∀ c, Solvable cost (threeSum c) (2 - ε')

/-- A random list has about one chance in sixteen of containing a solution. -/
def OneInSixteen : Prop :=
  ∀ᶠ n in atTop,
    ((unif (Fin n → Bounded (n ^ 3))).pr fun h => ∃ I, integerSum (n ^ 3) n h I = 0) ∈ Set.Icc (1 / 17) (1 / 16)

/-- **Inequality (1.1)** between the true exponent `τ` of the worst case, with one list or with three, and the true
exponent `ϑ` of random lists. The bound `1 ≤ ϑ` shows that neither infimum is Lean's default value, zero. -/
def Wedge : Prop :=
  ∀ (cost : Cost), ∀ Q ∈ [threeSum, threeListSum],
    let τ := sInf {τ | ∀ c, Solvable cost (Q c) τ}
    let ϑ := sInf {ϑ | ∃ p > (0 : ℝ), HasSolver cost randomThreeSum ϑ fun _ => p}
    1 ≤ ϑ ∧ (6 * τ - 10 ≤ ϑ ∧ ϑ ≤ τ) ∧ τ ≤ 2

/-! ## Random triangles (Section 3) -/

/-- The product of an `n × n ^ α` matrix and an `n ^ α × n` matrix takes `n ^ (2 + o(1))` multiplications.

Vassilevska Williams, Xu, Xu and Zhou prove this for `α = 0.321`. Their theorem is the only one that we do not prove. It
is a hypothesis of `ShortestPaths`, and the statements for Section 7 hold for any `α > 0` with this property. -/
def ThinProducts (α : ℝ) : Prop := ExponentAtMost (fun n => tensorRank (matMulTensor ℚ n ⌊(n : ℝ) ^ α⌋₊ n)) 2

/-- The weaker case `α = 0.14` is proved here. So the reductions for graphs hold without that theorem, with a smaller
saving in the exponent. -/
def SomeThinProducts : Prop := ThinProducts 0.14

instance {P : ℕ} : NeZero (max P 1) := ⟨by omega⟩

/-- Find a `k`-clique of weight zero among uniform weights modulo `n ^ k`. (The maximum matters only for `n = 0`.) -/
abbrev randomClique (k n : ℕ) : Problem := search (cliqueWeight (ZMod (max (n ^ k) 1)) k n)

/-- **Theorem 3.1.** If a triangle of weight zero is found in a random graph at the cost `n ^ (3 - ε + o(1))`, even with
probability `n ^ (-o(1))`, then all-pairs shortest paths is solved in every graph at the cost `N ^ (3 - ε / 21)`. -/
def ShortestPaths : Prop :=
  ThinProducts 0.321 →
  ∀ (cost : Cost) (ε : ℝ), 0 < ε → ε ≤ 1 → HasWeakSolver cost (randomClique 3) (3 - ε) →
    ∀ c, Solvable cost (shortestPaths c) (3 - ε / 21)

/-- With `ε / 45` in the place of `ε / 21`, Theorem 3.1 needs no hypothesis on matrix products. -/
def ShortestPathsOutright : Prop :=
  ∀ (cost : Cost) (ε : ℝ), 0 < ε → ε ≤ 1 → HasWeakSolver cost (randomClique 3) (3 - ε) →
    ∀ c, Solvable cost (shortestPaths c) (3 - ε / 45)

/-! ## Sums in general (Section 5) -/

/-- The order `P n` of the solver's group lies between `n ^ (k - o(1))` and `n ^ (ρ + o(1))`, and is computed in time
`O(n)`. -/
structure OrderBetween (k ρ : ℝ) (P : ℕ → ℕ) : Prop where
  lower : ExponentAtLeast P k
  upper : ExponentAtMost P ρ
  computed : ∃ (machine : WordRAM.Machine) (C : ℕ), ∀ᶠ n in atTop, machine.Outputs [n] [P n] (C * n)

section
variable (Γ : ℕ → Type) [∀ n, AddCommGroup (Γ n)] [∀ n, Finite (Γ n)] [∀ n, Written (Γ n)]

/-- The four problems of Definition 5.2, and finding the planted triple, for lists of `n` elements of `Γ n`. -/
inductive IsListProblem : (ℕ → Problem) → Prop
  | searchWithTarget (length : ℕ → ℕ) : IsListProblem fun n => searchWithTarget (tripleSum (Γ n) n) (length n)
  | decisionWithTarget : IsListProblem fun n => decisionWithTarget (tripleSum (Γ n) n)
  | plantedDecision : (∀ᶠ n in atTop, ¬ 3 ∣ Nat.card (Γ n)) → IsListProblem fun n => plantedDecision (tripleSum (Γ n) n)
  | search : IsListProblem fun n => search (tripleSum (Γ n) n)
  | plantedRecovery : IsListProblem fun n => plantedRecovery (tripleSum (Γ n) n)

/-- The worst-case problem `Q` reduces to random lists over the groups `Γ n`, and the saving is divided by `2 ρ`. -/
structure ReducesToLists (Q : ℕ → Problem) (ρ : ℝ) : Prop where
  /-- **Theorem 5.3,** in exponents. With `n = N ^ ι`, `S = n ^ ϑ` and `p = n ^ (-x)`, the bound on `τ` is the exponent
  of `P² √S / (n p)`, for a group of order `P = n ^ ρ ≥ N`. Longer lists cost `N² √S / (n p)`. -/
  reduces : ∀ (cost : Cost) (R : ℕ → Problem) (ϑ x τ : ℝ) (ι : ℚ), IsListProblem Γ R → 1 ≤ ϑ → 0 ≤ x →
    0 < ι → 2 * max 1 (ι * ρ) - ι * (2 - ϑ - 2 * x) / 2 < τ → Reduces cost Q τ R ϑ x ι
  /-- **Corollary 5.4,** which by Remark 6.10 also holds for planted search. -/
  solvable : ∀ (cost : Cost) (R : ℕ → Problem) (ϑ τ : ℝ),
    (IsListProblem Γ R ∨ R = fun n => plantedSearch (tripleSum (Γ n) n)) → 1 ≤ ϑ →
    HasWeakSolver cost R ϑ → 2 - (2 - ϑ) / (2 * ρ) < τ → Solvable cost Q τ

end

/-- **Theorem 5.3(a) and Corollary 5.4,** for 3XOR. -/
def Xors : Prop :=
  ∀ (ρ : ℝ) (m : ℕ → ℕ), 3 ≤ ρ → OrderBetween 3 ρ (fun n => 2 ^ m n) →
    ∀ Q ∈ [threeXor, threeListXor], ∀ c, ReducesToLists (fun n => Fin (m n) → ZMod 2) (Q c) ρ

/-- **Theorem 5.3(b) and Corollary 5.4,** for 3SUM. -/
def Sums : Prop :=
  ∀ (ρ : ℝ) (P : ℕ → ℕ) [∀ n, NeZero (P n)], 3 ≤ ρ → OrderBetween 3 ρ P →
    ∀ Q ∈ [threeSum, threeListSum], ∀ c, ReducesToLists (fun n => ZMod (P n)) (Q c) ρ

/-- **Remark 6.10.** An algorithm that finds some solution in a planted list often finds the planted one. -/
def PlantedSearch : Prop :=
  ∀ (Γ : Type) [AddCommGroup Γ] [Finite Γ] [Written Γ] (n : ℕ) (p : ℝ), n ^ 3 ≤ 16 * Nat.card Γ → 0 < p → ∀ A,
    p ≤ (plantedSearch (tripleSum Γ n)).success A → 3 * p ^ 2 / 11 ≤ (plantedRecovery (tripleSum Γ n)).success A

/-! ## Triangles and cliques in general (Section 7) -/

/-- **Theorem 7.2,** in exponents. With `n = N ^ ι`, `S = n ^ (3 - ξ)` and `p = n ^ (-x)`, the bound on `τ` is the
exponent of `N³ √(S / n³) / p²`. The bound on `ι` says that `N` exceeds `n P ^ (1 / α)`. -/
def PlantedTriangles : Prop :=
  ∀ (cost : Cost) (α ρ ξ x τ : ℝ) (ι : ℚ) (P : ℕ → ℕ) [∀ n, NeZero (P n)], 0 < α → ThinProducts α →
    3 ≤ ρ → OrderBetween 3 ρ P → ξ ≤ 1 → 0 ≤ x → 0 < ι → ι * (1 + ρ / α) < 1 → 3 - ι * (ξ - 4 * x) / 2 < τ →
    ∀ c, Reduces cost (allEdgesTriangle c) τ (fun n => plantedRecovery (cliqueWeight (ZMod (P n)) 3 n)) (3 - ξ) x ι

/-- **Remark 7.4.** An algorithm for any of three other searches finds the planted clique, so Theorem 7.2 applies. -/
def OtherDistributions : Prop :=
  ∀ (k n P : ℕ) [NeZero P] (p : ℝ), 2 ≤ k → n ^ k ≤ P → 0 < p → ∀ A,
    let weight := cliqueWeight (ZMod P) k n
    let findsPlanted := (plantedRecovery weight).success A
    (p ≤ (search weight).success A → p / (n ^ k / P) ≤ findsPlanted) ∧
    (p ≤ (uniqueSearch weight).success A → 2 * n ^ k ≤ P → p / 2 ≤ findsPlanted) ∧
    (p ≤ (plantedSearch weight).success A → p ^ 2 / 2 ≤ findsPlanted)

/-- The planted problem of Definition 7.1 and the three of Remark 7.4, for `k`-cliques with weights modulo `P n`. -/
inductive IsCliqueProblem (k : ℕ) (P : ℕ → ℕ) [∀ n, NeZero (P n)] : (ℕ → Problem) → Prop
  | plantedRecovery : IsCliqueProblem k P fun n => plantedRecovery (cliqueWeight (ZMod (P n)) k n)
  | search : IsCliqueProblem k P fun n => search (cliqueWeight (ZMod (P n)) k n)
  | uniqueSearch : (∀ᶠ n in atTop, 2 * n ^ k ≤ P n) →
    IsCliqueProblem k P fun n => uniqueSearch (cliqueWeight (ZMod (P n)) k n)
  | plantedSearch : IsCliqueProblem k P fun n => plantedSearch (cliqueWeight (ZMod (P n)) k n)

/-- **Corollary 7.3** with Remark 7.4. -/
def Triangles : Prop :=
  ∀ (cost : Cost) (α ρ ξ τ : ℝ) (P : ℕ → ℕ) [∀ n, NeZero (P n)], 0 < α → ThinProducts α →
    3 ≤ ρ → OrderBetween 3 ρ P → ξ ≤ 1 → ∀ R, IsCliqueProblem 3 P R → HasWeakSolver cost R (3 - ξ) →
    3 - ξ / (2 + 2 * ρ / α) < τ → ∀ c, Solvable cost (allEdgesTriangle c) τ ∧ Solvable cost (shortestPaths c) τ

/-- **Remark 7.8:** Theorem 7.2 for larger cliques. -/
def PlantedCliques : Prop :=
  ∀ (cost : Cost) (k : ℕ) (α ρ ξ x τ : ℝ) (ι : ℚ) (P : ℕ → ℕ) [∀ n, NeZero (P n)], 0 < k → 3 ∣ k → 0 < α →
    ThinProducts α → k ≤ ρ → OrderBetween k ρ P → ξ ≤ k - 2 → 0 ≤ x →
    0 < ι → ι * (1 + 3 * ρ / (k * α)) < 1 → k - ι * (ξ - (k + 1) * x) / 2 < τ →
    ∀ c, Reduces cost (zeroWeightClique k c) τ (fun n => plantedRecovery (cliqueWeight (ZMod (P n)) k n)) (k - ξ) x ι

/-- **Remark 7.8,** last sentence: for a modulus of about `n ^ k`, the loss in the exponent does not grow with `k`. It
is less than 21 for `α = 0.321`. -/
def Cliques : Prop :=
  ∀ (cost : Cost) (k : ℕ) (α ξ τ : ℝ) (P : ℕ → ℕ) [∀ n, NeZero (P n)], 0 < k → 3 ∣ k → 0 < α → ThinProducts α →
    OrderBetween k k P → ξ ≤ k - 2 → ∀ R, IsCliqueProblem k P R → HasWeakSolver cost R (k - ξ) →
    k - ξ / (2 + 6 / α) < τ → ∀ c, Solvable cost (zeroWeightClique k c) τ

end AverageThreeSum
