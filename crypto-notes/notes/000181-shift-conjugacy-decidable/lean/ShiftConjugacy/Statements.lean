import ShiftConjugacy.Invariants
import Shared.Complexity.Definitions.Partrec
/-!
# Statements

Algorithms are Mathlib's partial recursive functions (`Partrec`). `ComputablePred` says that one of them halts with the
right answer on every input. A matrix is given to an algorithm as the list of its rows.
-/
namespace ShiftConjugacy
open SymbolicDynamics.FullShift (shift)

/-! ## Conjugacy is decidable -/

/-- **Theorem 1.1.** An algorithm, given square matrices A and B of non-negative integers, decides whether X_A and X_B
are conjugate. -/
def ConjugacyDecidable : Prop :=
  ComputablePred fun input : (Σ n, Mat n) × (Σ m, Mat m) => Conjugate (edgeShift input.1.2) (edgeShift input.2.2)

/-- The same holds for shifts that are given by the size of an alphabet and a list of forbidden words. -/
def ConjugacyDecidableFromWords : Prop :=
  ComputablePred fun input : (ℕ × List (List ℕ)) × (ℕ × List (List ℕ)) =>
    Conjugate (avoiding input.1.1 input.1.2) (avoiding input.2.1 input.2.2)

/-! ## Williams' conjecture holds when no period is missing -/

/-- **Theorem 1.2.** Let A and B be shift equivalent primitive matrices. If X_A has a point of least period k for every
k ≥ 2, then X_A and X_B are conjugate. -/
def AllPeriods : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m), Primitive A → Primitive B → ShiftEquivalent A B →
    (∀ k, 2 ≤ k → ∃ x ∈ edgeShift A, leastPeriod x = k) → Conjugate (edgeShift A) (edgeShift B)

open Polynomial in
/-- **Corollary 1.3(a), the little shift equivalence conjecture.** If det(I - tA) = 1 - dt with d ≥ 2, then X_A is
conjugate to the full shift on d symbols. -/
def FullShift : Prop :=
  ∀ {n : ℕ} (A : Mat n) (d : ℕ), 2 ≤ d → (presentation A).det = 1 - (d : ℤ[X]) * X →
    Conjugate (edgeShift A) (Set.univ : Set (ℤ → Fin d))

/-- **Corollary 1.3(b).** Williams' conjecture holds for primitive matrices if one of them is 2 × 2 or has only
positive entries. -/
def TwoByTwoOrPositive : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m), Primitive A → (n = 2 ∨ ∀ i j, 0 < A i j) → Primitive B →
    ShiftEquivalent A B → Conjugate (edgeShift A) (edgeShift B)

/-- In particular, **Baker's matrices** define conjugate shifts for every k ≥ 2. -/
def BakerPairs : Prop :=
  ∀ k : ℕ, 2 ≤ k → Conjugate (edgeShift !![1, k; k - 1, 1]) (edgeShift !![1, k * (k - 1); 1, 1])

/-! ## When periods are missing -/

open Polynomial in
/-- **Equation (3.1)**, det(I - tA) = ∏ (1 - t^k)^(o_k). The factors with k > N do not change the coefficients up to
degree N. -/
def ProductFormula : Prop :=
  ∀ {n : ℕ} (A : Mat n) (N j : ℕ), j ≤ N →
    (presentation A).det.coeff j = (∏ k ∈ Finset.Icc 1 N, (1 - X ^ k : ℤ[X]) ^ orbitCount A k).coeff j

/-- An infinite mixing shift misses only finitely many periods, so its obstruction group is finite. -/
def ObstructionGroupFinite : Prop :=
  ∀ {n : ℕ} (A : Mat n), InfiniteMixing A → Finite (Missing (orbitCount A)) ∧ Finite (Ob (orbitCount A))

/-- The orbit counts and det(I - tA) determine each other, and the dimension module determines both. So the two ends of
an isomorphism have the same obstruction group. -/
def OrbitCountsInvariant : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m),
    (orbitCount A = orbitCount B ↔ (presentation A).det = (presentation B).det) ∧
    (Nonempty (ModuleIso A B) → orbitCount A = orbitCount B)

/-- The input from which a class is computed: A, B and the coefficients of a polynomial matrix. -/
def isoInput {n m : ℕ} (A : Mat n) (B : Mat m) (R : List (Matrix (Fin n) (Fin m) ℤ)) :
    (Σ n, Mat n) × (Σ m, Mat m) × List (List (List ℤ)) :=
  (⟨n, A⟩, ⟨m, B⟩, R.map fun M => List.ofFn fun i => List.ofFn (M i))

/-- What Theorem 3.1 asks of a rule `ob` that gives each isomorphism a class. The group is named by the argument `o`,
which is always the sequence of orbit counts that the shifts have in common. -/
structure IsCompleteObstruction (ob : ∀ (o : ℕ → ℕ) {n m : ℕ} {A : Mat n} {B : Mat m}, ModuleIso A B → Ob o) :
    Prop where
  /-- An algorithm prints a list of residues that represents the class. Entry `k` is the residue modulo `k`. The list
  reaches past every missing period, so with the orbit counts below its length it names the group and the class. -/
  computable : ∃ program : _ →. List ℕ, Partrec program ∧
    ∀ {n m : ℕ} {A : Mat n} {B : Mat m} (φ : ModuleIso A B) (R), InfiniteMixing A → Represents R φ →
      ∃ residues ∈ program (isoInput A B R), (∀ k : Missing (orbitCount A), k.1 < residues.length) ∧
        ob (orbitCount A) φ = Ob.mk _ fun k => residues.getD k 0
  /-- Classes add under composition. -/
  additive : ∀ {n m l : ℕ} {A : Mat n} {B : Mat m} {C : Mat l} (φ : ModuleIso A B) (ψ : ModuleIso B C),
    InfiniteMixing A → ob (orbitCount A) (φ.trans ψ) = ob (orbitCount A) φ + ob (orbitCount A) ψ
  /-- An order isomorphism is induced by a conjugacy if and only if its class is 0. -/
  complete : ∀ {n m : ℕ} {A : Mat n} {B : Mat m} (φ : ModuleIso A B),
    InfiniteMixing A → InfiniteMixing B → IsOrderIso φ → (Realizable φ ↔ ob (orbitCount A) φ = 0)

/-- **Theorem 3.1.** Every isomorphism has exactly one sign-gyration invariant modulo each k ≥ 1: steps induce it, and
the sum of their numbers does not depend on any choice. For infinite mixing shifts, the class of the invariants is
computable and additive, and decides whether an order isomorphism is induced by a conjugacy. -/
def Criterion : Prop :=
  ∃ invariants : ∀ {n m : ℕ} {A : Mat n} {B : Mat m}, ModuleIso A B → ∀ k, ZMod k,
    (∀ {n m : ℕ} {A : Mat n} {B : Mat m} (φ : ModuleIso A B) k c, 0 < k → (HasInvariant k φ c ↔ c = invariants φ k)) ∧
    IsCompleteObstruction fun o _ _ _ _ φ => Ob.mk o (invariants φ)

/-- **Corollary 3.2(a).** The automorphisms of D_A that come from automorphisms of X_A form a subgroup of the group of
order automorphisms. Its index is finite, and at most |Ob|. -/
def FiniteIndex : Prop :=
  ∀ {n : ℕ} (A : Mat n), InfiniteMixing A →
    ∃ image orderAuts : Subgroup (ModuleIso A A),
      (∀ φ, φ ∈ image ↔ Realizable φ) ∧ (∀ φ, φ ∈ orderAuts ↔ IsOrderIso φ) ∧ image ≤ orderAuts ∧
      image.IsFiniteRelIndex orderAuts ∧ image.relIndex orderAuts ≤ Nat.card (Ob (orbitCount A))

/-- **Corollary 3.2(b).** The primitive matrices that are shift equivalent to A define at most |Ob| conjugacy classes
of shifts. -/
def FinitelyManyClasses : Prop :=
  ∀ {n : ℕ} (A : Mat n), InfiniteMixing A →
    ∃ classes : Finset (Σ l, Mat l), classes.card ≤ Nat.card (Ob (orbitCount A)) ∧
      ∀ {m : ℕ} (B : Mat m), Primitive B → ShiftEquivalent A B →
        ∃ C ∈ classes, Conjugate (edgeShift B) (edgeShift C.2)

/-- **The obstruction can be non-zero.** The matrices of Kim and Roush are RS and SR for the R below and a matrix S
with four negative entries. Their obstruction group has two elements, and R gives an order isomorphism with invariant 1
modulo 2, which no conjugacy induces. That the two shifts are not conjugate at all is their theorem, which is not proved
here. -/
def KimRoushBit : Prop :=
  let A : Mat 7 :=
    !![0, 0, 1, 1, 3, 0, 0; 1, 0, 0, 0, 3, 0, 0; 0, 1, 0, 0, 3, 0, 0; 0, 0, 1, 0, 3, 0, 0;
       0, 0, 0, 0, 0, 0, 1; 1, 1, 1, 1, 10, 0, 0; 1, 1, 1, 1, 0, 1, 0]
  let B : Mat 7 :=
    !![0, 0, 1, 1, 3, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0;
       0, 0, 0, 0, 0, 0, 1; 4, 5, 6, 3, 10, 0, 0; 4, 5, 6, 3, 0, 1, 0]
  let R : Matrix (Fin 7) (Fin 7) ℤ :=
    !![2, 2, 2, 1, 3, 0, 0; 1, 2, 2, 1, 3, 0, 0; 1, 1, 2, 1, 3, 0, 0; 1, 1, 1, 1, 3, 0, 0;
       0, 0, 0, 0, 0, 0, 1; 4, 5, 6, 3, 10, 0, 0; 4, 5, 6, 3, 0, 1, 0]
  InfiniteMixing A ∧ InfiniteMixing B ∧ [1, 2, 3, 4, 5].map (orbitCount A) = [0, 0, 23, 28, 33] ∧
    Nat.card (Ob (orbitCount A)) = 2 ∧
    ∃ φ : ModuleIso A B, Represents [R] φ ∧ IsOrderIso φ ∧ HasInvariant 2 φ 1 ∧ ¬ Realizable φ

/-- **A missing period can be harmless.** This matrix has det(I - tA) = (1 - t)² - t³. Only the period 2 is missing,
and an exchange of the two fixed points clears its residue. -/
def HarmlessMissingPeriod : Prop :=
  let A : Mat 3 := !![1, 1, 0; 0, 1, 1; 1, 0, 0]
  InfiniteMixing A ∧ (∀ k, 0 < k → (orbitCount A k = 0 ↔ k = 2)) ∧ Nat.card (Ob (orbitCount A)) = 1

/-! ## Four classical theorems

They test the definitions against the literature. -/

/-- **Curtis, Hedlund and Lyndon.** The conjugacies are the homeomorphisms that commute with the shift map. -/
def CurtisHedlundLyndon : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m) (h : edgeShift A ≃ edgeShift B),
    IsConjugacy h ↔ IsHomeomorph h ∧ ∀ x y : edgeShift A, y.1 = shift 1 x.1 → (h y).1 = shift 1 (h x).1

/-- **Williams.** Conjugacy is strong shift equivalence. -/
def Williams : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m), Conjugate (edgeShift A) (edgeShift B) ↔ StrongShiftEquivalent A B

/-- **Krieger.** Shift equivalence is order isomorphism of dimension modules. -/
def Krieger : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m), ShiftEquivalent A B ↔ ∃ φ : ModuleIso A B, IsOrderIso φ

/-- Every conjugacy induces exactly one isomorphism, and this is an order isomorphism. -/
def ConjugacyInducesIso : Prop :=
  ∀ {n m : ℕ} (A : Mat n) (B : Mat m) (h : edgeShift A ≃ edgeShift B), IsConjugacy h →
    ∃ φ : ModuleIso A B, IsOrderIso φ ∧ ∀ ψ, Induces h ψ ↔ ψ = φ

end ShiftConjugacy
