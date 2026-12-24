import MinimumBisection.PCP
import MinimumBisection.Parity.Quadratic
import MinimumBisection.Parity.Tests
import Shared.Algebra.Fields.Trace

/-!
# The first system (Section 7.2)

Every point `x` of the PCP gets a block, with a variable `(x, p)` for each quadratic Boolean function `p` of a symbol.
This file defines the four tests, and shows that their variables are uniform and almost always distinct.
-/

noncomputable section

namespace MinimumBisection

open Finset

section Blocks
variable (X V : Type) [Finite X] [Nonempty X] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- Tests that a block is an affine function of `p`. -/
def affineTest : Law (Equation 4 (X × Quad V)) := do
  let x ← unif X
  let p ← unif (Quad V)
  let p' ← unif (Quad V)
  let p'' ← unif (Quad V)
  return ⟨![(x, p), (x, p'), (x, p''), (x, p + p' + p'')], 0⟩

/-- Tests that the linear part of a block is 1 at the constant function 1. -/
def complementTest : Law (Equation 2 (X × Quad V)) := do
  let x ← unif X
  let p ← unif (Quad V)
  return ⟨![(x, p), (x, p + 1)], 1⟩

/-- Tests that the linear part of a block is an evaluation. Even an honest block fails a quarter of the time. -/
def productTest : Law (Equation 2 (X × Quad V)) := do
  let x ← unif X
  let l ← unif (Aff V)
  let l' ← unif (Aff V)
  let p ← unif (Quad V)
  return ⟨![(x, p), (x, p + Aff.times l l')], 0⟩

variable {X V}

theorem pr_affineTest (event) : (affineTest X V).pr event =
    (unif X).ex fun x => (unif _).ex fun p => (unif _).ex fun p' => (unif _).pr fun p'' =>
      event ⟨![(x, p), (x, p'), (x, p''), (x, p + p' + p'')], 0⟩ := rfl

open Classical in
/-- The zero function is replaced by 1, so that adding it moves to another variable. -/
def nonzero (r : Quad V) : Quad V := if r = 0 then 1 else r

open Classical in
/-- The bit that this adds to every value of the function. -/
def correction (r : Quad V) : ZMod 2 := if r = 0 then 1 else 0

end Blocks

variable {F X : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] [Finite X] [Nonempty X]

/-- The variables of both systems. -/
abbrev Var (F X : Type) [Field F] [Algebra (ZMod 2) F] : Type := X × Quad (Fin 4 → F)

/-- The bit `Tr (c Q)` of a quadratic polynomial `Q` is a quadratic Boolean function. -/
def traceBit (c : F) (Q : {Q : (Fin 4 → F) → F // HasDegreeLE Q 2}) : Quad (Fin 4 → F) :=
  ⟨fun z => Algebra.trace (ZMod 2) F (c * Q.1 z), BitDegreeLE.of_hasDegreeLE Q.2 (Algebra.traceForm (ZMod 2) F c)⟩

/-- The equation saying that the values of the functions `r i` at the symbols of the points `x i` sum to zero. Each value
is read as the sum of two variables of its block. -/
def valuesEquation (x : Fin 11 → X) (r p : Fin 11 → Quad (Fin 4 → F)) : Equation (11 * 2) (Var F X) :=
  .ofTable (fun i b => (x i, p i + ![0, nonzero (r i)] b)) (∑ i, correction (r i))

/-- Checks a random bit of a random constraint of the PCP. -/
def constraintTest (S : Law (QuadraticConstraint F X)) : Law (Equation (11 * 2) (Var F X)) := do
  let s ← S
  let c ← unif F
  let p ← unif (Fin 11 → Quad (Fin 4 → F))
  return valuesEquation s.point (fun i => traceBit c (s.Q i)) p

/-- The four types of equations. -/
inductive Kind
  | affine | complement | product | constraint
deriving DecidableEq

namespace Kind

instance : Fintype Kind := ⟨{affine, complement, product, constraint}, fun t => by cases t <;> simp⟩

def arity : Kind → ℕ
  | affine => 4 | complement => 2 | product => 2 | constraint => 11 * 2

def weight : Kind → ℕ
  | affine => 390 | complement => 33 | product => 88 | constraint => 1

instance : Nonempty (Σ t, Fin (weight t)) := ⟨⟨constraint, 0, Nat.one_pos⟩⟩

/-- A type is chosen with probability proportional to its weight. -/
def random : Law Kind := law fun c : Σ t, Fin (weight t) => c.1

theorem ex_random (φ : Kind → ℝ) :
    random.ex φ = (390 * φ affine + 33 * φ complement + 88 * φ product + φ constraint) / 512 := by
  have all : (univ : Finset Kind) = {affine, complement, product, constraint} := rfl
  simp only [random, ex_law, ex_unif, Fintype.sum_sigma, Fintype.card_sigma, sum_const, card_univ, Fintype.card_fin]
  simp [all, weight, add_assoc]

end Kind

variable (S : Law (QuadraticConstraint F X))

/-- The test of each type. -/
def test : ∀ t : Kind, Law (Equation t.arity (Var F X))
  | .affine => affineTest X _
  | .complement => complementTest X _
  | .product => productTest X _
  | .constraint => constraintTest S

/-- The first system. -/
def firstSystem : System (Var F X) := mixture Kind.random (test S)

theorem violated_firstSystem (A : Var F X → ZMod 2) : violated (firstSystem S) A =
    (390 * (affineTest X _).pr (Violates A) + 33 * (complementTest X _).pr (Violates A) +
      88 * (productTest X _).pr (Violates A) + (constraintTest S).pr (Violates A)) / 512 :=
  Kind.ex_random fun t => (test S t).pr (Violates A)

variable {S} in
/-- **Lemma 7.4(a).** Conditioned on the type, each variable is uniform. -/
theorem test_uniform (uniform : ∀ i, S.map (·.point i) = unif X) : ∀ t, UniformVariables (test S t)
  | .affine => show UniformVariables (affineTest X _) from fun i φ => by
    have shift (x : X) := ex_add_left fun p => φ (x, p)
    fin_cases i <;> simp [affineTest, ex_unif_pair, shift]
  | .complement => show UniformVariables (complementTest X _) from fun i φ => by
    have shift (x : X) := ex_add_right fun p => φ (x, p)
    fin_cases i <;> simp [complementTest, ex_unif_pair, shift]
  | .product => show UniformVariables (productTest X _) from fun i φ => by
    have shift (x : X) := ex_add_right fun p => φ (x, p)
    fin_cases i <;> simp [productTest, ex_unif_pair, shift]
  | .constraint => show UniformVariables (constraintTest S) from fun j φ => by
    obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    have shift (x : X) (r : Quad (Fin 4 → F)) :
        ((unif (Fin 11 → Quad (Fin 4 → F))).ex fun p => φ (x, p i + r)) = (unif _).ex fun p => φ (x, p) := by
      rw [unif_fun]
      exact (Law.ex_pi_apply (fun _ => unif (Quad (Fin 4 → F))) i fun p => φ (x, p + r)).trans
        (ex_add_right (fun p => φ (x, p)) r)
    simp only [constraintTest, valuesEquation, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure, Equation.ofTable_var,
      shift, Law.ex_const]
    rw [ex_unif_pair, ← uniform i, Law.ex_map]

section Distinct
variable {V : Type} [AddCommGroup V] [Finite V] [Module (ZMod 2) V]

/-- An event that determines a random quadratic function is rare. -/
private theorem rare {event : Quad V → Prop} (unique : ∀ p p', event p → event p' → p = p') :
    (unif (Quad V)).pr event ≤ 3 * (1 / Nat.card V) := by
  have nonneg := (Law.pr_nonneg _ _).trans (pr_eq_le one_le_two (0 : Quad V))
  by_cases h : ∃ p, event p
  · obtain ⟨p, hp⟩ := h
    linarith [(unif _).pr_mono fun p' hp' => unique p' p hp' hp, pr_eq_le one_le_two p]
  · linarith [(unif _).pr_eq_zero (not_exists.1 h)]

/-- So is an event that determines one of two random functions from the other. -/
private theorem rare₂ {event : Quad V → Quad V → Prop}
    (unique : (∀ a b b', event a b → event a b' → b = b') ∨ ∀ b a a', event a b → event a' b → a = a') :
    ((unif (Quad V)).ex fun a => (unif (Quad V)).pr (event a)) ≤ 3 * (1 / Nat.card V) := by
  rcases unique with h | h
  · exact Law.ex_le_const _ fun a => rare (h a)
  · exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun b => rare (h b))

private theorem affine_coincide (i j : Fin 4) (lt : i < j) :
    ((affineTest X V).pr fun E => E.var i = E.var j) ≤ 3 * (1 / Nat.card V) := by
  rw [pr_affineTest]
  refine (unif X).ex_le_const fun x => (unif (Quad V)).ex_le_const fun p => rare₂ ?_
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ :
    i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3 ∨ (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) := by revert i j; decide
  · exact .inr fun _ _ _ h h' => by simp at h h'; exact h.symm.trans h'
  · exact .inr fun _ _ _ h h' => by simp at h h'; exact add_left_cancel (h.trans h'.symm)
  all_goals exact .inl fun _ _ _ h h' => by simp at h h'; simpa using h.symm.trans h'

private theorem complement_coincide (i j : Fin 2) (lt : i < j) :
    ((complementTest X V).pr fun E => E.var i = E.var j) ≤ 3 * (1 / Nat.card V) := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact (unif X).ex_le_const fun x => rare (event := fun p => (x, p) = (x, p + 1)) (by simp [reedMuller_one_ne_zero])

private theorem product_coincide (i j : Fin 2) (lt : i < j) :
    ((productTest X V).pr fun E => E.var i = E.var j) ≤ 3 * (1 / Nat.card V) := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  classical
  simpa [productTest, Law.pr_eq] using pr_times_eq_zero_le (V := V)

end Distinct

omit [Finite X] [Nonempty X] in
private theorem constraint_coincide (j j' : Fin (11 * 2)) (lt : j < j') :
    ((constraintTest S).pr fun E => E.var j = E.var j') ≤ 3 * (1 / Nat.card (Fin 4 → F)) := by
  obtain ⟨⟨i, b⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨i', b'⟩, rfl⟩ := finProdFinEquiv.surjective j'
  refine S.ex_le_const fun s => (unif F).ex_le_const fun c => ?_
  show ((unif _).pr fun p => (valuesEquation _ _ p).var _ = (valuesEquation _ _ p).var _) ≤ _
  generalize (fun i => traceBit c (s.Q i)) = r
  simp only [valuesEquation, Equation.ofTable_var]
  rw [unif_fun, Law.pr_pi_update _ i]
  refine Law.ex_le_const _ fun p => rare fun a a' h h' => ?_
  rcases eq_or_ne i' i with rfl | ne
  · have moves : nonzero (r i') ≠ 0 := by unfold nonzero; split_ifs with h; exacts [reedMuller_one_ne_zero, h]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : b = 0 ∧ b' = 1 ∨ b = 1 ∧ b' = 0 := by
      have : b ≠ b' := fun eq => lt.ne (eq ▸ rfl)
      omega
    all_goals simp [moves] at h
  · simp only [Function.update_self, Function.update_of_ne ne, Prod.mk.injEq] at h h'
    exact add_right_cancel (h.2.trans h'.2.symm)

/-- **Lemma 7.4(b).** The variables of an equation are distinct, except with probability `O(1 / q⁴)`. -/
theorem repeats_firstSystem : repeats (firstSystem S) ≤ 726 / Fintype.card F ^ 4 := by
  refine Kind.random.ex_le_const fun t => ?_
  have coincide : ∀ i j, i < j → ((test S t).pr fun E => E.var i = E.var j) ≤ 3 * (1 / Nat.card (Fin 4 → F)) := by
    cases t
    exacts [affine_coincide, complement_coincide, product_coincide, constraint_coincide S]
  have short : t.arity ≤ 22 := by cases t <;> decide
  calc _ ≤ _ := pr_not_injective_le coincide
    _ ≤ (22 : ℕ) ^ 2 / 2 * (3 * (1 / (Nat.card (Fin 4 → F) : ℝ))) :=
      mul_le_mul_of_nonneg_right (card_pairs_le short) (by generalize Nat.card (Fin 4 → F) = q; positivity)
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]; push_cast; ring

end MinimumBisection
