import Walking.Minicrypt.HeavyQueries.FiniteSums
/-! Defines an abstract key agreement game with a random oracle and at most one query per step, the event that the
eavesdropper knows all shared queries, and the condition that no unknown query is heavy. Proves that probabilities
are nonnegative and monotone. -/
namespace QueryModel
open Classical
set_option linter.unusedSectionVars false

abbrev Execution (Q A RA RB : Type) := RA × RB × (Q → A)

structure Game (Q A RA RB Λ K : Type) (nA nB : Nat) where
  T : Nat
  /-- the full transcript -/
  tr : Execution Q A RA RB → Λ
  /-- the part of a transcript that is public at time t -/
  pub : Nat → Λ → Λ
  pub_refine : ∀ t x y, pub (t + 1) x = pub (t + 1) y → pub t x = pub t y
  pub_zero : ∀ x y, pub 0 x = pub 0 y
  /-- queries asked before time t, and the query asked in step t -/
  qa : Nat → Execution Q A RA RB → List Q
  qb : Nat → Execution Q A RA RB → List Q
  na : Nat → Execution Q A RA RB → Option Q
  nb : Nat → Execution Q A RA RB → Option Q
  sA : Execution Q A RA RB → K
  sB : Execution Q A RA RB → K
  qa_zero : ∀ ω, qa 0 ω = []
  qb_zero : ∀ ω, qb 0 ω = []
  qa_succ : ∀ t ω, t < T → qa (t + 1) ω = qa t ω ++ (na t ω).toList
  qb_succ : ∀ t ω, t < T → qb (t + 1) ω = qb t ω ++ (nb t ω).toList
  one_asks : ∀ t ω, t < T → na t ω = none ∨ nb t ω = none
  qa_len : ∀ t ω, t ≤ T → (qa t ω).length ≤ nA
  qb_len : ∀ t ω, t ≤ T → (qb t ω).length ≤ nB
  /-- Alice's run from ω and Bob's run from ω' can be glued into one run -/
  glue : ∀ t (ω ω' : Execution Q A RA RB) (H : Q → A), t ≤ T →
    pub t (tr ω) = pub t (tr ω') →
    (∀ q, q ∈ qa t ω → H q = ω.2.2 q) → (∀ q, q ∈ qb t ω' → H q = ω'.2.2 q) →
    pub t (tr (ω.1, ω'.2.1, H)) = pub t (tr ω) ∧
    qa t (ω.1, ω'.2.1, H) = qa t ω ∧ qb t (ω.1, ω'.2.1, H) = qb t ω' ∧
    (t < T → na t (ω.1, ω'.2.1, H) = na t ω ∧ nb t (ω.1, ω'.2.1, H) = nb t ω') ∧
    (t = T → sA (ω.1, ω'.2.1, H) = sA ω ∧ sB (ω.1, ω'.2.1, H) = sB ω')

section
variable {Q A RA RB Λ K : Type} [Enum Q] [Enum A] [Enum RA] [Enum RB] [Enum (Q → A)]

noncomputable def Randomness.w (D : Randomness Q A RA RB) (ω : Execution Q A RA RB) : Rat :=
  D.coinA ω.1 * D.coinB ω.2.1 * lprod Enum.elems (fun q => D.answer q (ω.2.2 q))

noncomputable def Randomness.mass (D : Randomness Q A RA RB) (p : Execution Q A RA RB → Prop) : Rat :=
  total (fun ω => D.w ω * ind (p ω))

theorem lprod_nonneg {α : Type} (l : List α) {φ : α → Rat} (h : ∀ a, 0 ≤ φ a) : 0 ≤ lprod l φ := by
  induction l with
  | nil => simp [lprod]; grind
  | cons a l ih => exact Rat.mul_nonneg (h a) ih

theorem Randomness.w_nonneg (D : Randomness Q A RA RB) (ω : Execution Q A RA RB) : 0 ≤ D.w ω :=
  Rat.mul_nonneg (Rat.mul_nonneg (D.coinA_nonneg _) (D.coinB_nonneg _))
    (lprod_nonneg _ (fun q => D.answer_nonneg q _))

theorem Randomness.mass_nonneg (D : Randomness Q A RA RB) (p : Execution Q A RA RB → Prop) : 0 ≤ D.mass p :=
  total_nonneg (fun ω => Rat.mul_nonneg (D.w_nonneg ω) (ind_nonneg _))

theorem Randomness.mass_mono (D : Randomness Q A RA RB) {p q : Execution Q A RA RB → Prop} (h : ∀ ω, p ω → q ω) :
    D.mass p ≤ D.mass q :=
  total_mono (fun ω => Rat.mul_le_mul_of_nonneg_left (ind_mono (h ω)) (D.w_nonneg ω))

namespace Game
variable {nA nB : Nat} (G : Game Q A RA RB Λ K nA nB)

/-- Executions consistent with Eve's view: public part m at time t, known pairs P. -/
def Cell (t : Nat) (m : Λ) (P : List (Q × A)) (ω : Execution Q A RA RB) : Prop :=
  G.pub t (G.tr ω) = m ∧ ∀ p, p ∈ P → ω.2.2 p.1 = p.2

/-- Eve knows every query shared by Alice and Bob. -/
def Good (t : Nat) (P : List (Q × A)) (ω : Execution Q A RA RB) : Prop :=
  ∀ q, q ∈ G.qa t ω → q ∈ G.qb t ω → q ∈ P.map Prod.fst

def GoodView (t : Nat) (m : Λ) (P : List (Q × A)) (ω : Execution Q A RA RB) : Prop :=
  G.Cell t m P ω ∧ G.Good t P ω

/-- No query outside P is heavy. -/
def Light (D : Randomness Q A RA RB) (θA θB : Rat) (t : Nat) (m : Λ) (P : List (Q × A)) : Prop :=
  ∀ q, q ∉ P.map Prod.fst →
    D.mass (fun ω => G.GoodView t m P ω ∧ q ∈ G.qa t ω) ≤ θA * D.mass (G.GoodView t m P) ∧
    D.mass (fun ω => G.GoodView t m P ω ∧ q ∈ G.qb t ω) ≤ θB * D.mass (G.GoodView t m P)

end Game
end
end QueryModel
