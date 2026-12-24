import Mod2Mod3.Cubes.Sparse
import Shared.Complexity.Circuit.Boolean

/-! # From the answers to a list of candidates for the rows

Fix all directions but the last, so that few rows survive. A last direction is then zero-sum if and only if it is orthogonal to
all of these rows.

The paper finds the span of the surviving rows by linear algebra. We choose the last directions so that the rows can be read
off directly. Take a few vectors b, and ask about the i-th unit vector plus each combination of them. An answer "yes" says
that bit i of every surviving row equals its inner product with that combination. So a surviving row is known once its few
inner products with the vectors b are guessed, and each guess gives one candidate. -/

namespace Mod2Mod3
open Complexity Cryptography Finset

variable {n a e : ℕ} {f : Str n → F3} {S : Finset (Str n)} {α : Str n → F3} {κ : Str n}

/-- All directions but the last, and the e vectors from which the last directions are made. -/
abbrev Probe (n a e : ℕ) : Type := (Fin a → Str n) × (Fin e → Str n)

/-- The question of the probe p for the position q.1 and the combination q.2. -/
def question (p : Probe n a e) (q : Fin n × Str e) : Fin (a + 1) → Str n := Fin.cons (Pi.single q.1 1 + corner p.2 q.2) p.1

/-- The row that the answers describe, if its inner products with the vectors of the probe are τ. -/
def candidate (answers : Fin n × Str e → F2) (τ : Str e) : Str n :=
  fun i => if ∀ c, answers (i, c) = 1 → c ⬝ᵥ τ = 1 then 1 else 0

/-- On the rows W, every position agrees with some combination of the vectors b. -/
def Spans (b : Fin e → Str n) (W : Finset (Str n)) : Prop := ∀ i, ∃ c, ∀ κ ∈ W, κ ⬝ᵥ corner b c = κ i

/-- The probe p catches the row κ among the rows S: the row survives, and for each position some answer is yes. -/
def Catches (p : Probe n a e) (S : Finset (Str n)) (κ : Str n) : Prop :=
  Survives κ p.1 ∧ Spans p.2 {κ' ∈ S | Survives κ' p.1}

/-- The answer is yes if and only if bit i of every surviving row is its inner product with the combination c. -/
theorem answer_question (nonzero : ∀ κ ∈ S, α κ ≠ 0) (eq : ∀ x, f x = ∑ κ ∈ S, α κ * character κ x) (p : Probe n a e)
    (i : Fin n) (c : Str e) : answer f (question p (i, c)) = 1 ↔ ∀ κ ∈ S, Survives κ p.1 → κ ⬝ᵥ corner p.2 c = κ i := by
  have yes : answer f (question p (i, c)) = 1 ↔ ZeroSum f (question p (i, c)) := by simp [answer]
  have survives (κ : Str n) : Survives κ (question p (i, c)) ↔ Survives κ p.1 ∧ κ ⬝ᵥ corner p.2 c ≠ κ i := by
    rw [Survives, Fin.forall_fin_succ, and_comm, ← F2.add_eq_one_iff, add_comm _ (κ i)]
    simp only [question, Fin.cons_zero, Fin.cons_succ, dotProduct_add, dotProduct_single, mul_one, Survives]
  simp only [yes, zeroSum_iff nonzero eq, survives, not_and, ne_eq, not_not]

/-- A row that a probe catches is one of its candidates. -/
theorem Catches.is_candidate {p : Probe n a e} (h : Catches p S κ) (mem : κ ∈ S) (nonzero : ∀ κ ∈ S, α κ ≠ 0)
    (eq : ∀ x, f x = ∑ κ ∈ S, α κ * character κ x) :
    candidate (fun q => answer f (question p q)) (fun j => κ ⬝ᵥ p.2 j) = κ := by
  funext i
  have tells (c) (yes : answer f (question p (i, c)) = 1) : (c ⬝ᵥ fun j => κ ⬝ᵥ p.2 j) = κ i :=
    (dotProduct_corner κ p.2 c).symm.trans ((answer_question nonzero eq p i c).1 yes κ mem h.1)
  obtain ⟨c, agrees⟩ := h.2 i
  have yes := (answer_question nonzero eq p i c).2 fun κ' mem' survives => agrees κ' (mem_filter.2 ⟨mem', survives⟩)
  by_cases one : κ i = 1
  · exact (ite_eq_left fun c yes => (tells c yes).trans one).trans one.symm
  · exact (ite_eq_right fun all => one ((tells c yes).symm.trans (all c yes))).trans (F2.ne_one_iff.1 one).symm

theorem hasCirc_candidate (τ : Str e) : HasCirc (fun answers : Fin n × Str e → F2 => candidate answers τ) (n * 2 ^ e) := by
  have implies : ∀ x y : F2, (x = 1 → y = 1) ↔ x * (y + 1) + 1 = 1 := by decide
  have bit (i : Fin n) : HasCirc (fun answers : Fin n × Str e → F2 => candidate answers τ i) _ :=
    (HasCirc.prod_unary (s := 0) univ (fun c x => x * (c ⬝ᵥ τ + 1) + 1) fun c _ => (IsProj.apply (i, c)).hasCirc).congr
      fun answers => F2.prod_eq_ite _ _ (by simp only [mem_univ, true_imp_iff, implies])
  exact (HasCirc.pi_const bit).mono (by simp)

end Mod2Mod3
