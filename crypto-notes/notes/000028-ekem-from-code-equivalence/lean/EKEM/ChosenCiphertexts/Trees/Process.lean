import EKEM.ChosenCiphertexts.Worlds
import Shared.Quantum.Operators
import Shared.Probability.Basic

/-! # An attacker as a tree

For the comparison of games, all that matters of an attacker is the tree of its measurements and queries. The classical
outcomes select a branch, and the state of the qubits is carried down the tree without being renormalized. -/

noncomputable section
namespace EKEM
open Matrix Shared.Quantum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- A hash query in superposition. It reads the hash function only at the questions that have an amplitude. -/
structure Superposed where
  question : ι → List Bool
  op : Hash → Op ι
  isometry : ∀ H ψ, normSq (op H *ᵥ ψ) = normSq ψ
  reads : ∀ H H' ψ, (∀ z, ψ z ≠ 0 → H (question z) = H' (question z)) → op H *ᵥ ψ = op H' *ᵥ ψ

variable (ι) in
inductive Process
  | halt (output : Bool)
  /-- A gate, a coin or a measurement. -/
  | branch (K : Bool → Op ι) (total : ∀ ψ, ∑ b, normSq (K b *ᵥ ψ) = normSq ψ) (next : Bool → Process)
  | ask (kind : Option Query) (question : List Bool) (next : (ℕ → Bool) → Process)
  | superposed (q : Superposed ι) (next : Process)

def noMarks : Marks := fun _ _ _ => False

/-- The two worlds answer all unmarked questions in the same way. -/
def World.AgreeOff (W W' : World) (Z : Marks) : Prop :=
  ∀ s kind x, ¬ Z s kind x → W.response s kind x = W'.response s kind x

open Classical in
/-- The answer to a classical query, unless it is marked. -/
def World.pass (W : World) (Z : Marks) (s : Record) (kind : Option Query) (x : List Bool) : Option (ℕ → Bool) :=
  if Z s kind x then none else W.response s kind x

/-- A query in superposition, on the part of the state whose question is not marked. -/
def Superposed.pass (q : Superposed ι) (W : World) (Z : Marks) (s : Record) : Op ι :=
  q.op (W.hash s) * proj fun z => ¬ Z s none (q.question z)

theorem Superposed.normSq_pass (q : Superposed ι) (W : World) (Z : Marks) (s : Record) (ψ : Ket ι) :
    normSq (q.pass W Z s *ᵥ ψ) = normSq ψ - outcomeProb ψ fun z => Z s none (q.question z) := by
  rw [pass, ← mulVec_mulVec, q.isometry, ← outcomeProb_eq_normSq, eq_sub_iff_add_eq', outcomeProb_add_not]

namespace Process

/-- The probability that the run with the marks `Z` is not interrupted and outputs 1. -/
def accepts (W : World) (Z : Marks) : Process ι → Record → Ket ι → ℝ
  | halt b, _, ψ => if b then normSq ψ else 0
  | branch K _ next, s, ψ => ∑ b, accepts W Z (next b) s (K b *ᵥ ψ)
  | ask kind x next, s, ψ => (W.pass Z s kind x).elim 0 fun y => accepts W Z (next y) (s.next kind x) ψ
  | superposed q next, s, ψ => accepts W Z next s (q.pass W Z s *ᵥ ψ)

open Classical in
/-- The query weight of `Y` in the run with the marks `Z`. If `Y` is a part of `Z`, this is the probability that the run
is interrupted at a question in `Y`. -/
def weight (W : World) (Z Y : Marks) : Process ι → Record → Ket ι → ℝ
  | halt _, _, _ => 0
  | branch K _ next, s, ψ => ∑ b, weight W Z Y (next b) s (K b *ᵥ ψ)
  | ask kind x next, s, ψ => (if Y s kind x then normSq ψ else 0) +
      (W.pass Z s kind x).elim 0 fun y => weight W Z Y (next y) (s.next kind x) ψ
  | superposed q next, s, ψ =>
      outcomeProb ψ (fun z => Y s none (q.question z)) + weight W Z Y next s (q.pass W Z s *ᵥ ψ)

/-- On every branch there are at most `Q` queries, where a classical one counts as `c`. -/
def Asks (c : ℕ) : Process ι → (Q : ℕ) → Prop
  | halt _, _ => True
  | branch _ _ next, Q => ∀ b, Asks c (next b) Q
  | ask _ _ next, Q => ∃ Q', Q = c + Q' ∧ ∀ y, Asks c (next y) Q'
  | superposed _ next, Q => ∃ Q', Q = 1 + Q' ∧ Asks c next Q'

variable (P : Process ι) {W W' : World} {Z Y : Marks} (s : Record) (ψ : Ket ι)

theorem accepts_nonneg : 0 ≤ P.accepts W Z s ψ := by
  induction P generalizing s ψ with
  | halt b => cases b <;> simp [accepts, normSq_nonneg]
  | branch K _ next ih => exact Finset.sum_nonneg fun b _ => ih ..
  | ask kind x next ih => rw [accepts]; cases W.pass Z s kind x; exacts [le_rfl, ih ..]
  | superposed q next ih => exact ih ..

theorem weight_nonneg : 0 ≤ P.weight W Z Y s ψ := by
  induction P generalizing s ψ with
  | halt b => exact le_rfl
  | branch K _ next ih => exact Finset.sum_nonneg fun b _ => ih ..
  | ask kind x next ih =>
    refine add_nonneg (by split_ifs <;> simp [normSq_nonneg]) ?_
    cases W.pass Z s kind x; exacts [le_rfl, ih ..]
  | superposed q next ih => exact add_nonneg (outcomeProb_nonneg ..) (ih ..)

theorem accepts_add_weight_le : P.accepts W Z s ψ + P.weight W Z Z s ψ ≤ normSq ψ := by
  induction P generalizing s ψ with
  | halt b => cases b <;> simp [accepts, weight, normSq_nonneg]
  | branch K total next ih =>
    rw [accepts, weight, ← total, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => ih ..
  | ask kind x next ih =>
    rw [accepts, weight, World.pass]
    split_ifs
    · simp
    · cases W.response s kind x <;> simp [ih, normSq_nonneg]
  | superposed q next ih =>
    rw [accepts, weight]
    linarith [ih s (q.pass W Z s *ᵥ ψ), q.normSq_pass W Z s ψ]

/-- The union bound for query weights. -/
theorem weight_le_sum {κ : Type} [Fintype κ] {Ys : κ → Marks} (cover : ∀ s k x, Y s k x → ∃ i, Ys i s k x) :
    P.weight W Z Y s ψ ≤ ∑ i, P.weight W Z (Ys i) s ψ := by
  classical
  have union (s k x) {r : ℝ} (hr : 0 ≤ r) : (if Y s k x then r else 0) ≤ ∑ i, if Ys i s k x then r else 0 := by
    have nonneg (i) (_ : i ∈ Finset.univ) : 0 ≤ if Ys i s k x then r else 0 := by split_ifs <;> simp [hr]
    split_ifs with h
    · obtain ⟨i, hi⟩ := cover s k x h
      simpa only [ite_eq_left hi] using Finset.single_le_sum nonneg (Finset.mem_univ i)
    · exact Finset.sum_nonneg nonneg
  induction P generalizing s ψ with
  | halt b => simp [weight]
  | branch K _ next ih => exact (Finset.sum_le_sum fun b _ => ih ..).trans Finset.sum_comm.le
  | ask kind x next ih =>
    simp only [weight, Finset.sum_add_distrib]
    refine add_le_add (union s kind x (normSq_nonneg ψ)) ?_
    cases W.pass Z s kind x <;> simp [ih]
  | superposed q next ih =>
    simp only [weight, Finset.sum_add_distrib]
    exact add_le_add ((Finset.sum_le_sum fun z _ => union s none _ (sq_nonneg _)).trans Finset.sum_comm.le) (ih ..)

/-- A run does not depend on the answers to marked questions. -/
theorem run_congr (h : W.AgreeOff W' Z) :
    P.accepts W Z = P.accepts W' Z ∧ P.weight W Z Y = P.weight W' Z Y := by
  classical
  have same (s k x) : W.pass Z s k x = W'.pass Z s k x := ite_congr rfl (fun _ => rfl) (h s k x)
  have quantum (q : Superposed ι) (s ψ) : q.pass W Z s *ᵥ ψ = q.pass W' Z s *ᵥ ψ := by
    simp only [Superposed.pass, ← mulVec_mulVec]
    exact q.reads _ _ _ fun z hz => Option.some.inj (h s none _ fun marked => hz (by simp [proj_mulVec, marked]))
  induction P with
  | halt b => exact ⟨rfl, rfl⟩
  | branch K _ next ih => constructor <;> funext s ψ <;> simp only [accepts, weight, ih]
  | ask kind x next ih => constructor <;> funext s ψ <;> simp only [accepts, weight, ih, same]
  | superposed q next ih => constructor <;> funext s ψ <;> simp only [accepts, weight, ih, quantum]

end Process

end EKEM
