import RigidMatrices.AlmostLinear.Small

/-!
# Linking the results of a program by their carries

Lifting represents a matrix only modulo `P`. This determines traces if the entries are known to be small, and in the
other direction a trace can show that the entries of another matrix are small. To exploit this we link the results
together: the matrix `Φ t` holds, modulo `P`, the result of step `t` plus the carry of `Φ (t + 1)`. Then a single test
shows both that a step is correct and that the next remainder is small.

This file has the arithmetic of the paper's lemma on the norms of results. Our programs have a fixed number of
registers, each with its own chain, so that a step refers only to the step before.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {p P ν b : ℕ} {Y : IntMatrix ν}

/-! ## Programs -/

/-- A program has 32 registers, each of which holds a matrix. -/
abbrev Register : Type := Fin 32

/-- The new content of a register: a combination of two registers and their product, plus a described matrix. -/
structure Assignment (p ν : ℕ) where
  (first second : Register)
  (product left right : ℤ)
  constant : Description p ν

instance : Data (Assignment p ν) := .comap fun A => (A.first, A.second, A.product, A.left, A.right, A.constant)

/-- The matrix that is assigned, if the registers hold `E`. -/
def Assignment.eval (A : Assignment p ν) (E : Register → IntMatrix ν) : IntMatrix ν :=
  A.product • (E A.first * E A.second) + A.left • E A.first + A.right • E A.second + integers A.constant.value

/-- A step assigns to all registers at once. -/
abbrev Step (p ν : ℕ) : Type := Register → Assignment p ν

/-- A straight-line program is a sequence of steps. -/
abbrev Program (p ν : ℕ) : Type := ℕ → Step p ν

/-- The registers after `t` steps, starting from `E`. -/
def run (program : Program p ν) (E : Register → IntMatrix ν) : ℕ → Register → IntMatrix ν
  | 0 => E
  | t + 1 => fun r => (program t r).eval (run program E t)

/-! ## Remainders and carries -/

/-- How the verifier computes `z.bdiv P`, the quotient rounded to the nearest integer. -/
theorem bdiv_eq_ediv (z : ℤ) (P : ℕ) : z.bdiv P = (z + (P / 2 : ℕ)) / P := by
  rcases P.eq_zero_or_pos with rfl | pos
  · simp [Int.bdiv]
  have := z.bdiv_add_bmod' P
  have := z.le_bmod pos
  have := z.bmod_lt pos
  rw [eq_comm, Int.ediv_eq_iff_of_pos] <;> omega

/-- A small number is the centered representative of any number that is congruent to it. -/
theorem bmod_eq_of_small {y z : ℤ} (small : |y| ≤ 2 ^ b) (large : 2 ^ (b + 2) ≤ P) (same : (y : ZMod P) = z) :
    z.bmod P = y := by
  have : (2 : ℤ) ^ b * 4 ≤ P := by rw [Nat.pow_add] at large; exact_mod_cast large
  have : (0 : ℤ) < 2 ^ b := by positivity
  rw [abs_le] at small
  exact (Int.bmod_eq_iff (by omega)).2 ⟨by omega, by omega, (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 same.symm⟩

/-- The rounded quotients of the entries. The paper writes `Ψ`. -/
def carry (P : ℕ) (X : IntMatrix ν) : IntMatrix ν := X.map (·.bdiv P)

/-- The centered representatives of the entries. The paper writes `Y`. -/
def remainder (P : ℕ) (X : IntMatrix ν) : IntMatrix ν := X - (P : ℤ) • carry P X

theorem Small.carry_eq (small : Small b Y) (large : 2 ^ (b + 2) ≤ P) (C : IntMatrix ν) :
    carry P (Y + (P : ℤ) • C) = C := Matrix.ext fun u v => by
  have split := (Y u v + P * C u v).bmod_add_bdiv P
  rw [bmod_eq_of_small (small u v) large (by simp), add_right_inj] at split
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 ((Nat.two_pow_pos _).trans_le large).ne') split

theorem Small.remainder_eq (small : Small b Y) (large : 2 ^ (b + 2) ≤ P) (C : IntMatrix ν) :
    remainder P (Y + (P : ℤ) • C) = Y := by
  rw [remainder, small.carry_eq large, add_sub_cancel_right]

/-! ## The test for one step -/

variable (P) (Φ : ℕ → Register → IntMatrix ν)

/-- The contents of the registers that the matrices `Φ` stand for. -/
def decoded (t : ℕ) (r : Register) : IntMatrix ν := remainder P (Φ t r) - carry P (Φ (t + 1) r)

/-- What the remainder of `Φ (t + 2)` has to be, if step `t` is correct. -/
def predicted (A : Assignment p ν) (t : ℕ) (r : Register) : IntMatrix ν :=
  Φ (t + 2) r - (P : ℤ) • (remainder P (Φ (t + 1) r) - A.eval (decoded P Φ t))

/-- The remainders that occur in the prediction of step `t` are small, so that its norm can be computed. -/
def Ready (b t : ℕ) : Prop := ∀ r (d : Fin 2), Small b (remainder P (Φ (t + d) r))

variable {P Φ} {A : Assignment p ν} {t : ℕ} {r : Register}

theorem predicted_eq (correct : decoded P Φ (t + 1) r = A.eval (decoded P Φ t)) :
    predicted P Φ A t r = remainder P (Φ (t + 2) r) := by
  rw [predicted, ← correct, decoded, sub_sub_cancel, remainder]

/-- **The test.** The prediction is congruent to `Φ (t + 2)`. So if it is small, it is the remainder, and the step is
correct. -/
theorem correct_of_small (small : Small b (predicted P Φ A t r)) (large : 2 ^ (b + 2) ≤ P) :
    decoded P Φ (t + 1) r = A.eval (decoded P Φ t) := by
  have := small.carry_eq large (remainder P (Φ (t + 1) r) - A.eval (decoded P Φ t))
  rw [predicted, sub_add_cancel] at this
  rw [decoded, this, sub_sub_cancel]

/-- Up to a factor, the content of a register is linear in the `Φ` and their remainders. -/
theorem smul_decoded :
    (P : ℤ) • decoded P Φ t r = (P : ℤ) • remainder P (Φ t r) - Φ (t + 1) r + remainder P (Φ (t + 1) r) := by
  rw [decoded, smul_sub, remainder.eq_1 P (Φ (t + 1) r)]
  abel

/-- So, up to a factor, the prediction is quadratic in them. -/
theorem smul_predicted : ((P : ℤ) * P) • predicted P Φ A t r =
    (P * A.product) • ((P : ℤ) • decoded P Φ t A.first * (P : ℤ) • decoded P Φ t A.second) + ((P : ℤ) * P) •
      (Φ (t + 2) r + A.left • (P : ℤ) • decoded P Φ t A.first + A.right • (P : ℤ) • decoded P Φ t A.second +
        (P : ℤ) • (integers A.constant.value - remainder P (Φ (t + 1) r))) := by
  simp only [predicted, Assignment.eval, Matrix.smul_mul, Matrix.mul_smul]
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## The tests for a whole program -/

variable (P Φ) in
/-- The first remainders are small, and so are the norms of the predictions for `K` steps. -/
def PassesTests (b K : ℕ) (program : Program p ν) : Prop :=
  Ready P Φ b 0 ∧ ∀ r (t : Fin K), SmallNorm b (predicted P Φ (program t r) t r)

variable {K : ℕ} {program : Program p ν}

/-- A step that passes its tests makes the next one ready. -/
theorem Ready.succ (h : Ready P Φ b t) (large : 2 ^ (b + 2) ≤ P)
    (passes : ∀ r, SmallNorm b (predicted P Φ (program t r) t r)) : Ready P Φ b (t + 1)
  | r, 0 => h r 1
  | r, 1 => predicted_eq (correct_of_small (passes r).small large) ▸ (passes r).small

/-- So it is enough to have a way of testing the steps that are ready. -/
theorem passesTests_iff {Test : Register → Fin K → Prop} (large : 2 ^ (b + 2) ≤ P)
    (same : ∀ r (t : Fin K), Ready P Φ b t → (Test r t ↔ SmallNorm b (predicted P Φ (program t r) t r))) :
    PassesTests P Φ b K program ↔ Ready P Φ b 0 ∧ ∀ r t, Test r t := by
  refine and_congr_right fun start => ?_
  have ready (passes : ∀ t : Fin K, Ready P Φ b t → ∀ r, SmallNorm b (predicted P Φ (program t r) t r)) (t : Fin K) :
      Ready P Φ b t :=
    Fin.induction (motive := fun t : Fin (K + 1) => Ready P Φ b t) start (fun t h => h.succ large (passes t h))
      t.castSucc
  exact ⟨fun passes r t => (same r t (ready (fun t _ r => passes r t) t)).2 (passes r t),
    fun tests r t => (same r t (ready (fun t h r => (same r t h).1 (tests r t)) t)).1 (tests r t)⟩

/-- Matrices that pass the tests stand for a run of the program. -/
theorem PassesTests.run_eq (h : PassesTests P Φ b K program) (large : 2 ^ (b + 2) ≤ P) :
    run program (decoded P Φ 0) K = decoded P Φ K := by
  suffices ∀ t ≤ K, run program (decoded P Φ 0) t = decoded P Φ t from this K le_rfl
  intro t le
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih (by omega)]
    exact funext fun r => (correct_of_small (h.2 r ⟨t, le⟩).small large).symm

/-- Conversely, matrices that stand for a run pass the tests, if their remainders are small. -/
theorem passesTests_of_run {E : ℕ → Register → IntMatrix ν}
    (steps : ∀ t < K, ∀ r, E (t + 1) r = (program t r).eval (E t))
    (h : ∀ r, ∀ t < K + 2, Small b (remainder P (Φ t r)) ∧ decoded P Φ t r = E t r) :
    PassesTests P Φ (ν + b) K program := by
  have same {t} (lt : t < K + 2) : decoded P Φ t = E t := funext fun r => (h r t lt).2
  refine ⟨fun r d => (h r _ (by omega)).1.mono (Nat.le_add_left ..), fun r t => ?_⟩
  rw [predicted_eq (by rw [same (by omega), same (by omega), steps t t.2])]
  exact (h r _ (by omega)).1.smallNorm

end RigidMatrices.AlmostLinear
