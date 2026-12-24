import SizeDepth.Formula.Block
import SizeDepth.Formula.Constants
import SizeDepth.Formula.Shape

/-!
# The procedure as a formula

The right-hand side of the identity, written as a formula over the tensor power of the field, and the cost of its longest
path. The equation for a register refers only to blocks at least `K` places earlier, so a path passes through one equation
in each phase and not one in each block. That is where depth is saved.
-/

noncomputable section

namespace SizeDepth

open Complexity Expr

/-- The leaves of a formula over the tensor power: the inputs, and the basis element `p` in the tensor factor `v`. -/
abbrev Leaf (ι : Type) : Type := ι ⊕ Binary ℕ × Binary ℕ

/-- The unknowns `(v, j, q)` of the equations: the bit `q` of the word `j` that block `v` finds in its register. -/
abbrev Unknown : Type := Binary ℕ × Binary ℕ × Binary ℕ

variable {ι : Type}

def register (v j q : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) := var (.inr (⟨v⟩, ⟨j⟩, ⟨q⟩))

namespace Shape

variable (S : Shape) (step : Program ι)

/-- `y_v[j, i]`, the guess that block `v` reads by unpacking its register. -/
def read (v j i : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) :=
  sumRange (2 * S.u) fun q =>
    (sumRange (2 * S.u) fun p => (sumRange S.u fun c => const (unpackBit S.u p i q c)) * var (.inl (.inr (⟨v⟩, ⟨p⟩)))) *
      register v j q

/-- The guess for the bit number `n` of the program. -/
def readBit (n : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) := S.read (n / S.b) (n / S.u % S.W) (n % S.u)

/-- The input, and the guesses of the blocks before `v`. -/
def guessesBefore (v : ℕ) (i : ι ⊕ Binary ℕ) : Expr Guess (Leaf ι ⊕ Unknown) :=
  i.elim (fun i => var (.inl (.inl i))) fun n => if n.val < v * S.b then S.readBit n.val else 0

/-- `φ_v[j, i]`, the block polynomial at these guesses. -/
def result (v j i : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) :=
  ((step.blockPoly (v * S.b) S.b (j * S.u + i)).rename fun _ => .block).subst fun i => S.guessesBefore v i

/-- `M[p, q]`, the matrix of division by the scalar of block `v`. The summation variable holds the inverses of the scalars. -/
def divide {κ : Type} (v p q : ℕ) : Expr Guess κ :=
  sumRange (2 * S.u) fun r => guess .scalars (v * (2 * S.u) + r) * const (rootBit S.u p (q + r))

/-- **The equation for a register.** In the first phase it is a summation variable. After that, it is the error of the
block `K` places earlier, divided by that block's scalar. -/
def equation (v j p : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) :=
  if v < S.K then guess .registers (v * (S.W * (2 * S.u)) + (j * (2 * S.u) + p))
  else sumRange (2 * S.u) fun q => S.divide (v - S.K) p q *
    (register (v - S.K) j q + sumRange S.u fun i => const (packBit S.u q i) * S.result step (v - S.K) j i)

/-- Substituting the equations into one another gives a formula for each unknown of the blocks before `v`. -/
def solve (v : ℕ) : Leaf ι ⊕ Unknown → Expr Guess (Leaf ι)
  | .inl leaf => var leaf
  | .inr (⟨v'⟩, ⟨j⟩, ⟨q⟩) =>
    if v' < v ∧ j < S.W ∧ q < 2 * S.u then (S.equation step v' j q).subst (solve (v' - (S.K - 1))) else 0
termination_by v

/-- `ψ`: the guess for the bit `n`, times the test that all registers end at zero. -/
def tested (n : ℕ) : Expr Guess (Leaf ι ⊕ Unknown) :=
  S.readBit n * prodRange S.K fun κ => prodRange S.W fun j => prodRange (2 * S.u) fun q => 1 + register (S.h + κ) j q

/-- The test that no scalar is zero. -/
def nonzero {κ : Type} : Expr Guess κ :=
  prodRange S.h fun v => 1 + prodRange (2 * S.u) fun q => 1 + guess .scalars (v * (2 * S.u) + q)

/-- The sum of `ψ` over the nonzero scalars and the first contents of the registers. -/
def total (n : ℕ) : Expr Guess (Leaf ι) :=
  sum .scalars (S.h * (2 * S.u)) <|
    S.nonzero * sum .registers (S.K * (S.W * (2 * S.u))) ((S.tested n).subst (S.solve step (S.h + S.K)))

/-! ## The cost of a path (Lemma 7.6) -/

variable {step} {s : ℕ}

theorem cost_readBit_le (n : ℕ) : (S.readBit n : Expr Guess (Leaf ι ⊕ Unknown)).cost s ≤ 4 * (s * S.ℓ) :=
  (cost_sumRange_le S.two_u_le fun _ _ => cost_mul_le (cost_sumRange_le S.two_u_le fun _ _ =>
    cost_mul_le (cost_sumRange_le S.u_le fun _ _ => (cost_const _).le) (Nat.zero_le _)) (Nat.zero_le _)).trans
    (by have := S.three_mul_le s; omega)

variable (shallow : ∀ n, (step n).cost s ≤ s * S.ℓ)
include shallow

theorem cost_result_le (v j i : ℕ) : (S.result step v j i).cost s ≤ S.b + 8 * (s * S.ℓ) := by
  refine (cost_subst_le (c := 4 * (s * S.ℓ)) _ ?_).trans ?_
  · rintro (i | n)
    · exact Nat.zero_le _
    · exact cost_ite_le (S.cost_readBit_le _) (Nat.zero_le _)
  · have := Program.cost_blockTerm_le shallow S.b_le (v * S.b) (j * S.u + i)
    have := S.three_mul_le s
    rw [cost_rename, Program.blockPoly, cost_sum]
    omega

/-- One equation sums over the `b` bits of a block, and has `O(ℓ)` nodes on a path. -/
theorem cost_equation_le (v j p : ℕ) : (S.equation step v j p).cost s ≤ S.b + 11 * (s * S.ℓ) := by
  have := S.three_mul_le s
  have divide (q) : (S.divide (v - S.K) p q : Expr Guess (Leaf ι ⊕ Unknown)).cost s ≤ s * S.ℓ + s :=
    cost_sumRange_le S.two_u_le fun _ _ => le_rfl
  exact cost_ite_le (Nat.zero_le _) <| (cost_sumRange_le S.two_u_le fun q _ =>
    cost_mul_le (c := s + (s * S.ℓ + (s + (S.b + 8 * (s * S.ℓ))))) ((divide q).trans (by omega)) <| cost_add_le (Nat.zero_le _) <|
      cost_sumRange_le S.u_le fun _ _ => cost_mul_le (Nat.zero_le _) (S.cost_result_le shallow ..)).trans (by omega)

/-- A path passes through one equation in each of the `g` phases. -/
theorem cost_solve_le {g v : ℕ} (le : v ≤ g * S.K) (a : Leaf ι ⊕ Unknown) :
    (S.solve step v a).cost s ≤ g * (S.b + 11 * (s * S.ℓ)) := by
  induction g generalizing v a <;> rcases a with _ | ⟨⟨v'⟩, ⟨j⟩, ⟨q⟩⟩ <;> rw [solve]
  case zero.inl | succ.inl => exact Nat.zero_le _
  case zero.inr => rw [ite_eq_right (by omega)]; exact Nat.zero_le _
  case succ.inr g ih =>
    simp only [Nat.add_one_mul g] at le ⊢
    split_ifs with earlier
    · exact (cost_subst_le _ (ih (by omega))).trans (by have := S.cost_equation_le shallow v' j q; omega)
    · exact Nat.zero_le _

/-- **The three parts of the depth**: the scalars, the first contents of the registers, and the phases. -/
theorem cost_total_le (n : ℕ) :
    (S.total step n).cost s ≤ S.h * (2 * S.u) + S.K * (S.W * (2 * S.u)) + (S.H + 2) * (S.b + 11 * (s * S.ℓ)) := by
  have := S.three_mul_le s
  have nonzero : (S.nonzero : Expr Guess (Leaf ι)).cost s ≤ s * S.ℓ + (s + (s * S.ℓ + s)) :=
    cost_prodRange_le S.blocks_le fun _ _ => cost_add_le (Nat.zero_le _) (cost_prodRange_le S.two_u_le fun _ _ => le_rfl)
  have tested : (S.tested n : Expr Guess (Leaf ι ⊕ Unknown)).cost s ≤ s + 4 * (s * S.ℓ) :=
    cost_mul_le (S.cost_readBit_le n) <| (cost_prodRange_le S.K_le fun _ _ => cost_prodRange_le S.W_le fun _ _ =>
      cost_prodRange_le (c := s) S.two_u_le fun _ _ => by exact le_rfl).trans (by omega)
  have := (S.tested n).cost_subst_le fun a => S.cost_solve_le shallow (g := S.H + 1) (v := S.h + S.K) (Nat.succ_mul ..).ge a
  rw [total, cost_sum, cost_mul, cost_sum, Nat.succ_mul (S.H + 1)]
  omega

end Shape

end SizeDepth
