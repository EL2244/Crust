import CipherToDecoding.Cycle.Defs
import CipherToDecoding.Cycle.Oblivious
import CipherToDecoding.Cycle.Stack

/-!
# Two stacks close the cycle

Steps 1 and 3 of Proposition 11.1. The seed has `J + 1` pieces, each indexed by `B`. Sweep `p` takes the matrices off
its stack one at a time. Taking off a matrix reveals its piece of the seed, and the sweep uses this moment to put the
right matrix for that piece on the stack of sweep `p + 1`, which therefore has the pieces in the opposite order. Each
sweep also makes one step of a program. If the program ends by computing the stack of sweep 0, the cycle closes.
-/

namespace CipherToDecoding.Sweeps
open Complexity Fintype Kronecker Matrix

section General
variable {I I' K K' : Type} [Fintype I] [Fintype K]

/-- The tensor product of two vectors. -/
def tensor (u : I → F2) (v : K → F2) : I × K → F2 := fun p => u p.1 * v p.2

theorem weight_tensor_le {u : I → F2} {v : K → F2} {a b : ℕ} (hu : hammingNorm u ≤ a) (hv : hammingNorm v ≤ b) :
    hammingNorm (tensor u v) ≤ a * b := Weight.tensor_le (a := u) (b := fun _ => v) hu fun _ => hv

theorem tensor_vecMul (u : I → F2) (v : K → F2) (M : Matrix I I' F2) (N : Matrix K K' F2) :
    tensor u v ᵥ* (M ⊗ₖ N) = tensor (u ᵥ* M) (v ᵥ* N) := by
  funext r
  simp only [tensor, vecMul, dotProduct, kroneckerMap_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem vecMul_map_rows {φ : (K → F2) → K' → F2} (additive : ∀ u v, φ (u + v) = φ u + φ v) (u : I → F2)
    (M : Matrix I K F2) : u ᵥ* (.of fun i => φ (M i)) = φ (u ᵥ* M) := by
  obtain ⟨N, e⟩ := exists_matrix_of_additive additive
  simp only [e, ← vecMul_transpose]
  exact (vecMul_vecMul u M Nᵀ).symm

theorem telescope (f : ℕ → I' → F2) (n : ℕ) : ∑ i : Fin n, (f (i + 1) + f i) = f n + f 0 := by
  simpa only [ZModModule.sub_eq_add, Finset.sum_range] using Finset.sum_range_sub f n

end General

variable {B F A Text : Type} [Fintype F] [DecidableEq F] [Inhabited F] [Fintype A] [DecidableEq A] [Bits Text] {J ℓ : ℕ}

/-- There is a masking key for each sweep, each height in its stack, each value of the piece there, and each feature. -/
abbrev Key (ℓ J : ℕ) (B F : Type) : Type := Fin (ℓ + 1) × Fin (J + 1) × (B → F2) × F

/-- The piece that lies at the height `h` in the stack of sweep `p`. -/
def piece (p : ℕ) (h : Fin (J + 1)) : Fin (J + 1) := if p % 2 = 0 then h else h.rev

theorem piece_piece (p : ℕ) (h : Fin (J + 1)) : piece p (piece p h) = h := by
  unfold piece
  split_ifs <;> simp

theorem piece_succ (p : ℕ) (h : Fin (J + 1)) : piece (p + 1) h.rev = piece p h := by
  unfold piece
  split_ifs <;> first | omega | simp

variable (O : Oblivious (Fin (J + 1) × B) Text A F) (Φ : Matrix (Key ℓ J B F) F F2) (x : Fin (J + 1) × B → F2)
  (text : Text)

/-! ## The matrices -/

/-- The matrix `Φ_τ(v)`. After the last sweep it is the identity. -/
def masks (p : ℕ) (h : Fin (J + 1)) (v : B → F2) : Matrix F F F2 :=
  if hp : p < ℓ + 1 then .of fun a => Φ (⟨p, hp⟩, h, v, a) else 1

/-- On seeing the piece `v`, put its matrix on the new stack, and make the step of the program if it reads this
piece. -/
def advance (p : ℕ) (h : Fin (J + 1)) (v : B → F2) : Matrix (F × F × A) (F × F × A) F2 :=
  (1 : Matrix F F F2) ⊗ₖ (masks Φ (p + 1) h.rev v ⊗ₖ
    (if h = piece p (O.position p).1 then O.step p (v (O.position p).2) text else (1 : Matrix A A F2)))

/-- At the bottom of the stack, exchange the two stacks. After the last sweep, start again from the program's output. -/
def turn (ℓ p h : ℕ) (Y : F × F × A → F2) : F × F × A → F2 :=
  if h ≠ 0 then Y
  else if p < ℓ then fun r => Y (r.2.1, r.1, r.2.2)
  else tensor ((fun a => Y (default, default, a)) ᵥ* O.out) (tensor (Pi.single default 1) (Pi.single O.one 1))

theorem turn_succ (ℓ p h : ℕ) (Y : F × F × A → F2) : turn O ℓ p (h + 1) Y = Y := ite_eq_left h.succ_ne_zero

theorem turn_add (ℓ p h : ℕ) (Y Y' : F × F × A → F2) : turn O ℓ p h (Y + Y') = turn O ℓ p h Y + turn O ℓ p h Y' := by
  unfold turn
  split_ifs
  any_goals rfl
  funext r
  simp only [tensor, vecMul, dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The cycle of `ℓ + 1` sweeps that runs the program `O`. Its linear form reads the constant coordinate of the program
at the last time. -/
abbrev cycle (ℓ : ℕ) : Cycle (Key ℓ J B F) F Text where
  Carried := F × A
  nonempty := ⟨default, O.one⟩
  rank k := k.1
  cancel Φ text := .of fun ((p, h, v, a), q) => turn O ℓ p h (advance O Φ text p h v (a, q))
  one := fun ((p, h, _, a), q) =>
    if p = Fin.last ℓ then if h = 0 then if (a, q) = (default, default, O.one) then 1 else 0 else 0 else 0
  affine := by
    rintro Φ ⟨⟨p, h, v, a⟩, q⟩
    refine (IsAffine.of_additive (turn_add O ℓ p h)).comp (.pi fun r => .const_mul _ (.const_mul _ ?_))
    split_ifs
    exacts [O.affine _ _ _ _, .const _]
  later := by
    rintro Φ Φ' text ⟨⟨p, h, v, a⟩, q⟩ same
    have : masks Φ (p + 1) h.rev v = masks Φ' (p + 1) h.rev v := by
      unfold masks
      split_ifs
      exacts [congrArg Matrix.of (funext fun a => same _ p.val.lt_succ_self), rfl]
    change turn O ℓ p h (advance O Φ text p h v (a, q)) = turn O ℓ p h (advance O Φ' text p h v (a, q))
    rw [advance, advance, this]

/-! ## The solution -/

/-- The value of the piece at the height `h` in sweep `p`. -/
def seen (p : ℕ) (h : Fin (J + 1)) : B → F2 := fun b => x (piece p h, b)

/-- The stack of sweep `p`, up to a given height. -/
def pile (p : ℕ) : ℕ → F → F2 := stack fun h => masks Φ p h (seen x p h)

/-- What sweep `p` carries while its stack has the height `h`: the next stack, and the state of the program. -/
def carried (p h : ℕ) : F × A → F2 :=
  tensor (pile Φ x (p + 1) (J + 1 - h)) (O.run x text (if h ≤ piece p (O.position p).1 then p + 1 else p))

/-- The leftover term `Y_τ`. -/
def leftover (p h : ℕ) : F × F × A → F2 := tensor (pile Φ x p h) (carried O Φ x text p h)

/-- The selection `X_τ`, without its factor for the value of the piece. -/
def selected (p h : ℕ) : F × F × A → F2 := tensor (pile Φ x p h) (carried O Φ x text p (h + 1))

/-- The selected masks leave the term that was prepared one time earlier. -/
theorem selected_masks (p : ℕ) (h : Fin (J + 1)) :
    selected O Φ x text p h ᵥ* (masks Φ p h (seen x p h) ⊗ₖ (1 : Matrix (F × A) (F × A) F2)) =
      leftover O Φ x text p (h + 1) := by
  rw [selected, tensor_vecMul, vecMul_one, leftover, pile, stack_succ]

/-- **Equation (11.1).** What is hidden under the selected masks is the term that the next masks will leave. -/
theorem selected_advance (p : ℕ) (h : Fin (J + 1)) :
    selected O Φ x text p h ᵥ* advance O Φ text p h (seen x p h) = leftover O Φ x text p h := by
  rw [selected, advance, carried, tensor_vecMul, tensor_vecMul, vecMul_one, leftover, carried]
  refine congrArg _ (congrArg₂ tensor ?_ ?_)
  · have same : seen x (p + 1) h.rev = seen x p h := by unfold seen; rw [piece_succ]
    rw [show J + 1 - h.val = h.rev.val + 1 by rw [Fin.val_rev]; omega, pile, stack_succ, same, Fin.val_rev]
  · by_cases due : h = piece p (O.position p).1
    · rw [ite_eq_left due, ite_eq_right (by omega), ite_eq_left (by omega), seen, due, piece_piece]
      rfl
    · have := Fin.val_ne_of_ne due
      rw [ite_eq_right due, vecMul_one]
      exact congrArg _ (if_congr (by omega) rfl rfl)

theorem pile_last (h : ℕ) : pile Φ x (ℓ + 1) h = Pi.single default 1 := by
  simp only [pile, masks, lt_irrefl, dite_false, stack_one]

/-- The end of a sweep is the start of the next, and the first sweep follows the last. -/
theorem turn_leftover (output : O.run x text (ℓ + 1) ᵥ* O.out = pile Φ x 0 (J + 1)) {p : ℕ} (hp : p < ℓ + 1) :
    turn O ℓ p 0 (leftover O Φ x text p 0) = leftover O Φ x text ((p + 1) % (ℓ + 1)) (J + 1) := by
  have top (p) : leftover O Φ x text p (J + 1) =
      tensor (pile Φ x p (J + 1)) (tensor (Pi.single default 1) (O.run x text p)) := by
    rw [leftover, carried, Nat.sub_self, ite_eq_right (by omega)]
    rfl
  have bottom : leftover O Φ x text p 0 =
      tensor (Pi.single default 1) (tensor (pile Φ x (p + 1) (J + 1)) (O.run x text (p + 1))) := by
    rw [leftover, carried, ite_eq_left (Nat.zero_le _)]
    rfl
  rw [top, bottom, turn, ite_eq_right (by omega)]
  split_ifs with more
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact funext fun _ => mul_left_comm _ _ _
  · obtain rfl : p = ℓ := by omega
    rw [Nat.mod_self, ← output, pile_last]
    simp only [tensor, Pi.single_eq_same, one_mul]
    rfl

end CipherToDecoding.Sweeps
