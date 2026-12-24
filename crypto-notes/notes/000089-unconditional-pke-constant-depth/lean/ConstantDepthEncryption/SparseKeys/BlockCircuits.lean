import ConstantDepthEncryption.SparseKeys.Correctness
import ConstantDepthEncryption.SparseKeys.Formulas

/-!
# The block scheme has depth 3 (Section 12.1)

Every output bit of the three algorithms is the parity of `w + 1` bits, each chosen by an index, and `w` is logarithmic. An OR
guesses the chosen bits, and an AND of clauses checks the guess.

Key generation draws a uniform matrix and corrects the planted column of the first block. The paper draws the planted columns
separately, which brings that one algorithm down to depth 2.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset Matrix

variable {w W : ℕ}

/-- **A parity of bits that are chosen by indices** has depth 3, and the fan-in `W` is exponential only in the number of the bits
and the length of an index. -/
theorem shallow_chosen_parity {X Q : Type} [Bits X] [Bits Q] [Faithful Q] [Fintype Q] (wide : 2 ^ (w + len Q) ≤ W)
    (index : Fin w → X → Q) (entry : Fin w → Q → X → F2) (extra : X → F2) (hindex : ∀ v, ShallowMap W 0 (index v))
    (hentry : ∀ v q, ShallowMap W 0 (entry v q)) (hextra : ShallowMap W 0 extra) :
    ShallowMap W 3 fun x => ∑ v, entry v (index v x) x + extra x := by
  have guesses : 2 ^ w ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans wide
  have literals : len Q < W := (Nat.lt_two_pow_self.trans_le wide).trans_le' (by omega)
  have clauses : w * Fintype.card Q < W :=
    (Nat.mul_lt_mul_of_lt_of_le Nat.lt_two_pow_self card_le_two_pow_len (by positivity)).trans_le (pow_add 2 w _ ▸ wide)
  -- The clauses say that the guess `z` makes the parity odd, and that each chosen bit is as guessed.
  let clause (z : Fin w → F2) : Option (Fin w × Q) → X → Prop
    | none, x => ∑ v, z v + extra x = 1
    | some (v, q), x => index v x = q → z v = entry v q x
  -- A clause is one gate, since it demands or forbids a single value of a few bits.
  have shallow (z : Fin w → F2) : ∀ c, Shallow W 1 (clause z c)
    | none => (hextra.eq_const (by rw [len_F2]; omega) (1 - ∑ v, z v)).congr fun _ => eq_sub_iff_add_eq'.symm
    | some (v, q) => (((hindex v).prodMk (hentry v q)).eq_const (by simpa using literals) (q, z v + 1)).not.congr fun x => by
      simp only [clause, Prod.mk.injEq, not_and, (by decide : ∀ a b : F2, ¬b = a + 1 ↔ a = b)]
  have formula := Shallow.any (by simpa using guesses) fun z => .all (by simpa using clauses) (shallow z)
  refine shallowMap_F2.2 (formula.congr fun x => ⟨fun odd => ?_, fun ⟨z, holds⟩ => ?_⟩)
  · exact ⟨fun v => entry v (index v x) x, fun | none => odd | some (v, _) => congrArg (entry v · x)⟩
  · obtain rfl : z = fun v => entry v (index v x) x := funext fun v => holds (some (v, index v x)) rfl
    exact holds none

/-! ## Key generation without conditioning -/

/-- A square matrix whose rows and columns are divided into `w` blocks of the positions `P`. -/
abbrev BlockMatrix (w : ℕ) (P : Type) : Type := Matrix (Fin w × P) (Fin w × P) F2

variable [NeZero w] {P : Type} [DecidableEq P]

/-- The matrix `A`, with the vector `r` added to the planted column of the first block. -/
def addToPlanted (A : BlockMatrix w P) (π : Fin w → P) (r : Fin w × P → F2) : BlockMatrix w P :=
  .of fun row column => (if column = (0, π 0) then r row else 0) + A row column

theorem addToPlanted_twice (A : BlockMatrix w P) (π : Fin w → P) (r : Fin w × P → F2) :
    addToPlanted (addToPlanted A π r) π r = A := Matrix.ext fun _ _ => LinearBits.add_add_cancel_left _ _

variable [Fintype P]

theorem addToPlanted_mulVec (A : BlockMatrix w P) (π : Fin w → P) (r : Fin w × P → F2) :
    addToPlanted A π r *ᵥ regularVector π = r + A *ᵥ regularVector π := by
  have first (v : Fin w) : (v, π v) = (0, π 0) ↔ v = 0 := by simp +contextual
  ext row
  simp only [Pi.add_apply, mulVec_regularVector, addToPlanted, of_apply, first, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

variable [Nonempty P]

/-- Cancelling the sum of the planted columns of a uniform matrix gives a uniform key. Indeed, a matrix is the same thing as a
key together with the sum that was cancelled. -/
theorem blockScheme_gen_eq_law : (blockScheme w P).gen =
    law fun coins : _ × (Fin w → P) => (addToPlanted coins.1 coins.2 (coins.1 *ᵥ regularVector coins.2), coins.2) := by
  let Coins := BlockMatrix w P × (Fin w → P)
  let Keys := {keys : Coins // keys.1 *ᵥ regularVector keys.2 = 0}
  have : Nonempty Keys := ⟨(0, Classical.arbitrary _), zero_mulVec _⟩
  let split : Coins ≃ Keys × (Fin w × P → F2) :=
    { toFun := fun (A, π) => let sum := A *ᵥ regularVector π
        (⟨(addToPlanted A π sum, π), (addToPlanted_mulVec ..).trans (LinearBits.add_self sum)⟩, sum)
      invFun := fun (⟨(A, π), _⟩, sum) => (addToPlanted A π sum, π)
      left_inv := fun (A, π) => by simp only [addToPlanted_twice]
      right_inv := fun (⟨(A, π), (kernel : A *ᵥ regularVector π = 0)⟩, sum) => by
        simp only [addToPlanted_mulVec, kernel, add_zero, addToPlanted_twice] }
  exact (unif_cond_eq_law _).trans (law_comp (law_fst_of_bijective split.bijective) Subtype.val).symm

/-! ## The three circuits -/

variable [Bits P] [AllStrings P]

/-- An entry of the public key is that of a uniform matrix plus, in one column, the sum of the row's planted entries. The index of
the `v`-th term says where the columns of the blocks 0 and `v` are planted. -/
theorem blockScheme_gen_shallow (wide : 2 ^ (w + len (P × P)) ≤ W) : ShallowLaw W 3 (blockScheme w P).gen := by
  refine ⟨fun z : Unit × BlockMatrix w P × (Fin w → P) => (addToPlanted z.2.1 z.2.2 (z.2.1 *ᵥ regularVector z.2.2), z.2.2),
    .prodMk (.matrix fun row column => ?_) .wiring, fun _ => blockScheme_gen_eq_law⟩
  have matrix : ShallowMap W 0 fun z : Unit × BlockMatrix w P × (Fin w → P) => z.2.1 := .wiring
  refine (shallow_chosen_parity wide (index := fun v z => (z.2.2 0, z.2.2 v))
    (entry := fun v q z => if column = (0, q.1) then z.2.1 row (v, q.2) else 0) _ (fun _ => .wiring) (fun v q => ?_)
    (matrix.entry row column)).congr fun z => by simp [addToPlanted, mulVec_regularVector]
  split_ifs
  exacts [matrix.entry _ _, .wiring]

omit [NeZero w] in
/-- A bit of the ciphertext is the sum of Bob's entries in its column, plus his bit if the column is in the first block. -/
theorem blockScheme_enc_shallow (wide : 2 ^ (w + len P) ≤ W) : ShallowRandom W 3 (Function.uncurry (blockScheme w P).enc) := by
  refine ⟨fun z : (BlockMatrix w P × Bool) × (Fin w → P) =>
    regularVector z.2 ᵥ* z.1.1 + fun i => if z.1.2 ∧ i.1.val = 0 then 1 else 0, .pi fun column => ?_, fun _ => rfl⟩
  have matrix : ShallowMap W 0 fun z : (BlockMatrix w P × Bool) × (Fin w → P) => z.1.1 := .wiring
  refine (shallow_chosen_parity wide (index := fun v z => z.2 v) (entry := fun v p z => z.1.1 (v, p) column)
    (extra := fun z => if column.1.val = 0 then bit () z.1.2 else 0)
    (fun _ => .wiring) (fun v p => matrix.entry (v, p) column) .wiring).congr fun z => ?_
  by_cases first : column.1.val = 0 <;> simp [regularVector_vecMul, first, bit]

omit [NeZero w] in
/-- The plaintext is the sum of the bits of the ciphertext in Alice's columns. -/
theorem blockScheme_dec_shallow (wide : 2 ^ (w + len P) ≤ W) : ShallowMap W 3 (Function.uncurry (blockScheme w P).dec) := by
  have product : ShallowMap W 3 fun z : (Fin w → P) × (Fin w × P → F2) => regularVector z.1 ⬝ᵥ z.2 :=
    (shallow_chosen_parity wide (fun v (z : (Fin w → P) × (Fin w × P → F2)) => z.1 v) (fun v p z => z.2 (v, p)) (fun _ => 0)
      (fun _ => .wiring) (fun _ _ => .wiring) .wiring).congr fun z => by rw [regularVector_dotProduct, add_zero]
  exact (shallowMap_F2.1 product).decide.some

/-! ## The parameters of Theorem 12.2, where `M = 2 ^ (8 t)` -/

private theorem two_pow_le_cube {t k : ℕ} (le : k ≤ 24 * t) : 2 ^ k ≤ (2 ^ (8 * t)) ^ 3 :=
  pow_mul 2 (8 * t) 3 ▸ Nat.pow_le_pow_right two_pos (by omega)

/-- The public key has fewer than `M³` bits. -/
theorem blockFamily_key_length (t : ℕ) : len (Matrix (Coordinate t) (Coordinate t) F2) < (2 ^ (8 * t)) ^ 3 := by
  have side : 2 * t * 2 ^ (8 * t) < 2 ^ (2 * t + 8 * t) :=
    pow_add 2 _ _ ▸ Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  simpa using (Nat.mul_lt_mul'' side side).trans_le ((pow_add ..).ge.trans (two_pow_le_cube (t := t) (by omega)))

/-- **Theorem 12.2, the users.** The fan-in is `M³`, and no key or ciphertext is longer than that. -/
theorem block_scheme_works : Statements.BlockSchemeWorks := by
  refine ⟨20, fun t pos => ?_⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have pk := (blockFamily_key_length t).le
  have ct : len (Coordinate t → F2) ≤ (2 ^ (8 * t)) ^ 3 := pk.trans' (by simpa using Nat.le_mul_self _)
  have sk : len (Fin (2 * t) → Str (8 * t)) ≤ (2 ^ (8 * t)) ^ 3 :=
    ct.trans' (by simpa using Nat.mul_le_mul_left (2 * t) (8 * t).lt_two_pow_self.le)
  refine ⟨blockScheme_correct, .of_formulas (b := 3) (d := 3) ?_ ?_ ?_ (Nat.le_self_pow (by omega) 2) pk sk ct,
    blockFamily_key_length t⟩
  · exact blockScheme_gen_shallow (two_pow_le_cube (by simp; omega))
  · exact blockScheme_enc_shallow (two_pow_le_cube (by simp; omega))
  · exact blockScheme_dec_shallow (two_pow_le_cube (by simp; omega))

end ConstantDepthEncryption
