import ConstantDepthEncryption.SparseKeys.Basic
import ConstantDepthEncryption.SparseKeys.PlantedSum
import ConstantDepthEncryption.Statements.SparseKeys

/-!
# The scheme with one secret column in each block is secure (Theorems 12.6 and 12.2)

A shallow circuit cannot tell what the planted symbols sum to. Applied first to the columns, this allows us to replace the public
key by a uniform matrix. Applied next to the rows, it shows that Bob's sum looks uniform.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Filter Matrix

section
variable {w inputs s m d D t : ℕ} {P : Type} [Fintype P] [Nonempty P] [DecidableEq P] {B : GateSet} {ε : ℝ}

/-- The vector that has the bit `b` in all of the first block, and is zero elsewhere. -/
def firstBlock (b : Bool) : Fin w × P → F2 := fun i => if b ∧ i.1.val = 0 then 1 else 0

/-- A matrix drawn from the law `keys`, together with an encryption of `b` under that matrix. -/
def blockView (keys : Law (Matrix (Fin w × P) (Fin w × P) F2)) (b : Bool) :=
  (unif (Fin w → P)).bind fun ρ => keys.map fun A => (A, regularVector ρ ᵥ* A + firstBlock b)

/-- The columns of the public key are a string in which the sum 0 is planted. -/
theorem block_publicKey : (blockScheme w P).gen.map Prod.fst = (planted (Fin w) P 0).map ofColumns := by
  have keys : law (fun z : _ × _ => (ofColumns z.1, z.2)) = unif (Matrix (Fin w × P) (Fin w × P) F2 × (Fin w → P)) :=
    (law_comp_fst (fun _ => law_ofColumns) fun z => z).trans law_id
  have sum (z : (Fin w × P → Fin w × P → F2) × (Fin w → P)) : ofColumns z.1 *ᵥ regularVector z.2 = plantedSum z :=
    funext fun row => by rw [mulVec_regularVector, plantedSum, Finset.sum_apply]; rfl
  simp only [blockScheme, ← keys, law, Law.cond_map, sum]
  rfl

/-- We may draw Bob's rows before the key. -/
theorem block_view_eq (b : Bool) : (blockScheme w P).view (fun _ => b) = blockView ((planted (Fin w) P 0).map ofColumns) b := by
  rw [← block_publicKey]
  exact Law.bind_comm (blockScheme w P).gen (unif (Fin w → P)) fun keys ρ =>
    .pure (keys.1, regularVector ρ ᵥ* keys.1 + firstBlock b)

section
variable (hides : HidesSum (Fin w) P (Fin w × P → F2) B inputs s d ε)
  (size : len (Matrix (Fin w × P) (Fin w × P) F2 × (Fin w × P → F2)) ≤ inputs)
include hides size

/-- **Replacing the key by a uniform matrix.** Once Bob's rows are fixed, each bit that Eve sees is a test of one column. -/
theorem block_key_looks_uniform (b : Bool) :
    LookAlike B s d ε (blockView ((planted (Fin w) P 0).map ofColumns) b) (blockView (unif _) b) := by
  rw [← law_ofColumns]
  refine .bind _ fun ρ _ => hides (φ := fun X => (ofColumns X, regularVector ρ ᵥ* ofColumns X + firstBlock b)) ?_ size 0
  rintro (⟨row, column, _⟩ | ⟨column, _⟩)
  · exact ⟨column, fun _ _ eq => congrFun (eq _ rfl) row⟩
  · exact ⟨column, fun _ _ eq => congrArg (regularVector ρ ⬝ᵥ · + firstBlock b column) (eq _ rfl)⟩

/-- **Security for a uniform matrix.** Now the rows are the symbols, and Bob's sum is their planted sum. -/
theorem block_ciphertext_looks_uniform [NeZero w] (b : Bool) :
    LookAlike B s d ε (blockView (unif (Matrix (Fin w × P) (Fin w × P) F2)) b) (unif _) := by
  let seen (X : Fin w × P → Fin w × P → F2) (sum : Fin w × P → F2) := (Matrix.of X, sum + firstBlock b)
  have sum (X : Fin w × P → Fin w × P → F2) (ρ : Fin w → P) : regularVector ρ ᵥ* Matrix.of X = plantedSum (X, ρ) :=
    funext fun column => by rw [regularVector_vecMul, plantedSum, Finset.sum_apply]; rfl
  have real : blockView (unif _) b = law fun z => seen z.1 (plantedSum z) := by
    rw [law_prod', blockView, ← law_bijective Matrix.of.bijective]
    simp only [law_map, sum, seen]
  have ideal : (law fun z : _ × _ => seen z.1 z.2) = unif _ :=
    law_bijective (Matrix.of.prodCongr (Equiv.addRight (firstBlock b))).bijective
  rw [real, ← ideal]
  refine hides.sum_looks_uniform (fun δ => ?_) size
  rintro (⟨row, column, _⟩ | ⟨column, _⟩)
  · exact ⟨row, fun _ _ eq => congrFun (eq _ rfl) column⟩
  · exact ⟨column, fun _ _ _ => rfl⟩

/-- Both encryptions look uniform, so they look like each other. -/
theorem block_scheme_secure_of_hidesSum [NeZero w] : Secure (blockScheme w P) B s d (4 * ε) := by
  have uniform (b : Bool) := (block_key_looks_uniform hides size b).trans (block_ciphertext_looks_uniform hides size b)
  rw [Secure, block_view_eq, block_view_eq]
  exact ((uniform true).trans (uniform false).symm).weaken (by linarith)

end

/-- **Theorem 12.6.** Eve guesses a uniform plaintext with a probability of at most `1/2 + 2 ε`. -/
theorem block_scheme_hides_bit (pos : 1 ≤ D) (two : 2 ≤ t) (enough : 2 * t - 1 ≤ w) {eve}
    (circuit : HasCircuit (.fanIn .andOr m) eve s d) :
    ((unif Bool).ex fun b => ((blockScheme w P).view fun _ => b).pr (eve · = b)) ≤
      1 / 2 + 2 * plantedError (Fintype.card P) s m d D t := by
  have : NeZero w := ⟨by omega⟩
  have secure := block_scheme_secure_of_hidesSum (planted_sum_hidden pos two (by rwa [Fintype.card_fin])) le_rfl eve circuit
  simp only [ex_unif_bool, ← Bool.not_eq_true, Law.pr_not]
  linarith [(abs_le.1 secure).2]

end

/-- **Theorem 12.2, security.** -/
theorem block_scheme_secure : Statements.BlockSchemeSecure := by
  intro d c
  have grows : Tendsto (fun t : ℕ => 2 ^ (8 * t)) atTop atTop := by growth
  filter_upwards [grows.eventually (planted_sum_negligible d (c + 5)), grows.eventually_ge_atTop 4, eventually_gt_atTop 0]
    with t hides four pos
  -- With `M = 2 ^ (8 t)` positions, the `2 t` blocks are just enough to hide their sum.
  have : NeZero (2 * t) := ⟨by omega⟩
  have positions : Fintype.card (Str (8 * t)) = 2 ^ (8 * t) := by simp
  have enough : Nat.log 2 (2 ^ (8 * t)) / 4 ≤ Fintype.card (Fin (2 * t)) := by
    rw [Nat.log_pow one_lt_two, Fintype.card_fin]
    omega
  have few : 2 * t ≤ 2 ^ (8 * t) := le_trans (by omega) Nat.lt_two_pow_self.le
  rw [show (2 : ℝ) ^ (8 * t) = (2 ^ (8 * t) : ℕ) by norm_cast]
  generalize 2 ^ (8 * t) = M at hides four positions enough few
  refine (block_scheme_secure_of_hidesSum (hides _ _ _ enough positions) ?_).mono
    (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl ?_
  · -- Eve has at most `M ^ (c + 5)` inputs.
    simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_prod, Fintype.card_fin, positions, mul_one]
    calc _ ≤ M * M * (M * M) + M * M := by gcongr
      _ = M ^ 4 + M ^ 2 := by ring
      _ ≤ M ^ (c + 4) + M ^ (c + 4) := by gcongr <;> omega
      _ ≤ M ^ (c + 4) * M := le_trans (by omega) (Nat.mul_le_mul_left _ four)
  · have four : (4 : ℝ) ≤ M := by exact_mod_cast four
    calc _ ≤ (M * (1 / M ^ (c + 1)) : ℝ) := by gcongr <;> linarith
      _ = _ := by rw [pow_succ]; field_simp

end ConstantDepthEncryption
