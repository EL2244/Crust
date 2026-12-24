import SizeDepth.Identity.Packing
import SizeDepth.Formula.Rules

/-! The parameters of the formula, and how tuples are laid out in its summation variables. -/

noncomputable section

namespace SizeDepth

open Complexity

/-- The bits of a program are cut into `H` phases of `K` blocks of `W` words of `u` bits. Every index has at most `ℓ` bits. -/
structure Shape where
  (H K W u ℓ : ℕ)
  pos : 0 < H ∧ 0 < K ∧ 0 < W ∧ 0 < u
  three_le : 3 ≤ ℓ
  blocks_le : H * K ≤ 2 ^ ℓ
  register_le : W * (2 * u) ≤ 2 ^ ℓ

namespace Shape

variable (S : Shape)

/-- The number of blocks. -/
abbrev h : ℕ := S.H * S.K
/-- The number of bits in a block. -/
abbrev b : ℕ := S.W * S.u

instance : NeZero S.K := ⟨S.pos.2.1.ne'⟩
instance : NeZero S.W := ⟨S.pos.2.2.1.ne'⟩
instance : NeZero S.u := ⟨S.pos.2.2.2.ne'⟩

theorem K_le : S.K ≤ 2 ^ S.ℓ := (Nat.le_mul_of_pos_left _ S.pos.1).trans S.blocks_le
theorem W_le : S.W ≤ 2 ^ S.ℓ := (Nat.le_mul_of_pos_right _ (NeZero.pos _)).trans S.register_le
theorem two_u_le : 2 * S.u ≤ 2 ^ S.ℓ := (Nat.le_mul_of_pos_left _ (NeZero.pos _)).trans S.register_le
theorem u_le : S.u ≤ 2 ^ S.ℓ := le_trans (by omega) S.two_u_le
theorem b_le : S.b ≤ 2 ^ S.ℓ := (Nat.mul_le_mul_left _ (by omega)).trans S.register_le
theorem three_mul_le (s : ℕ) : s * 3 ≤ s * S.ℓ := Nat.mul_le_mul_left s S.three_le

/-- The block, the word and the place in the word of the bit number `n`. -/
def position (n : ℕ) : ℕ × Fin S.W × Fin S.u := (n / S.b, .ofNat _ (n / S.u), .ofNat _ n)

/-- The number of the bit at a position. -/
def number (a : ℕ × Fin S.W × Fin S.u) : ℕ := a.1 * S.b + (a.2.1 * S.u + a.2.2)

theorem number_position (n : ℕ) : S.number (S.position n) = n := by
  have : n / S.u % S.W * S.u + n % S.u = n % S.b := by rw [b, mul_comm S.W, Nat.mod_mul]; ring
  exact (congrArg _ this).trans (Nat.div_add_mod' n S.b)

theorem div_lt {n v : ℕ} (lt : n < v * S.b) : n / S.b < v := Nat.div_lt_of_lt_mul (mul_comm v _ ▸ lt)

end Shape

/-- If an element is written with `k` bits, then `m` elements are written one after the other with `m * k` bits. -/
def concat {α : Type} {k : ℕ} (code : α ≃ (Fin k → Bool)) (m : ℕ) : (Fin m → α) ≃ (Fin (m * k) → Bool) :=
  (Equiv.piCongrRight fun _ => code).trans <| (Equiv.curry _ _ _).symm.trans (finProdFinEquiv.arrowCongr (.refl _))

theorem getD_concat {α : Type} {k m : ℕ} (code : α ≃ (Fin k → Bool)) (c : Fin m → α) (v : Fin m) {l : ℕ} (lt : l < k) :
    (List.ofFn (concat code m c)).getD (v * k + l) false = (List.ofFn (code (c v))).getD l false := by
  have get {n} (y : Fin n → Bool) (i : Fin n) : (List.ofFn y).getD i false = y i := by simp
  have index : v * k + l = (finProdFinEquiv (v, (⟨l, lt⟩ : Fin k))).val := by simp [finProdFinEquiv]; ring
  rw [index, get, get _ ⟨l, lt⟩]
  exact congrArg (fun p : Fin m × Fin k => code (c p.1) p.2) (Equiv.symm_apply_apply ..)

/-- A field element as a string of bits. -/
def Packing.bits {u : ℕ} [NeZero u] (P : Packing u) : P.F ≃ (Fin (2 * u) → Bool) :=
  P.β.equivFun.toEquiv.trans (.piCongrRight fun _ =>
    ⟨fun c => decide (c = 1), ofBit, ofBit_decide_eq_one, by simp [Function.RightInverse, Function.LeftInverse]⟩)

theorem Packing.ofBit_bits {u : ℕ} [NeZero u] (P : Packing u) (z : P.F) (q : Fin (2 * u)) :
    ofBit ((List.ofFn (P.bits z)).getD q false) = P.bit q z := by
  rw [show (List.ofFn (P.bits z)).getD q false = P.bits z q by simp]
  exact ofBit_decide_eq_one _

end SizeDepth
