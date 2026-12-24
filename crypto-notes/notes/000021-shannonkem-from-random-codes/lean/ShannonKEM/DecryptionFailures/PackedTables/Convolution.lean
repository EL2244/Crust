import ShannonKEM.DecryptionFailures.PackedTables.Truncation
/-! This file shows how arithmetic on a number acts on the sequence packed into its digits in base
`2 ^ b`, provided that the bound carried with the result rules out overflow. The main result,
`Has.conv`, says that multiplying the first `n` digits of one packed sequence by another computes
their convolution. The file also treats truncation, repeated convolution, the sequence of ones, and
multiplication by `(1 + 2 ^ b) ^ M`, which applies Pascal's rule `M` times. -/
namespace ShannonKEM.NoiseLaw
open Packed ShannonKEM.Tables.Metrics
variable {b n : ℕ} {u v w : V} {x y : ℕ → ℕ} {k : Packed}
/-- Reducing modulo a power of the base keeps the first `n` digits. -/
theorem dig_mod : ∀ n X i, dig b (X % 2 ^ (b * n)) i = if i < n then dig b X i else 0
  | 0, X, i => by rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, dig_nil]; rfl
  | n + 1, X, i => by
    rw [Nat.mul_succ, Nat.add_comm, Nat.pow_add]
    cases i with
    | zero => rw [dig_zero, Nat.mod_mul_right_mod, ite_eq_left (Nat.succ_pos n)]; rfl
    | succ i => rw [dig_succ, Nat.mod_mul_right_div_self, dig_mod n, dig_succ]; simp only [Nat.add_lt_add_iff_right]
theorem take_x (u : V) (n : ℕ) : (u.take n).x = u.x % 2 ^ n := by rw [V.take, Nat.one_shiftLeft]; exact Nat.and_two_pow_sub_one_eq_mod ..
/-- Truncating a packed table keeps its first `n` entries. -/
theorem Has.take (h : Has b u x) (n : ℕ) : Has b (u.take (b * n)) fun i => if i < n then x i else 0 := fun q i =>
  ⟨by rw [take_x, dig_mod, (h q i).1], by dsimp only; split; exact (h q _).2; exact Nat.zero_le _⟩
/-- The bound on the entries may be raised. -/
theorem Has.mono (h : Has b u x) (e : w.x = u.x) (c : u.c ≤ w.c) : Has b w x := fun q i =>
  have := h (Nat.lt_of_le_of_lt c q) i; ⟨e ▸ this.1, Nat.le_trans this.2 c⟩
/-- The convolution of the first `n` entries of `x` with `y`. -/
noncomputable def cv (x y : ℕ → ℕ) (n i : ℕ) : ℕ := ns (fun j => if i < j then 0 else x j * y (i - j)) n
/-- One multiplication of numbers convolves two tables. -/
theorem Has.conv (h : Has b u x) (h' : Has b v y) (n : ℕ) : Has b (V.conv b n u v) (cv x y n) := fun q => by
  have hu := h (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) q)
  suffices k : ∀ n, Has b ⟨u.x % 2 ^ (b * n) * v.x, n * (u.c * v.c)⟩ (cv x y n) from (k n).mono (congrArg (· * v.x) (take_x ..)) (Nat.le_add_right _ _) q
  intro n
  induction n with
  | zero => exact Has.nil.mono (by simp [Nat.mod_one]) (Nat.zero_le _)
  | succ n ih =>
    refine (ih.add ((h'.mul (x n)).shl n)).mono ?_ ?_
    · show _ = _ + (x n * v.x) <<< (b * n)
      rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul, Nat.add_mul, Nat.shiftLeft_eq, ← (hu n).1, dig, Nat.shiftRight_eq_div_pow, Nat.mul_assoc, Nat.mul_comm (2 ^ (b * n))]
    · show _ + x n * v.c ≤ (n + 1) * _
      rw [Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hu n).2) _
/-- The table `y`, convolved `G` times with the first `n` entries of `x`. -/
noncomputable def rows (x y : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0 => y
  | G + 1 => cv x (rows x y n G) n
/-- Repeated multiplication is repeated convolution. -/
theorem Has.rows (h : Has b u x) (h' : Has b v y) (n : ℕ) : ∀ G, Has b (V.rows b n u v G) (rows x y n G)
  | 0 => h'
  | G + 1 => h.conv (h.rows h' n G) n
/-- The table of `N` ones. -/
def un (N i : ℕ) : ℕ := if i < N then 1 else 0
/-- The packed table `k.one` has a 1 in every digit of the layout. -/
theorem Has.one (hb : 0 < k.b) : Has k.b k.one (un (k.m * (k.l + 1))) := fun _ i => ⟨dig_U hb i, by unfold un; split <;> simp [Packed.one]⟩
/-- The table `x` after `M` uses of Pascal's rule, which adds to each entry the one before it. -/
def bn (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => x
  | M + 1 => fun i => bn x M i + if i < 1 then 0 else bn x M (i - 1)
/-- Multiplying by `(1 + 2 ^ b) ^ M` applies Pascal's rule `M` times. -/
theorem Has.bin {X : ℕ} (h : Has b ⟨X, 1⟩ x) : ∀ M, Has b ⟨(1 + 2 ^ b) ^ M * X, 2 ^ M⟩ (bn x M)
  | 0 => h.mono (Nat.one_mul _) (Nat.le_refl _)
  | M + 1 => ((h.bin M).add ((h.bin M).shl 1)).mono
    (by show _ = _ + _ <<< (b * 1); rw [Nat.shiftLeft_eq, Nat.mul_one, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_add, Nat.mul_one]) (Nat.le_of_eq (Nat.mul_two _).symm)
end ShannonKEM.NoiseLaw
