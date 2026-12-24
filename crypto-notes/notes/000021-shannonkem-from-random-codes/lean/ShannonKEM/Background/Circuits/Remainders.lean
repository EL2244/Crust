import ShannonKEM.Background.Circuits.BinaryComparison
import ShannonKEM.GeneralForm.Channel
/-! This file proves that the remainder of an `n`-bit number modulo a constant `N`, with
`0 < N ≤ 2 ^ L`, can be computed in binary by a circuit of cost at most `n * (L * 5 + 7)`
(`residue`). It also defines `places`, the list of all elements of `Fin a ⊕ Fin b`. -/
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Counting
variable {X κ : Type} {W : Wires X} {L N a b n : ℕ}
/-- The highest digit of a number tells in which half of its range it lies. -/
theorem top_bit {c : ℕ} (h : c < 2 ^ (L + 1)) : c.testBit L = true ↔ 2 ^ L ≤ c := by
  refine ⟨Nat.ge_two_pow_of_testBit, fun q => ?_⟩
  rw [show c = 2 ^ L + (c - 2 ^ L) by omega, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
/-- Long division by a constant. For each digit, from the highest down, double the remainder, add
the digit, and subtract `N` if it fits. -/
theorem residue (N0 : 0 < N) (hN : N ≤ 2 ^ L) : ∀ (n : ℕ) (z : X → ℕ → Bit), HasV W z → Cost (n * (L * 5 + 7)) W (vec (bnum (L + 1) fun x => toNumber (z x) n % N))
  | 0, _, _ => .done (HasV.vec fun i => .const (bit ((0 % N).testBit i = true)))
  | n + 1, z, hz => by
    let s (x) := (z x 0).val + 2 * (toNumber (fun i => z x (i + 1)) n % N)
    have hs : Num (L + 2) (both W (vec (bnum (L + 1) fun x => toNumber (fun i => z x (i + 1)) n % N))) s := fun ⟨i, q⟩ => by
      cases i with
      | zero => exact cast (congrArg _ (funext fun x => by rcases F01 (z x 0) with e | e <;> simp [bnum, bit, s, e, ZMod.val_one])) (hz 0).old
      | succ i => exact .new ⟨⟨i, by omega⟩, funext fun x => bit_congr (by have := (z x 0).val_lt; rw [Nat.testBit_succ, show s x / 2 = toNumber (fun i => z x (i + 1)) n % N by simp only [s]; omega])⟩
    refine ((residue N0 hN n (fun x i => z x (i + 1)) fun i => hz _).next ((addc (L + 2) (2 ^ (L + 1) - N) s (fun _ => False) _ hs (.const _)).next (Cost.vec (n := 3) fun i : Fin (L + 1) =>
      (C1.mux (n := 0) (m := 0) (· = 1) (.new ⟨Fin.last _, rfl⟩) (Has.c1 (.new ⟨i.castSucc, rfl⟩)) (hs i.castSucc).old.c1).congr fun x => ?_))).le (by rw [Nat.card_fin, Nat.succ_mul n]; omega)
    have := (z x 0).val_lt
    have := Nat.mod_lt (toNumber (fun i => z x (i + 1)) n) N0
    have e : toNumber (z x) (n + 1) % N = s x % N := by rw [toNumber_succ, ← Nat.add_mod_mod _ _ N, ← Nat.mul_mod_mod, Nat.add_mod_mod]
    have l : s x < 2 * N := by simp only [s]; omega
    simp only [bnum, bit_one, e, ite_false, Nat.add_zero, Fin.val_last, Fin.val_castSucc]
    generalize s x = y at *
    simp only [top_bit (show y + (2 ^ (L + 1) - N) < 2 ^ (L + 1 + 1) by omega)]
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), show y + (2 ^ (L + 1) - N) = 2 ^ (L + 1) + (y - N) by omega, Nat.testBit_two_pow_add_gt i.2]
    · rw [Nat.mod_eq_of_lt (by omega)]
/-- The positions of a secret vector, in the order in which the sampler ranks them. -/
def places (a b : ℕ) : List (Fin a ⊕ Fin b) := (List.finRange a).map inl ++ (List.finRange b).map inr
end ShannonKEM.Gates
