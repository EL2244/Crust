import LpnToLwe.Basic.Noise

/-!
# The sizes in the reduction

The arithmetic of Proposition 10.2, kept apart from its argument. For a reader of size `Γ` and an LPN secret of `k`
bits, the factor `K ≥ Γ² k⁶` pays for everything that is done for one symbol of the keys.
-/

noncomputable section
namespace LpnToLwe

/-- What has to fit within the bounds of Proposition 10.2. The circuit has the given numbers of input wires, gates and
active gates. Each gate has an instance of length `L`, and each of the `d b` bits of a key is encrypted `t` times. -/
structure Counts (K N d b L t inputs gates active : ℕ) : Prop where
  samples : inputs * (d * b) * t ≤ N
  columns : inputs + gates * (1 + L) ≤ K * d * 2 ^ b * L
  nonzero : inputs + 2 * active ≤ K * d
  hybrids : 2 * inputs + inputs * (d * b) + 2 * (gates * L) + 1 ≤ N
  large : 20 ≤ N

namespace Counts
variable {K N d b L t inputs gates active Γ k n : ℕ}

/-- The counts for the decryption, which has `n` rounds. -/
theorem of_rounds (hk : 100 ≤ k) (lower : k ≤ t) (upper : t ≤ 2 * k) (hd : 1 ≤ d) (hb : b ≤ k) (hL : 1 ≤ L)
    (inputs_pos : 0 < inputs) (inputs_le : inputs ≤ Γ) (hn : n ≤ Γ * d * (4 * k ^ 5))
    (gates_le : gates ≤ n * (8 * 2 ^ b * Γ)) (hK : Γ ^ 2 * k ^ 6 ≤ K) (hN : K * d * 2 ^ b * L ≤ N) :
    Counts K N d b L t inputs gates (n * Γ) := by
  -- Every count is a small multiple of `U` or of `V`.
  obtain ⟨U, hU⟩ : ∃ U, U = Γ ^ 2 * d * k ^ 5 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = U * (2 ^ b * L) := ⟨_, rfl⟩
  have U_le : 100 * U ≤ K * d :=
    (Nat.mul_le_mul_right U hk).trans (le_of_eq_of_le (by rw [hU]; ring) (Nat.mul_le_mul_right d hK))
  have V_le : 100 * V ≤ K * d * 2 ^ b * L := by rw [hV, ← mul_assoc, mul_assoc (K * d)]; gcongr ?_ * _
  have UV : U ≤ V := hV ▸ Nat.le_mul_of_pos_right U (by positivity)
  have room : inputs * (d * k) * (2 * k) ≤ U :=
    calc _ = inputs * d * (2 * k ^ 2) := by ring
      _ ≤ Γ ^ 2 * d * (k ^ 3 * k ^ 2) := by
        gcongr
        exacts [inputs_le.trans (Nat.le_self_pow (by simp) Γ), le_trans (by omega) (Nat.le_self_pow (by simp) k)]
      _ = U := by rw [hU]; ring
  have samples : inputs * (d * b) * t ≤ U := le_trans (by gcongr) room
  have bits : inputs * (d * b) ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans samples
  have wires : inputs ≤ U := by
    rw [mul_assoc] at room
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans room
  have long : gates * L ≤ 32 * V :=
    (Nat.mul_le_mul_right L (gates_le.trans (Nat.mul_le_mul_right _ hn))).trans_eq (by rw [hV, hU]; ring)
  have own : gates * (1 + L) ≤ gates * L + gates * L := by rw [← mul_add]; gcongr
  have active : n * Γ ≤ 4 * U := (Nat.mul_le_mul_right _ hn).trans_eq (by rw [hU]; ring)
  constructor <;> omega

variable (h : Counts K N d b L t inputs gates active)
include h

/-- The advantages of all steps, if each repetition halves the chance of a wrong decryption. -/
theorem advantage_le {ε : ℝ} (wrong : (1 / 2) ^ t ≤ ε) :
    inputs * (2 * ε + d * b * (1 / 2) ^ t) + 2 * (gates * (L * ε)) + ε ≤ N * ε :=
  calc _ ≤ inputs * (2 * ε + d * b * ε) + 2 * (gates * (L * ε)) + ε := by gcongr
    _ = (2 * inputs + inputs * (d * b) + 2 * (gates * L) + 1 : ℕ) * ε := by push_cast; ring
    _ ≤ N * ε := mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.hybrids) (le_trans (by positivity) wrong)

/-- The weights of the input wires and of the active gates. -/
theorem weight_le {γ : ℕ∞} (hγ : 1 ≤ γ) : inputs + active * (1 + γ) ≤ (K * d : ℕ) * γ :=
  calc _ ≤ inputs * γ + active * (γ + γ) :=
        add_le_add (le_mul_of_one_le_right' hγ) (mul_le_mul' le_rfl (add_le_add hγ le_rfl))
    _ = (inputs + 2 * active : ℕ) * γ := by push_cast; ring
    _ ≤ _ := mul_le_mul' (by exact_mod_cast h.nonzero) le_rfl

end Counts
end LpnToLwe
