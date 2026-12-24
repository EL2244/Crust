import EkexMemory.Numbers.Uses
import EkexMemory.Pass.Refutation
import EkexMemory.Statements
import EKEX.Masks

/-! # What one use of the assumption gives

All bounds are stated for observers of size 2²⁸³, and are proportional to the size. -/

noncomputable section
namespace EkexMemory.Numbers
open EKEX Geometry
set_option exponentiation.threshold 500

/-- The assumption holds, and an observer of size `T` with `k` preparations has at most `scale` times 2²⁸³ gates. -/
structure Room (G : GateSet) (scale T : ℝ) (k : ℕ) : Prop where
  hard : Assumption G
  large : 2 ^ 135 ≤ T
  fits : T + k * overhead ≤ scale * 2 ^ 283

variable {G : GateSet} {scale T : ℝ} {k : ℕ}

theorem Room.next (room : Room G scale T (k + 1)) : Room G scale (T + overhead) k :=
  ⟨room.hard, room.large.trans (le_add_of_nonneg_right Masks.overhead_nonneg), le_of_eq_of_le (by push_cast; ring) room.fits⟩

theorem Room.le (room : Room G scale T k) : T ≤ scale * 2 ^ 283 :=
  (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg Masks.overhead_nonneg)).trans room.fits

theorem Room.pos (room : Room G scale T k) : 0 < scale := by linarith only [room.le, room.large]

/-- Reads rational inequalities as real ones. -/
scoped macro "to_real " h:ident : tactic =>
  `(tactic| (simp only [← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)] at $h:ident; push_cast at $h:ident))

/-- The inverter has `u` coordinates to find, and the gap `y` is enough for it. -/
def Use.Affords (i : Use) (u : ℕ) (y : ℚ) : Prop := i.u = u ∧ (2 ^ 283 : ℕ) ≤ y * i.pass.size

instance (i : Use) (u : ℕ) (y : ℚ) : Decidable (i.Affords u y) := inferInstanceAs (Decidable (_ ∧ _))

theorem Use.β_large (i : Use) : (1 / 2 ^ 100 : ℝ) ≤ i.β := by
  have valid := i.valid.2.2.1
  to_real valid
  linarith only [valid]

theorem Use.Affords.refutes {i : Use} {u : ℕ} {y : ℚ} (affords : i.Affords u y) (room : Room G scale T k) :
    (observers G).Refutes 53 T i.n i.H u i.β (y * scale) := by
  obtain ⟨rfl, enough⟩ := affords
  to_real enough
  have pos : (0 : ℝ) < i.pass.size := (Nat.cast_nonneg _).lt_of_ne fun zero => by rw [← zero] at enough; linarith only [enough]
  have le : T / i.pass.size ≤ y * scale := by
    rw [div_le_iff₀ pos]; linarith only [room.le, mul_le_mul_of_nonneg_right enough room.pos.le]
  have nonneg : 0 ≤ T / i.pass.size := div_nonneg (by linarith only [room.large]) pos.le
  exact fun I _ A f o o' hI hA d ho ho' ne g s z steady =>
    Pass.refutes i.valid.2.2.2 (room.hard _ _ _ i.valid.1) room.large I A f o o' hI hA d ho ho' ne g s z
      { steady with mean := (pow_le_pow_left₀ nonneg le 2).trans steady.mean }

/-- A sufficient condition for `Decays` that takes few steps to check. -/
def DecaysFast (c H d b : ℕ) : Prop := d + d / 53 ≤ c ∧
  2 ^ (b + 1) * 53 ^ (d + d / 53 + 2) * c ^ c * (d / 53).factorial ≤ 53 ^ H * (d ^ d * (c - d) ^ (c - d)) * (d + d / 53).descFactorial (d / 53)

instance (c H d b : ℕ) : Decidable (DecaysFast c H d b) := inferInstanceAs (Decidable (_ ∧ _))

theorem DecaysFast.decays {c H d b : ℕ} (fast : DecaysFast c H d b) : Decays 53 c H d (d + d / 53) b := by
  obtain ⟨le, main⟩ := fast
  refine ⟨by omega, le, ?_⟩
  generalize d / 53 = e at *
  generalize 2 ^ (b + 1) * 53 ^ (d + e + 2) = K at *
  have term : d ^ d * (c - d) ^ (c - d) * c.choose d ≤ c ^ c := by
    have := add_pow d (c - d) c
    rw [show d + (c - d) = c by omega] at this
    rw [this]
    exact Finset.single_le_sum (f := fun m => d ^ m * (c - d) ^ (c - m) * c.choose m) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← Nat.choose_symm_add] at main
  have ratio : K * c.choose d ≤ 53 ^ H * (d + e).choose d := Nat.le_of_mul_le_mul_right
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right e.factorial (Nat.mul_le_mul_left K term)).trans (main.trans_eq (by ring))))
    (Nat.mul_pos (Nat.mul_pos (Nat.pow_self_pos (n := d)) (Nat.pow_self_pos (n := c - d))) e.factorial_pos)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, mul_left_comm (53 ^ H)]
  exact Nat.mul_le_mul_left _ ratio

end EkexMemory.Numbers
