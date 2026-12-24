import TriangleKeys.Cost.Formula

/-! # Numbers of gates and steps, up to logarithmic factors -/

namespace TriangleKeys.Models
open Filter Shared

/-- A count that is `Õ(n ^ a)`. -/
def Grows (a : ℝ) (N : ℕ → ℕ) : Prop := SoftO a (N ·)

namespace Grows
variable {a b : ℝ} {M N : ℕ → ℕ}

theorem of_param (h : Param N a) : Grows a N := h.growth

theorem floor {T : ℕ → ℝ} (h : SoftO a T) : Grows a fun n => ⌊T n⌋₊ :=
  h.imp fun c h => h.mono fun n le => (Nat.cast_le.2 (Nat.floor_le_floor le)).trans
    (Nat.floor_le (mul_nonneg (by positivity) (pow_nonneg (Real.log_natCast_nonneg n) c)))

theorem mono (h : Grows a N) (le : a ≤ b) : Grows b N := SoftO.mono h le

theorem of_le (h : Grows a N) (le : ∀ n, M n ≤ N n) : Grows a M := SoftO.of_le h fun n => Nat.cast_le.2 (le n)

theorem const (c : ℕ) (nonneg : 0 ≤ a) : Grows a fun _ => c := (SoftO.const c).mono nonneg

theorem add (hM : Grows a M) (hN : Grows a N) : Grows a fun n => M n + N n :=
  (SoftO.add hM hN).of_le fun _ => (Nat.cast_add ..).le

theorem mul (hM : Grows a M) (hN : Grows b N) : Grows (a + b) fun n => M n * N n :=
  (SoftO.mul hM hN fun _ => Nat.cast_nonneg _).of_le fun _ => (Nat.cast_mul ..).le

theorem mul_polylog (hM : Grows a M) (hN : PolylogBounded N) : Grows a fun n => M n * N n :=
  (hM.mul (SoftO.of_polylog hN)).mono (add_zero a).le

theorem comp (hM : Grows b M) (hN : Param N a) (grows : Tendsto N atTop atTop) (nonneg : 0 ≤ b) :
    Grows (a * b) fun n => M (N n) :=
  SoftO.comp (T := (M ·)) hM hN.growth grows nonneg

end Grows
end TriangleKeys.Models
