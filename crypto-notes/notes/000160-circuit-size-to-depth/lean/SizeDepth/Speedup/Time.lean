import SizeDepth.Alternating.Game
import Shared.Complexity.Timed.Powers
import Shared.Complexity.Math.Roots
import Shared.LinearAlgebra.Logb

/-! The running time of the game, and the estimates that both speedup theorems use. -/

noncomputable section

namespace SizeDepth

open Complexity

variable {Ω : Type} {e : Ω → Tree} {f g : Ω → ℕ}

/-- What uniform formulas decide, an alternating machine decides: it spends a polynomial in the size of the short data on
each node, and constant time on each bit of a sum. -/
theorem Definable.mem_ATIME {P : Ω → Prop} {x : Ω → List Bool} {d : Ω → ℕ}
    (h : Definable e P SumVariable (fun ω => bitAt (x ω)) d g) :
    ∃ a : ℕ, ∀ (L : Lang) (ω : List Bool → Ω) (T : ℕ → ℕ), (∀ y, x (ω y) = y) → (∀ y, P (ω y) ↔ y ∈ L) →
      InTime (fun y => y) (fun y => (e (ω y)).word) (fun y => T y.length) →
      BigO (fun y => y.length + (e (ω y)).size ^ a * (d (ω y) + 1) + g (ω y)) (fun y => T y.length) → L ∈ ATIME T := by
  obtain ⟨F, c, uniform, decides, cost⟩ := h
  obtain ⟨a, game⟩ := uniform.game
  refine ⟨a, fun L ω T input iff data time => game L ω T (fun y => by simpa only [input, iff] using decides (ω y)) data
    ((time.const_mul (c + 1)).mono_left fun y => ?_)⟩
  have := cost (ω y) ((e (ω y)).size ^ a)
  simp only [Nat.add_mul, Nat.mul_add] at this ⊢
  omega

theorem bigO_mul {f' g' : Ω → ℕ} (h : BigO f g) (h' : BigO f' g') (pos : ∀ ω, 0 < g ω) (pos' : ∀ ω, 0 < g' ω) :
    BigO (fun ω => f ω * f' ω) fun ω => g ω * g' ω := by
  obtain ⟨c, le⟩ := h
  obtain ⟨c', le'⟩ := h'
  have absorb {c n : ℕ} (pos : 0 < n) : c * n + c ≤ c * n + c * n := Nat.add_le_add_left (Nat.le_mul_of_pos_right c pos) _
  exact ⟨4 * c * c', fun ω => le_add_right <|
    (Nat.mul_le_mul ((le ω).trans (absorb (pos ω))) ((le' ω).trans (absorb (pos' ω)))).trans_eq (by ring)⟩

theorem bigO_pow (h : BigO f g) (pos : ∀ ω, 0 < g ω) (k : ℕ) : BigO (fun ω => f ω ^ k) fun ω => g ω ^ k := by
  induction k with
  | zero => exact .rfl
  | succ k ih => exact bigO_mul ih h (fun ω => Nat.pow_pos (pos ω)) pos

/-- A polynomial in `log g` is `O(g)`. -/
theorem bigO_of_polylog (h : PBound e f) (short : BigO (fun ω => (e ω).size) fun ω => Nat.log 2 (g ω)) : BigO f g := by
  obtain ⟨k, le⟩ := h
  have growth (l : ℕ) : (l + 1) ^ k ≤ (k + 1) ^ k * 2 ^ l :=
    calc (l + 1) ^ k ≤ ((k + 1) * 2 ^ (l / (k + 1))) ^ k :=
          Nat.pow_le_pow_left ((Nat.lt_mul_div_succ l k.succ_pos).trans_le (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)) k
      _ ≤ (k + 1) ^ k * 2 ^ l := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
          exact Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right Nat.two_pos ((Nat.mul_le_mul_left _ k.le_succ).trans (Nat.div_mul_le_self ..)))
  exact ((bigO_pow ((short.add (.const 1)).mono_right fun _ => Nat.le_succ _) (fun _ => Nat.succ_pos _) k).mono_left le).trans
    ⟨(k + 1) ^ k, fun ω => (growth _).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_add_one ..))⟩

/-! ## The fourth root of the time -/

/-- A number `H` of the order of `t^(1/4)` such that `H⁴` exceeds the running time `c t + c`. -/
def phases (c t : ℕ) : ℕ := (c + 1) * (Nat.nthRoot 4 t + 1)

theorem phases_pos (c t : ℕ) : 0 < phases c t := Nat.mul_pos c.succ_pos (Nat.succ_pos _)

theorem lt_phases_pow (c t : ℕ) : (c + 1) * t + c < phases c t ^ 4 :=
  calc (c + 1) * t + c < (c + 1) * (t + 1) := by rw [Nat.mul_add]; omega
    _ ≤ phases c t ^ 4 :=
      (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.lt_pow_nthRoot_add_one (by omega) t)).trans_eq (Nat.mul_pow ..).symm

theorem time_lt_phases_pow (c t : ℕ) : c * t + c < phases c t ^ 4 :=
  (Nat.add_le_add_right (Nat.mul_le_mul_right t c.le_succ) c).trans_lt (lt_phases_pow c t)

/-- `H³ = O(t^(3/4))`. -/
theorem bigO_phases_cube (c : ℕ) {t : Ω → ℕ} {F : Ω → ℝ} (pos : ∀ ω, 0 < t ω) (le : ∀ ω, f ω ≤ F ω) :
    BigO (fun ω => phases c (t ω) ^ 3 * f ω) fun ω => ⌈(t ω : ℝ) ^ (3 / 4 : ℝ) * F ω⌉₊ := by
  refine ⟨((c + 1) * 2) ^ 3, fun ω => le_add_right ?_⟩
  have one : 1 ≤ Nat.nthRoot 4 (t ω) := (Nat.le_nthRoot_iff (by omega)).2 (pos ω)
  have fourth := Nat.pow_nthRoot_le (n := 4) (a := t ω) (by omega)
  simp only [phases]
  generalize Nat.nthRoot 4 (t ω) = r at *
  have cube : (r : ℝ) ^ 3 ≤ (t ω : ℝ) ^ (3 / 4 : ℝ) :=
    calc (r : ℝ) ^ 3 = ((r : ℝ) ^ 4) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul r.cast_nonneg]
          norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast fourth) (by norm_num)
  have rounded : r ^ 3 * f ω ≤ ⌈(t ω : ℝ) ^ (3 / 4 : ℝ) * F ω⌉₊ := by
    exact_mod_cast (mul_le_mul cube (le ω) (Nat.cast_nonneg _) (by positivity)).trans (Nat.le_ceil _)
  calc ((c + 1) * (r + 1)) ^ 3 * f ω ≤ ((c + 1) * (2 * r)) ^ 3 * f ω := by gcongr; omega
    _ = ((c + 1) * 2) ^ 3 * (r ^ 3 * f ω) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rounded

end SizeDepth
