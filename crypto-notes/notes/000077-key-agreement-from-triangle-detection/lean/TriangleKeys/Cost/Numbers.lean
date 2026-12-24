import TriangleKeys.Cost.Growth
import Shared.Complexity.PolyTime.Binary.Nat

/-!
# Numbers that depend on the size

The dimensions of all tables are functions of `n`. The classes here record that they are easy to compute and how fast they grow,
and instance search does the bookkeeping.
-/

noncomputable section
namespace TriangleKeys
open Complexity Filter Shared

/-- `N n` is `Õ(n ^ a)`, and is computed from `n` in time `Õ(1)`. -/
class Param (N : ℕ → ℕ) (a : outParam ℝ) : Prop where
  time : BTime enc fun n : Binary ℕ => N n.val
  nonneg : 0 ≤ a
  growth : SoftO a (N ·)

/-- There are `Õ(n ^ a)` strings of `ℓ n` bits. -/
class Width (ℓ : ℕ → ℕ) (a : outParam ℝ) : Prop where
  count : Param (fun n => 2 ^ ℓ n) a

variable {M N ℓ ℓ' : ℕ → ℕ} {a b : ℝ}

namespace Param

theorem mono (h : Param N a) (le : a ≤ b) : Param N b := ⟨h.time, h.nonneg.trans le, h.growth.mono le⟩

theorem congr (h : Param N a) (eq : ∀ n, M n = N n) : Param M a := funext eq ▸ h

theorem polyBounded (h : Param N a) : PolyBounded N := h.growth.polyBounded

theorem of_le (h : Param N a) (time : BTime enc fun n : Binary ℕ => M n.val) (le : ∀ n, M n ≤ N n) : Param M a :=
  ⟨time, h.nonneg, h.growth.of_le fun n => Nat.cast_le.2 (le n)⟩

instance (priority := high) const (c : ℕ) : Param (fun _ => c) 0 := ⟨.const c, le_rfl, .const c⟩

instance size : Param (fun n => n) 1 := ⟨by polytime, zero_le_one, by simpa using SoftO.power 1⟩

instance add [hM : Param M a] [hN : Param N b] : Param (fun n => M n + N n) (max a b) :=
  ⟨hM.time.addNat hN.time, le_max_of_le_left hM.nonneg,
    by simpa using (hM.growth.mono (le_max_left a b)).add (hN.growth.mono (le_max_right a b))⟩

instance mul [hM : Param M a] [hN : Param N b] : Param (fun n => M n * N n) (a + b) :=
  ⟨hM.time.mulNat hN.time, add_nonneg hM.nonneg hN.nonneg, by simpa using hM.growth.mul hN.growth fun _ => Nat.cast_nonneg _⟩

instance sub [hM : Param M a] [hN : Param N b] : Param (fun n => M n - N n) a :=
  hM.of_le (hM.time.subNat hN.time) fun _ => Nat.sub_le ..

instance div [hM : Param M a] [hN : Param N b] : Param (fun n => M n / N n) a :=
  hM.of_le (hM.time.divNat hN.time) fun _ => Nat.div_le_self ..

instance pow [Param N a] (c : ℕ) : Param (fun n => N n ^ c) (c * a) := by
  induction c with
  | zero => exact (const 1).mono (by simp)
  | succ c ih => exact (mul (M := fun n => N n ^ c) (N := N)).mono (by simp [add_mul])

instance clog [h : Param N a] (c : ℕ) : Param (fun n => Nat.clog c (N n)) 0 :=
  ⟨((BTime.const c).clog h.time).btime, le_rfl, .of_polylog (.clog h.polyBounded.quasiPolyBounded c)⟩

/-- Rounding up to a power of `c`. -/
theorem pow_clog (h : Param N a) {c : ℕ} (hc : 1 < c) : Param (fun n => c ^ Nat.clog c (N n)) a := by
  have bound : Param (fun n => c * N n + 1) a := add.mono (by simpa using h.nonneg)
  refine bound.of_le ((BTime.const c).powNat ((BTime.const c).clog h.time)) fun n => ?_
  rcases (N n).eq_zero_or_pos with zero | pos
  · simp [zero]
  · exact (Nat.pow_clog_lt_mul hc pos).le.trans (Nat.le_succ _)

/-! ## Rational powers -/

variable {q : ℚ}

private theorem rpow_pow_den (hq : 0 ≤ q) (x : ℕ) : ((x : ℝ) ^ (q : ℝ)) ^ q.den = (x ^ q.num.toNat : ℕ) := by
  have whole : (q : ℝ) * q.den = (q.num.toNat : ℕ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 q.den_nz), ← Int.cast_natCast,
      Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul x.cast_nonneg, whole, Real.rpow_natCast, Nat.cast_pow]

theorem floor_rpow (h : Param N a) (hq : 0 ≤ q) : Param (fun n => ⌊(N n : ℝ) ^ (q : ℝ)⌋₊) (a * q) := by
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨(BTime.nthRoot (.const q.den) (h.time.powNat (.const q.num.toNat))).congr fun n => ?_, mul_nonneg h.nonneg hq',
    (h.growth.rpow (fun _ => Nat.cast_nonneg _) hq').of_le fun n => Nat.floor_le (by positivity)⟩
  refine eq_of_forall_le_iff fun x => ?_
  rw [Nat.le_floor_iff (by positivity), Nat.le_nthRoot_iff q.den_nz,
    ← pow_le_pow_iff_left₀ x.cast_nonneg (by positivity) q.den_nz, rpow_pow_den hq]
  norm_cast

theorem ceil_rpow (h : Param N a) (hq : 0 ≤ q) : Param (fun n => ⌈(N n : ℝ) ^ (q : ℝ)⌉₊) (a * q) := by
  have floor := h.floor_rpow hq
  have bound : Param (fun n => ⌊(N n : ℝ) ^ (q : ℝ)⌋₊ + 1) (a * q) := add.mono (max_le le_rfl floor.nonneg)
  refine bound.of_le (BTime.congr (.ite (.leBinary (h.time.powNat (.const q.num.toNat)) (floor.time.powNat (.const q.den)))
    floor.time bound.time) fun n => ?_) fun _ => Nat.ceil_le_floor_add_one _
  have exact (x : ℕ) : N n.val ^ q.num.toNat ≤ x ^ q.den ↔ ⌈(N n.val : ℝ) ^ (q : ℝ)⌉₊ ≤ x := by
    rw [Nat.ceil_le, ← pow_le_pow_iff_left₀ (by positivity) x.cast_nonneg q.den_nz (M₀ := ℝ), rpow_pow_den hq]
    norm_cast
  have := Nat.ceil_le_floor_add_one ((N n.val : ℝ) ^ (q : ℝ))
  have := Nat.floor_le_ceil ((N n.val : ℝ) ^ (q : ℝ))
  simp only [exact]
  split_ifs <;> omega

instance ceil_sqrt [h : Param N a] : Param (fun n => ⌈√(N n)⌉₊) (a / 2) :=
  ((h.ceil_rpow (q := 1 / 2) (by norm_num)).mono (by push_cast; linarith)).congr fun n => by simp [Real.sqrt_eq_rpow]

end Param

/-! ## Lengths of strings -/

namespace Width

instance two_pow [h : Width ℓ a] : Param (fun n => 2 ^ ℓ n) a := h.count

instance (priority := low) param [Width ℓ a] : Param ℓ 0 :=
  (Param.clog (N := fun n => 2 ^ ℓ n) 2).congr fun _ => (Nat.clog_pow 2 _ one_lt_two).symm

theorem nonneg (h : Width ℓ a) : 0 ≤ a := h.count.nonneg

theorem mono (h : Width ℓ a) (le : a ≤ b) : Width ℓ b := ⟨h.count.mono le⟩

/-- The length is computed in unary as well. -/
theorem polyTime (h : Width ℓ a) : PolyTime fun n : Binary ℕ => ℓ n.val :=
  (((BTime.const 2).clog h.count.time).congr fun _ => (Nat.clog_pow 2 _ one_lt_two).symm).polyTime

instance (priority := high) const (c : ℕ) : Width (fun _ => c) 0 := ⟨.const _⟩

instance add [h : Width ℓ a] [h' : Width ℓ' b] : Width (fun n => ℓ n + ℓ' n) (a + b) :=
  ⟨(Param.mul (hM := h.count) (hN := h'.count)).congr fun _ => pow_add ..⟩

instance clog [h : Param N a] : Width (fun n => Nat.clog 2 (N n)) a := ⟨h.pow_clog one_lt_two⟩

instance clog_size : Width (Nat.clog 2) 1 := clog (N := fun n => n)

end Width

/-- A quantity that is at least 1 has a nonnegative exponent. -/
theorem SoftO.nonneg (h : SoftO a (N ·)) (pos : ∃ᶠ n in atTop, 0 < N n) : 0 ≤ a := by
  by_contra! negative
  obtain ⟨n, pos, le, two⟩ :=
    (pos.and_eventually ((h.eventually_le (b := a / 2) (by linarith)).and (eventually_ge_atTop 2))).exists
  exact (le.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast two) (by linarith))).not_ge (by exact_mod_cast pos)

theorem Width.of_polyTime (time : PolyTime fun n : Binary ℕ => ℓ n.val) (growth : SoftO a fun n => (2 ^ ℓ n : ℕ)) : Width ℓ a :=
  ⟨(BTime.const 2).powNat time.ptime, growth.nonneg (.of_forall fun _ => Nat.two_pow_pos _), growth⟩

/-- The paper's length `n ^ q` is the least power of two that is at least `n ^ q`. This is its logarithm. -/
def bitsFor (q : ℚ) (n : ℕ) : ℕ := Nat.clog 2 ⌈(n : ℝ) ^ (q : ℝ)⌉₊

theorem width_bitsFor {q : ℚ} (hq : 0 ≤ q) : Width (bitsFor q) q :=
  (Width.clog (h := Param.size.ceil_rpow hq)).mono (one_mul _).le

theorem rpow_le_two_pow_bitsFor (q : ℚ) (n : ℕ) : (n : ℝ) ^ (q : ℝ) ≤ 2 ^ bitsFor q n :=
  (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)

end TriangleKeys
