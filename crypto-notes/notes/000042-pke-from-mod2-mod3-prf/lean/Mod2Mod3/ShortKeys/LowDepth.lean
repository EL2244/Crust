import Foundations.Math.Growth
import Foundations.Program.Closure
import Mod2Mod3.Scheme.Layered
import Mod2Mod3.ShortKeys.Depth

/-! # Depth, layers and branching programs

A function of logarithmic depth is layered: cut its tree into a constant number of slices, and treat each subtree of a slice
as a gate. A layered function, in turn, has a branching program whose size is exponential only in the fan-in of its gates.
`HasProg f T` says that f has an algebraic branching program of size T. -/

namespace Mod2Mod3
open Pke Filter Finset
open BlockCiphers.Standard (SameBits)

variable {α : Type} [Bits α] {f : α → F2}

/-! ## From depth to layers -/

section
variable [Complexity.Bits α] [SameBits α]

theorem HasDepth.inW {r b : ℕ} (h : HasDepth f (r * b)) : InW f r (2 ^ (r * b)) (2 ^ b) := by
  induction r generalizing f with
  | zero =>
    rw [zero_mul] at h
    cases h with
    | input i =>
      obtain ⟨j, same⟩ := SameBits.range_eq.ge (Set.mem_range_self i)
      exact same ▸ (IsProj.id.bit j).isAffine.inW
    | const c => exact (IsAffine.const c).inW
  | succ r ih =>
    rw [Nat.succ_mul] at h ⊢
    obtain ⟨ι, _, g, φ, few, below, value⟩ := h.cut
    have arguments : InW (fun x i => g i x) r (2 ^ (r * b + b)) (2 ^ b) :=
      (InW.pi fun i => ih (below i)).mono le_rfl (by rw [pow_add, mul_comm]; gcongr) le_rfl
    exact (arguments.gate φ (by simpa using few) (by simpa using Nat.one_le_two_pow)).congr value

/-- The remark after Definition 11.8, with slices of depth (log n)/12. -/
theorem HasDepth.layered {d n : ℕ} (large : 2 ^ 12 ≤ n) (h : HasDepth f (d * Nat.log 2 n)) : InClass f (d * 24) (2 * d + 1) n := by
  have twelve : 12 ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two large
  obtain ⟨b, thin, thick⟩ : ∃ b, b * 12 ≤ Nat.log 2 n ∧ Nat.log 2 n ≤ 24 * b := ⟨Nat.log 2 n / 12, by omega, by omega⟩
  have fanIn : (2 ^ b) ^ 12 ≤ n := pow_mul 2 b 12 ▸ Nat.pow_le_of_le_log (by omega) thin
  refine (h.mono (d' := d * 24 * b) (by rw [mul_assoc]; gcongr)).inW.mono le_rfl ?_ ?_
  · calc 2 ^ (d * 24 * b) = ((2 ^ b) ^ 12) ^ (2 * d) := by ring
      _ ≤ n ^ (2 * d) := by gcongr
      _ ≤ n ^ (2 * d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · refine (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact_mod_cast fanIn

end

/-! ## From layers to branching programs -/

/-- Each layer multiplies the size of the program by a polynomial in its number B of gates and in 2^K. -/
theorem hasProg_of_inW {r B K T : ℕ} (h : InW f r B K) (two : 2 ≤ T) (few : B ≤ T) (narrow : 2 ^ K ≤ T) :
    HasProg f ((T ^ 8) ^ r) := by
  obtain ⟨S, layers, output⟩ := h
  suffices all : ∀ w ∈ affSpan S, HasProg w ((T ^ 8) ^ r) from all f (output ())
  clear output
  induction layers with
  | start => exact fun w affine => (IsAffine.hasProg fun _ => affine).mono (by simp)
  | @layer r S g _ gates ih =>
    have pos : 0 < (T ^ 8) ^ r := Nat.pow_pos (Nat.pow_pos (by omega))
    rw [pow_succ' (T ^ 8)]
    generalize (T ^ 8) ^ r = size at ih pos ⊢
    have gate (i) : HasProg (g i) (2 ^ K * 2 * (K * size + 1)) := by
      obtain ⟨w, φ, below, value⟩ := gates i
      have arguments : HasProgs (fun x j => w j x) size := .pi fun j => hasProgs_F2.2 (ih _ (below j))
      exact (((HasProg.table_two_pow φ).subst arguments).mono (by simp [pow_succ])).congr value
    intro w mem
    rw [affSpan, ← Set.insert_union, Submodule.span_union] at mem
    obtain ⟨u, old, v, new, rfl⟩ := Submodule.mem_sup.1 mem
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F2).1 new
    have total := (ih u old).add (HasProg.sum_const univ fun i _ => (IsAffine.const (α := α) (c i)).hasProg.mul (gate i))
    refine (total.mono ?_).congr fun x => by simp [Finset.sum_apply]
    have : K ≤ T := Nat.lt_two_pow_self.le.trans narrow
    rw [card_univ, Fintype.card_fin]
    monomial_bound two

theorem hasProg_of_layered (r c : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {α : Type} [Bits α] {f : α → F2},
    InClass f r c n → HasProg f (sizeBound (1 / 6) n) := by
  have up := upExp_ceil_rpow (β := 1 / 12) (by norm_num)
  have low : LowExp (fun n => ⌈(n : ℝ) ^ (1 / 12 : ℝ)⌉₊) (1 / 12) :=
    (lowExp_floor_rpow (by norm_num)).of_le (.of_forall fun _ => Nat.floor_le_ceil _)
  filter_upwards [((UpExp.id.pow c).add_max (.const 2)).eventually_le_two_pow low (by norm_num),
    (up.const_mul (8 * r)).eventually_le (lowExp_floor_rpow (β := 1 / 6) (by norm_num)) (by norm_num)]
    with n few small α _ f layered
  refine (hasProg_of_inW layered ((Nat.le_add_left ..).trans few) ((Nat.le_add_right ..).trans few) le_rfl).mono ?_
  rw [← pow_mul, ← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right two_pos small

end Mod2Mod3
