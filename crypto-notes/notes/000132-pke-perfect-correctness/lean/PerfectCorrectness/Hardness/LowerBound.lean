import PerfectCorrectness.Background.Growth
import PerfectCorrectness.Parameters
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Machines.Time
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# A hard function from a circuit lower bound (Section 9.2)

If E requires exponential-size circuits, then a function on `O(log n)` bits is hard enough. The keys need not be
shortened, so polynomial security is all that is asked of them.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Shared

/-- The language `A` at the length `ℓ`, as a function on strings over the field with two elements. -/
def slice (A : Lang) (ℓ : ℕ) (x : Str ℓ) : F2 := F2.ofBool (atLength A ℓ fun i => F2.toBool (x i))

theorem hasCirc_slice {A : Lang} {ℓ S : ℕ} : HasCirc (slice A ℓ) S ↔ InSize .binary (atLength A ℓ) S := by
  rw [← hasCirc_iff_inSize]
  refine ⟨fun h => ?_, fun h => IsProj.comp_circ (g := F2.ofBool) (by fun_prop) (h.comp_proj (by fun_prop))⟩
  exact (IsProj.comp_circ (g := F2.toBool) (by fun_prop)
    (h.comp_proj (f := fun (x : Fin ℓ → Bool) i => F2.ofBool (x i)) (by fun_prop))).congr fun x => by simp [slice]

/-- A language in E is decided in polynomial time on inputs of logarithmic length. -/
theorem efficient_slice {A : Lang} (hA : A ∈ Complexity.E) {ℓ : ℕ → ℕ} (hℓ : PTime enc ℓ)
    (short : PolyBounded fun n => 2 ^ ℓ n) : Efficient fun n => slice A (ℓ n) := by
  classical
  have table := PTime.powNat (.const 2) hℓ (pbound_of_polyBounded short)
  have input : PTime (ext enc fun n => Str (ℓ n)) fun p => List.ofFn fun i => F2.toBool (p.2 i) := by ptime
  exact efficient_iff.2 (.f2OfBool (.decide ((mem_E_iff.1 hA).pull _ (input.pair (table.weaken.congr (by simp))))))

/-- **The lower bound supplies a hard function,** with keys as long as the security parameter. -/
theorem ERequiresExponentialCircuits.parameters (h : ERequiresExponentialCircuits) (b : ℕ) :
    ∃ p : Parameters Polynomially b, ∀ n, n ≤ p.keyLength n := by
  obtain ⟨A, hA, ε, pos, hard⟩ := h
  obtain ⟨q, hq, exponent⟩ := exists_div_le_floor pos
  obtain ⟨C, hC⟩ : ∃ C, C = q * (b + 1) := ⟨_, rfl⟩
  have long : Tendsto (fun n => C * (Nat.log 2 n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_of_succ_le (Nat.le_mul_of_pos_left _ (hC ▸ Nat.mul_pos hq b.succ_pos)))
      (Nat.tendsto_log_atTop one_lt_two)
  have beyond (n : ℕ) : n ^ b ≤ 2 ^ (C * (Nat.log 2 n + 1) / q) := by
    rw [hC, mul_assoc, Nat.mul_div_cancel_left _ hq, pow_mul']
    exact (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n).le b).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) b.le_succ)
  have few (k : ℕ) : (C * (k + 1)) ^ 2 / k ≤ 2 * C ^ 2 * (k + 1) := by
    obtain rfl | pos := k.eq_zero_or_pos
    · simp
    · exact Nat.div_le_of_le_mul (by linarith [Nat.mul_le_mul_left (C ^ 2 * (k + 1)) (show k + 1 ≤ 2 * k by omega)])
  have short : ∀ᶠ n in atTop, (C * (Nat.log 2 n + 1)) ^ 2 ≤ n :=
    eventually_polylog_le (.pow (.mul (.const C) (.add .id (.const 1))) 2)
  obtain ⟨p, n₀, eq⟩ := Parameters.of_eventually (L := Polynomially) (κ := fun n => n)
    (h := fun n => slice A (C * (Nat.log 2 n + 1)))
    (hard := (long.eventually hard).mono fun n hard circuit =>
      hard (hasCirc_slice.1 (circuit.mono ((beyond n).trans (Nat.pow_le_pow_right two_pos (exponent _))))))
    (secure := fun secure _ => secure)
    (ptime_keyLength := .self)
    (ptime_inputLength := by ptime)
    (efficient := efficient_slice hA (by ptime) (.const_pow 2 C fun _ => le_rfl))
    (affordable := .const_pow 2 _ fun n => few _)
    (lengths := (eventually_ge_atTop b).and (short.and (.of_forall le_refl)))
  exact ⟨p, fun n => (le_max_left ..).trans (eq n).ge⟩

end PerfectCorrectness
