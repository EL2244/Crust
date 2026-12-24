import LpnToLwe.Definitions
import LpnToLwe.Circuits.Programming
import Shared.Complexity.Math.Sizes
import Shared.Cryptography.Spaces
import Shared.LinearAlgebra.Logb
import Shared.Probability.Basic

/-!
# Running a public program

The one-way function is a random program. One fixed program with twice as many registers reads the code of that
program, step by step, and carries it out. So a good length gives a fixed function of a public key and the input.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography

variable {S τ ℓ N : ℕ}

instance : Faithful (Step S) := ⟨fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by
  simpa using Faithful.inj (α := Fin S × Fin S × Fin S × (F2 → F2 → F2) × Bool) h⟩

/-- There are polynomially many codes of steps. -/
theorem two_pow_len_step_le (two : 2 ≤ N) (hS : S ≤ N) : 2 ^ len (Step S) ≤ N ^ 11 := calc
  2 ^ len (Fin S × Fin S × Fin S × (F2 → F2 → F2) × Bool) = 32 * (2 ^ Nat.clog 2 S) ^ 3 := by
    simp only [len_prod, len_fin, len_fun, len_F2, len_bool, ZMod.card]; ring
  _ ≤ N ^ 11 := by
    have : 2 ^ Nat.clog 2 S ≤ 2 * N :=
      (Nat.pow_le_pow_right two_pos (Nat.clog_mono_right 2 hS)).trans (Nat.pow_clog_lt_mul one_lt_two (by omega)).le
    monomial_bound two

namespace Program
variable [Nonempty (Program S τ)]

/-- The step with a given code, for use at time `t`. A string that is not a code stands for some step. -/
def decodeStep (t : Fin τ) : (Idx (Step S) → F2) → Step S :=
  haveI : Nonempty (Step S) := ⟨Classical.arbitrary (Program S τ) t⟩
  Function.invFun bits

/-- The program with a given code. -/
def decode (code : Idx (Program S τ) → F2) : Program S τ := fun t => decodeStep t fun j => code ⟨t, j⟩

theorem decode_bits (f : Program S τ) : decode (bits f) = f := funext fun t =>
  haveI : Nonempty (Step S) := ⟨f t⟩
  Function.leftInverse_invFun Faithful.inj (f t)

/-- The universal program keeps the old and the new content of the registers, and finds each new bit by going through
all codes of a step. -/
theorem computable_output (two : 2 ≤ N) (hS : S ≤ N) (hτ : τ ≤ N) :
    ComputableIn (fun code (σ : Str ℓ) => (decode code : Program S τ).output σ) (2 * S + 10) (N ^ 30) := by
  intro Y A code seed hc hs last
  let state (t : ℕ) (r : Fin S) (y : Y) := (decode (code y)).registers (seed y) t r
  have dispatch (t : Fin τ) {B} (g : Step S → Y → F2) (h : ∀ s, Computes (A ∪ B) 1 1 {g s}) :
      Computes (A ∪ B) 5 (N ^ 26) {fun y => g (decode (code y) t) y} := by
    refine (Computes.select (x := fun y j => code y ⟨t, j⟩) (bitsOf_subset.2 fun _ => .inl (hc ⟨_, rfl⟩))
      fun v => h (decodeStep t v)).le le_rfl ?_
    have codes := two_pow_len_step_le two hS
    have := Nat.lt_two_pow_self.le.trans codes
    rw [card_idx]; monomial_bound two
  have first (r : Fin S) : Computes A 5 (N ^ 26) {state 0 r} := by
    by_cases h : r.val < ℓ <;> simp only [state, registers, h, dite_true, dite_false]
    exacts [.of_mem (hs ⟨_, rfl⟩), (Computes.const 0).le (by omega) (Nat.one_le_pow _ _ (by omega))]
  have next (t : ℕ) (ht : t < τ) (r : Fin S) : Computes (A ∪ Set.range (state t)) 5 (N ^ 26) {state (t + 1) r} := by
    refine (dispatch ⟨t, ht⟩ (fun s y => s.apply (state t · y) r) fun s => ?_).congr fun y => by
      simp only [state, registers, ht, dite_true]
    by_cases h : r = s.target <;> simp only [Step.apply, Function.update_apply, h, ite_true, ite_false]
    exacts [.op s.op (.inr (.inr ⟨_, rfl⟩)) (.inr (.inr ⟨_, rfl⟩)), .of_mem (.inr ⟨_, rfl⟩)]
  have run := Computes.iterate (state := state) (n := last + 1) (.family first) fun t ht => .family (next t (by omega))
  refine (run.trans (dispatch last (fun s y => if s.marked then state (last + 1) s.target y else 0) fun s => ?_)).le
    (by rw [Fintype.card_fin]; omega) ?_
  · cases s.marked
    exacts [.const 0, .of_mem (.inr ⟨s.target, rfl⟩)]
  · have : last.val ≤ N := by omega
    rw [Fintype.card_fin]; monomial_bound two

end Program

/-- At a good length, one function of a public key and the input is weakly one-way and takes little space. -/
theorem GoodLength.exists_family {hardness : ℝ} (good : GoodLength ℓ hardness S τ) (two : 2 ≤ N) (hS : S ≤ N)
    (hτ : τ ≤ N) : ∃ (h : ℝ) (P : Type) (_ : Fintype P) (m : ℕ) (keys : Law (P → F2)) (f : (P → F2) → Str ℓ → Str m),
      hardness ≤ h ∧ Fintype.card P ≤ N ^ 12 ∧ m ≤ N ∧ ComputableIn f (2 * S + 10) (N ^ 30) ∧
      OneWayFamily keys f ⌊(2 : ℝ) ^ h⌋₊ (1 - (2 : ℝ) ^ (-h / 100)) := by
  obtain ⟨h, S', τ', programs, hh, -, space, time, hard⟩ := good
  rw [Nat.cast_le] at space time
  have := programs.nonempty
  refine ⟨h, Idx (Program S' τ'), inferInstance, τ', programs.map bits, fun code σ => (Program.decode code).output σ,
    hh, ?_, time.trans hτ, fun _ _ _ _ hc hs t => ?_, fun A hA => ?_⟩
  · rw [card_idx, len_fun, Fintype.card_fin, pow_succ']
    exact Nat.mul_le_mul (time.trans hτ) (Nat.lt_two_pow_self.le.trans (two_pow_len_step_le two (space.trans hS)))
  · exact (Program.computable_output two (space.trans hS) (time.trans hτ) hc hs t).le (by omega) le_rfl
  · simp only [Law.ex_map, Program.decode_bits]
    exact hard (fun w => A (bits w.1, w.2)) (hA.comp_proj (by fun_prop))

end LpnToLwe
