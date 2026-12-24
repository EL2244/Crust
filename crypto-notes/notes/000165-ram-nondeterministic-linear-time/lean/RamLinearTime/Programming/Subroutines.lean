import RamLinearTime.Background.LogStar
import RamLinearTime.Programming.Guess
import RamLinearTime.Programming.Loops
import RamLinearTime.Programming.Simulation

/-!
# Subroutines

The parameters of the proof are computed by short loops, and one machine can call another on an input that is only at hand. These are
the simulations that Section 4 of the paper describes and then leaves implicit.
-/

namespace RamLinearTime

open Complexity.WordRAM

variable {α : Type} {input z : α → List ℕ} {T f w τ : α → ℕ}

/-! ## Parameters -/

/-- There is always time for a step for each bit of a computed number. -/
theorem Computed.affords_bits (h : Computed input T f) (le : ∀ a, τ a ≤ (f a).log2 + 1) : Affords (allowance input T) τ := by
  obtain ⟨k, small⟩ := h.le_pow
  refine ⟨2 * k + 1, fun a => ?_⟩
  rw [allowance]
  nlinarith [le a, log2_le_of_le_pow (small a), Nat.zero_le (k * T a)]

/-- By doubling. -/
theorem Computed.two_pow_log2 (h : Computed input T f) : Computed input T fun a => 2 ^ (f a).log2 := by
  have reaches (n i : ℕ) : n / 2 + 1 ≤ 2 ^ i ↔ n.log2 ≤ i := by
    rcases eq_or_ne n 0 with rfl | ne
    · exact iff_of_true Nat.one_le_two_pow (Nat.zero_le _)
    · have := Nat.log2_lt (k := i + 1) ne
      omega
  refine (computed_search (goal := fun a => f a / 2 + 1) (N := fun a => f a + 1) (τ := fun a => (f a).log2) (fun _ i => 2 ^ i)
    (fun _ s => s * 2) (by const_time) (by const_time) (by const_time) (fun _ => rfl) (fun _ _ _ => rfl) (fun a => reaches (f a))
    (fun a i le => ?_) (h.affords_bits fun _ => Nat.le_succ _)).2
  rcases i with _ | i
  · omega
  · have := reaches (f a) i
    have := i.lt_two_pow_self
    omega

/-- By climbing the tower. Below a power of two that is at hand, `2 ^ s` takes a shift and a division. -/
theorem Computed.logStar (h : Computed input T f) : Computed input T fun a => logStar (f a) := by
  have top : Computed input T fun a => 2 ^ ((f a).log2 + 1) := h.two_pow_log2.mul (ConstTime.const _ 2)
  have above (a) : f a < 2 ^ ((f a).log2 + 1) := Nat.lt_log2_self
  have power (k s : ℕ) : 2 ^ k / max (2 ^ k >>> s) 1 = min (2 ^ s) (2 ^ k) := by
    rw [Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_or_ge k s with lt | le
    · have lt := Nat.pow_lt_pow_right Nat.one_lt_two lt
      simp [Nat.div_eq_of_lt lt, lt.le]
    · rw [Nat.pow_div le Nat.two_pos, max_eq_left Nat.one_le_two_pow, Nat.pow_div (Nat.sub_le ..) Nat.two_pos, Nat.sub_sub_self le,
        min_eq_left (Nat.pow_le_pow_right Nat.two_pos le)]
  refine (computed_search (τ := fun a => RamLinearTime.logStar (f a)) (fun a i => min (tower i) (2 ^ ((f a).log2 + 1)))
    (fun a s => 2 ^ ((f a).log2 + 1) / max (2 ^ ((f a).log2 + 1) >>> s) 1) (by const_time) h top
    (fun _ => by simp [Nat.one_le_two_pow]) (fun a i lt => ?_) (fun a i => ?_) (fun a i le => ?_)
    (h.affords_bits fun _ => logStar_le_log2 _)).1
  · rw [min_eq_left ((lt_logStar_iff.1 lt).trans (above a)).le, power, tower_succ]
  · rw [logStar_le_iff, le_min_iff, and_iff_left (above a).le]
  · exact ⟨(le.trans (logStar_le_self _)).trans (above a).le, min_le_right ..⟩

/-- By counting. -/
theorem Computed.sqrt (h : Computed input T f) (time : Affords T fun a => (f a).sqrt) : Computed input T fun a => (f a).sqrt :=
  (computed_until (A := fun _ => ⟨fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0⟩) (N := fun a => f a + 1)
    (fun a i _ => f a < (i + 1) * (i + 1)) (by constructor <;> const_time) (by const_time) (fun a => by constructor <;> simp)
    (by const_time) (fun a i le => by rw [← Nat.sqrt_lt]; omega) (fun a => Nat.le_succ_of_le (Nat.sqrt_le_self _)) time.allowance).1

/-- The number of words of the machine `M` on the input `x a`. -/
theorem Computed.words {x : α → Input} (h : Computed input T fun a => (x a).length) (M : Machine) :
    Computed input T fun a => 2 ^ M.wordLength (x a).entries :=
  ((h.two_pow_log2.mul (ConstTime.const _ 2)).pow (M.factor + 1)).congr fun q => by
    simp only [Machine.wordLength, Input.scale_eq, pow_mul', pow_succ 2]

/-! ## Calls -/

/-- `v + 1` if the program halts within `t` steps with the output `[v]`, and otherwise 0. -/
def result (p : Program) (w : ℕ) (x : List ℕ) (t : ℕ) : ℕ :=
  match (p.run w x [] t).output with
  | [v] => if p.length ≤ (p.run w x [] t).pc then v + 1 else 0
  | _ => 0

theorem result_eq_succ {p : Program} {w t v : ℕ} {x : List ℕ} : result p w x t = v + 1 ↔ p.Outputs w x [] [v] t := by
  grind [result, Program.Outputs]

theorem Simulation.answer_eq_result {p : Program} (S : Simulation p) (w : ℕ) (x : List ℕ) (t : ℕ) :
    S.answer (2 ^ w) ((S.automaton (2 ^ w) x fun _ => 0).state t) = result p w x t := by
  have same (v) := result_eq_succ.trans (S.deterministic w x t v)
  have := same (result p w x t - 1)
  have := same (S.answer (2 ^ w) ((S.automaton (2 ^ w) x fun _ => 0).state t) - 1)
  omega

/-- **A program as a subroutine, under a clock.** -/
theorem computed_result (p : Program) (words : Computed input T fun a => 2 ^ w a) (hz : Listed input T z) (clock : Computed input T τ)
    (time : Affords T τ) : Computed input T fun a => result p (w a) (z a) (τ a) := by
  have S := simulation p
  obtain ⟨state, -⟩ := computed_run (A := fun a => S.automaton (2 ^ w a) (z a) fun _ => 0) (N := fun a => (2 ^ w a + 2) ^ S.size)
    (by const_time) (by const_time) (fun _ => S.below ..) clock time
  exact (S.num_answer words state).congr fun _ => (S.answer_eq_result ..).symm

/-- **A program as a subroutine, until it halts.** Its time bound need not be computable. -/
theorem computed_of_outputs {p : Program} (h : ∀ a, p.Outputs (w a) (z a) [] [f a] (τ a)) (words : Computed input T fun a => 2 ^ w a)
    (hz : Listed input T z) (time : Affords T τ) : Computed input T f := by
  let halts (a : α) := sInf {t | p.Outputs (w a) (z a) [] [f a] t}
  have last (a) : result p (w a) (z a) (halts a) = f a + 1 :=
    result_eq_succ.2 (Nat.sInf_mem (s := {t | p.Outputs (w a) (z a) [] [f a] t}) ⟨_, h a⟩)
  have first (a i) (le : i ≤ halts a) : result p (w a) (z a) i ≠ 0 ↔ i = halts a := by
    refine ⟨fun ne => le.antisymm (Nat.sInf_le ?_), fun eq => by simp [eq, last]⟩
    have out := result_eq_succ.1 (Nat.succ_pred ne).symm
    rwa [out.unique (h a)] at out
  have index := within_index (input := input) (T := T)
  obtain ⟨state, -⟩ := computed_steady (input := input) (T := T) (A := fun a => (simulation p).automaton (2 ^ w a) (z a) fun _ => 0)
    (N := fun a => (2 ^ w a + 2) ^ (simulation p).size) (τ := halts) (fun a s => ¬ (simulation p).answer (2 ^ w a) s = 0)
    (by const_time) (fun _ _ => ⟨rfl, rfl, rfl⟩) (by const_time) (fun _ => Simulation.below ..) (by const_time)
    (by simpa only [Simulation.answer_eq_result] using first)
    (Affords.allowance (time.imp fun _ le a => (Nat.sInf_le (h a)).trans (le a)))
  exact (((simulation p).num_answer words state).sub (ConstTime.const _ 1)).congr fun _ => by simp [Simulation.answer_eq_result, last]

/-- **A machine as a subroutine.** It has to be right only on the inputs on which it is called. -/
theorem decided_of_outputs {M : Machine} {x : α → Input} {p : α → Prop} (h : ∀ a, M.Outputs (x a).entries (verdict (p a)) (τ a))
    (hx : Listed input T fun a => (x a).entries) (time : Affords T τ) : Decided input T p :=
  ⟨_, computed_of_outputs h (Computed.words hx.length M) hx time, by simp⟩

theorem Decided.exists_machine {p : α → Prop} (h : Decided input T p) : ∃ (M : Machine) (K : ℕ), ∀ a,
    M.Outputs (input a) (verdict (p a)) (K * (T a + (scale (input a)).log2 + 1)) :=
  let ⟨P, K, outputs⟩ := h.exists_program
  ⟨⟨P, 2 * K⟩, K, fun a => outputs a _ (Machine.pow_le_two_pow _ _ le_rfl)⟩

end RamLinearTime
