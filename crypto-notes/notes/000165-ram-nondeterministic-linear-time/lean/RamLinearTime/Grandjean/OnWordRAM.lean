import RamLinearTime.Grandjean.Capped
import RamLinearTime.Grandjean.Halting
import RamLinearTime.Programming.Subroutines

/-!
# Grandjean's machines on the word RAM

The easy direction of Section 8: a word RAM simulates a bounded computation of an addition RAM step by step, whether that
computation decides, guesses or computes a reduction.
-/

namespace RamLinearTime

open AdditionRAM

namespace Capped

variable {p : Program} {K : ℕ} {x : Input} {g : ℕ → ℕ}

/-- A bounded computation that accepts has done so after `K n` steps. -/
theorem accepts_iff (bounded : p.Bounded K x g) : p.Accepts x g ↔ p.fetch (p.run x g (K * x.length)) = .accept := by
  refine ⟨fun ⟨t, accepts⟩ => ?_, fun accepts => ⟨_, accepts⟩⟩
  rwa [← run_of_halted bounded.1 (le_max_right t _), run_of_halted (by simp [accepts]) (le_max_left t _)]

/-- A bounded computation depends only on `K n` guesses, each at most `K n`. -/
theorem exists_string (bounded : p.Bounded K x g) : ∃ r ∈ strings (K * x.length + 1) (K * x.length), p.run x (r.getD · 0) = p.run x g := by
  refine ⟨(List.range (K * x.length)).map fun i => min (g i) (K * x.length), by simp [strings], funext fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Program.run, ih, Program.run]
    cases current : p.fetch (p.run x g t) with
    | guess d =>
      have early : t < K * x.length := not_le.1 fun le => by simpa [← run_of_halted bounded.1 le, current] using bounded.1
      have small : g t ≤ K * x.length := by simpa [Program.run, current, Instr.exec, Config.assign] using (bounded.2 (t + 1) d).1
      simp [early, small]
    | _ => rfl

end Capped

open Capped

theorem DLIN_subset_DTIME : DLIN ⊆ DTIME fun n => n := by
  rintro L ⟨p, K, -, h⟩
  obtain ⟨c, decided, -, -, follows⟩ := exists_config p K (fun x => x) (fun _ => 0) (listed_input ..) fun _ _ => ConstTime.const _ 0
  have iff (x) : x ∈ L ↔ p.fetch (c x) = .accept := by rw [(h x).2, accepts_iff (h x).1, follows x (h x).1, fetch_view]
  obtain ⟨M, C, outputs⟩ := decided.exists_machine
  refine ⟨M, C * 3, fun x => propext (iff x) ▸ (outputs x).mono (?_ : _ ≤ C * 3 * x.length)⟩
  have : 2 ≤ x.length := x.two_le
  have := x.length.log2_le_self
  rw [x.scale_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul_left C (by omega)

theorem NLIN_subset_NTIME : NLIN ⊆ NTIME fun n => n := by
  rintro L ⟨p, K, h⟩
  obtain ⟨input, guesses⟩ := (listed_input (fun q : Input × List ℕ => join q.1.entries q.2) (·.1.length)).unjoin
  obtain ⟨c, decided, -, sound, follows⟩ := exists_config p K Prod.fst (fun q i => q.2.getD i 0) input guesses.getD
  suffices eq : L = _ from eq ▸ mem_NTIME_of_decided (c := K + 1) (k := K) (R := fun x r => p.fetch (c (x, r)) = .accept) decided
  refine Set.ext fun x => ⟨fun mem => ?_, fun ⟨r, _, accepts⟩ => (h x).2 _ (sound (x, r) accepts)⟩
  obtain ⟨g, bounded, accepts⟩ := (h x).1 mem
  obtain ⟨r, string, same⟩ := exists_string bounded
  have room : K * x.length < x.length ^ (K + 1) := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self x.two_le) (Nat.zero_lt_of_lt x.two_le)
  refine ⟨r, ⟨string.1, fun a mem => (string.2 a mem).trans_le room⟩, ?_⟩
  rwa [follows (x, r) (by rwa [Program.Bounded, same]), fetch_view, same, ← accepts_iff bounded]

/-- A many-one reduction is computed by a word RAM in linear time, and its output has linear length. -/
def WordReduces (L L' : Language) : Prop :=
  ∃ f : Input → Input, (∀ x, x ∈ L ↔ f x ∈ L') ∧ Affords Input.length (fun x => (f x).length) ∧
    Listed Input.entries Input.length fun x => (f x).entries

theorem LinearlyReduces.wordReduces {L L' : Language} (h : LinearlyReduces L L') : WordReduces L L' := by
  obtain ⟨p, K, -, h⟩ := h
  choose bounded f output iff using h
  obtain ⟨c, -, listed, -, follows⟩ := exists_config p K (fun x => x) (fun _ => 0) (listed_input ..) fun _ _ => ConstTime.const _ 0
  refine ⟨f, iff, ⟨K, fun x => ?_⟩, listed.congr fun q => (output q.1).symm.trans (congrArg Config.output (follows q.1 (bounded q.1))).symm⟩
  simpa [Input.length, ← output, Config.output] using ((bounded x).2 (K * x.length) 0).1.trans (Nat.mul_le_mul_left K (Nat.le_succ _))

end RamLinearTime
