import ShannonKEM.Quantum.Games.HybridSteps
import ShannonKEM.Quantum.Simulation.FrozenRuns
import ShannonKEM.Quantum.Facts.Statements
/-!
# From the solver's runs back to the games

The solver shows that each run, with its constants built in, behaves alike on syndromes and on uniform
vectors. On average over the constants, a run plays the games on the two sides of the hybrid steps.
-/
noncomputable section
namespace ShannonKEM.KEM
open Params
open Simulation (keyRun slotRun near_keyRun near_slotRun)
set_option exponentiation.threshold 600

private theorem ex_between {α : Type} (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a ∧ φ a ≤ 1) :
    0 ≤ μ.ex φ ∧ μ.ex φ ≤ 1 := ⟨μ.ex_nonneg _ fun a => (h a).1, μ.ex_le_const fun a => (h a).2⟩

private theorem near_runs {α β : Type} (ν : Law α) (μ : Law β) {run : α → β → ℝ} {test : β → ℝ} {e : ℝ}
    (near : ∀ x, Near e (ν.ex (run · x)) (test x)) (h0 : ∀ a x, 0 ≤ run a x) (h1 : ∀ x, 0 ≤ test x)
    (e0 : 0 ≤ e) : Near e (ν.ex fun a => μ.ex (run a)) (μ.ex test) := by
  rw [Law.ex_comm]
  exact .ex μ (fun x => ν.ex_nonneg _ (h0 · x)) h1 e0 near

variable {L : QuantumLevel} {S u w : ℕ} {r : Resources} {f : L.Observer S} {p : SD}
  {scales : List (ℕ × ℚ)} {N d d' : ℝ} (hL : L.IsSpecified) (facts : L.Facts) (X : L.params.Implementation)
  (few : S ≤ 2 ^ 20) (hf : IsProgramWithin r f) (split : Fin u ⊕ Fin L.params.m ≃ Fin 1088)
  (focus : Focus S) (real : Bool) (d0 : 0 ≤ d) (room : d + (3 * √(r.work / 2 ^ 339) + 1 / 2 ^ 158) ≤ d')
include hL facts few hf d0 room

theorem key_steps_of_runs (steps : L.params.KeySteps p w scales N d)
    (hard : ∀ seed ζ x H₀, p.IsHardAtScales
      (mixed L.params.keyCell w (keyRun split (play X f focus real) seed ζ x H₀)) scales N) :
    |simulatedGame (play X f focus real) - uniformKeyGame (play X f focus real)| ≤ d' ∧
      √(simulatedGame (play X f focus real)) ≤
        1006 / 1000 * √(uniformKeyGame (play X f focus real)) + 2 * d' := by
  have size : L.params.k + L.params.ℓA ≤ 2 ^ 24 := by rcases hL with rfl | rfl | rfl <;> decide
  have root := Real.sqrt_nonneg (r.work / 2 ^ 339)
  let before (c : Seed × Seed × _) := L.params.keyVectors.ex fun e => (unif L.params.Hash).ex fun H =>
    play X f focus real (simulatedStage H (publicKey H ⟨c.1, e, c.2.1⟩) c.2.1 c.2.2)
  let after (c : Seed × Seed × _) := uniformKeyAt c.1 c.2.1 c.2.2 (play X f focus real)
  suffices each : ∀ c, |before c - after c| ≤ d' ∧ √(before c) ≤ 1006 / 1000 * √(after c) + 2 * d' from
    ⟨((constants L.params S).abs_ex_sub_le fun c => (each c).1).trans_eq (Law.ex_const _ _),
      sqrt_ex_le_mul (constants L.params S) (p := before) (q := after) (fun _ => by mean_nonneg hf)
        (fun _ => by mean_nonneg hf) (by norm_num) (by linarith) fun c => (each c).2⟩
  intro c
  let keys : Law (Bits L.params.KeyData) := (unif (Table _ _)).bind fun A => L.params.keyVectors.map fun e =>
    (fun (c, r) => A c r) ⧺ fun (i, c) => e i (.inl c) + A c ⬝ᵥ (e i ∘ .inr)
  let run := keyRun split (play X f focus real) c.1 c.2.1 c.2.2
  have range (H₀ data) : 0 ≤ run H₀ data ∧ run H₀ data ≤ 1 :=
    ex_between _ fun _ => ex_between _ fun _ => play_between hf ..
  have solver (H₀) : |keys.ex (run H₀) - (unif _).ex (run H₀)| ≤ d ∧
      √(keys.ex (run H₀)) ≤ 1006 / 1000 * √((unif _).ex (run H₀)) + 2 * d :=
    steps _ _ (range H₀) (hard _ _ _ H₀) facts.key_density
  have linear := ((unif L.params.Hash).abs_ex_sub_le fun H₀ => (solver H₀).1).trans_eq (Law.ex_const _ _)
  have roots := sqrt_ex_le_mul (unif L.params.Hash) (fun H₀ => (ex_between _ (range H₀)).1)
    (fun H₀ => (ex_between _ (range H₀)).1) (by norm_num) (by linarith) fun H₀ => (solver H₀).2
  have tags (μ) := near_runs (run := run) _ μ (near_keyRun hL X few hf split focus real c.1 c.2.1 c.2.2)
    (fun _ _ => (range _ _).1) (fun _ => by mean_nonneg hf) (by positivity)
  have last := tags (unif _)
  rw [keyTest_uniform] at last
  have first := (tags keys).trans (r := before c) (.of_eq
    (keyTest_syndromes c.1 (play X f focus real) c.2.1 c.2.2 size L.params.keyVectors) le_rfl)
  exact ⟨abs_le.2 ⟨by linarith [abs_le.1 first.1, abs_le.1 last.1, abs_le.1 linear],
    by linarith [abs_le.1 first.1, abs_le.1 last.1, abs_le.1 linear]⟩,
    by linarith [first.symm.sqrt_le, last.sqrt_le]⟩

theorem slot_steps_of_runs (steps : L.params.SlotSteps p w scales N d) (n seed ζ x)
    (hard : ∀ H₀, p.IsHardAtScales
      (mixed L.params.slotCell w (slotRun split (play X f focus real) n seed ζ x H₀)) scales N) :
    Alike d' (plantedAt seed ζ x n (play X f focus real)) (uniformKeyAt seed ζ x (play X f focus real)) := by
  have size : L.params.k + L.params.ℓA ≤ 2 ^ 24 := by rcases hL with rfl | rfl | rfl <;> decide
  have root := Real.sqrt_nonneg (r.work / 2 ^ 339)
  let slots (μ : Law (Fin L.params.slots → L.params.SecretVector)) : Law (Bits L.params.SlotData) :=
    (unif (Table _ _)).bind fun C => μ.map fun e =>
      (fun (r, c) => C r c) ⧺ fun (s, r) => syndrome (.of C) (e s) r
  let run := slotRun split (play X f focus real) n seed ζ x
  let test := slotTest (play X f focus real) n seed ζ x
  have range (H₀ data) : 0 ≤ run H₀ data ∧ run H₀ data ≤ 1 :=
    ex_between _ fun _ => ex_between _ fun _ => play_between hf ..
  have range' (data) : 0 ≤ test data ∧ test data ≤ 1 := ex_between _ fun _ => play_between hf ..
  have solver := Alike.ex (unif L.params.Hash) (p := fun H₀ => (slots (L.params.uniformVectors _)).ex (run H₀))
    (fun H₀ => (ex_between _ (range H₀)).1) (fun H₀ => (ex_between _ (range H₀)).1) d0
    fun H₀ => steps _ (range H₀) (hard H₀)
  have tags (μ) := near_runs (run := run) (test := test) _ μ
    (near_slotRun hL X few hf split focus real seed ζ x n) (fun _ _ => (range _ _).1)
    (fun _ => (range' _).1) (by positivity)
  have sampler : Near (1 / 2 ^ 170) ((slots L.params.slotVectors).ex test)
      ((slots (L.params.uniformVectors _)).ex test) :=
    .of_abs_le_sq (ex_between _ range').1 (ex_between _ range').1 (by positivity) (by norm_num) <|
      (Law.abs_ex_sub_le (unif _) fun _ =>
        facts.slot_vectors.abs_ex_sub_le (fun _ => (range' _).1) fun _ => (range' _).2).trans
          (by rw [Law.ex_const]; norm_num)
  have first := tags (unif _)
  have last := (tags (slots (L.params.uniformVectors _))).trans sampler.symm
  rw [show (unif _).ex test = _ from slotTest_uniform _ _ _ _ n] at first
  rw [show (slots L.params.slotVectors).ex test = _ from slotTest_syndromes _ _ _ _ size n] at last
  exact ⟨abs_le.2 ⟨by linarith [abs_le.1 first.1, abs_le.1 last.1, abs_le.1 solver.1],
    by linarith [abs_le.1 first.1, abs_le.1 last.1, abs_le.1 solver.1]⟩,
    by linarith [first.symm.sqrt_le, last.sqrt_le, solver.2],
    by linarith [first.sqrt_le, last.symm.sqrt_le, solver.3]⟩

end ShannonKEM.KEM
