import Shared.Quantum.Mixed.Purification
import OneQuantumParty.Attack.Induction

/-!
# The proofs of Theorems 1.1 and 1.2

At the start the picture is exactly true. So Eve wins the hybrid execution, and the parties cannot tell it from the real
one.
-/

noncomputable section
namespace OneQuantumParty
open Finset Shared.Quantum Cryptography
variable {X Y X' Y' M K : Type} [Fintype M] [Fintype K]

/-- A protocol that can be run ends with some key. -/
theorem Steps.nonempty_key {A B : Type} [Fintype A] [DecidableEq A] (S : Steps X Y A B M K) {ρ : Op A}
    (hρ : IsDensity ρ) (b : B) : Nonempty K := by
  induction S with
  | finish _ _ bobKey => exact ⟨bobKey b⟩
  | bobSends message _ ih => exact ih (message b)
  | aliceSends Φ instrument _ ih =>
    obtain ⟨m, -⟩ :=
      exists_ne_zero_of_sum_ne_zero (((instrument.sum_trace ρ).trans hρ.trace_eq_one).trans_ne one_ne_zero)
    exact ih m
  | _ => assumption

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
  [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']

/-- With any valid parameters, some Eve with `T` queries loses at most `17 γ n`. -/
theorem Protocol.exists_eavesdropper (P : Protocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ}
    (a : Parameters n (Fintype.card Y)) (few : P.steps.AtMost n) (party : Party) :
    ∃ eve : List M → QueryAlg X Y K, (∀ t, (eve t).AtMost a.T) ∧
      agreement (fun H => P.prob (o.oracle H)) - success (fun H => P.prob (o.oracle H)) eve party ≤ 17 * a.γ * n := by
  have := P.steps.nonempty_key P.aliceStart_isDensity P.bobStart
  obtain ⟨ψ, unit, start⟩ := P.aliceStart_isDensity.exists_purification
  -- Eve wins the hybrid execution from the first picture.
  let ξ : Picture X Y P.BobMemory _ := ⟨fun _ => none, .pure ⟨P.bobStart, fun _ => none⟩, fun _ => ψ⟩
  obtain ⟨σ, admissible, hybrid⟩ := Steps.won (a := a) (o := o) (party := party) (k := 0) few (zero_add n).le ξ
    ⟨.const ψ, by simp [ξ, View.queried], by simp [ξ, Picture.spent]⟩
  have allowance : ξ.allowance a n = 13 * a.γ * n := by
    simp [ξ, Picture.allowance, Picture.cost, Picture.exposure, Picture.spent, Picture.weight, Law.pr_pure,
      View.queried, mass, unit.normSq_eq]
  -- The real execution is close to it.
  let real (s : Strategy X Y M K) (H : X → Y) : ℝ :=
    P.steps.mean (fun _ => o.oracle H) (loss party fun t => (s.guess t).run H) P.bobStart (reduced ψ)
  have close (H : X → Y) : (σ.ex fun s => real s H) ≤
      (σ.ex fun s => s.play (P.steps.game _ o party) P.bobStart H ψ) + 4 * a.γ * n * normSq ψ :=
    P.steps.real_le_hybrid σ _ a.γ_pos a.γ_le_one
      (fun e x => (Law.pr_mono _ fun s differ same => differ (congrArg (o.value x) same.symm)).trans
        ((admissible.sparse H rfl e (o.point x)).trans a.unnoticed))
      (fun _ => abs_loss_le _ _) few _ ψ
  have total : (σ.ex fun s => (unif (X → Y)).ex (real s)) ≤ 17 * a.γ * n := by
    have averaged := (unif (X → Y)).ex_mono close
    rw [Law.ex_add, Law.ex_const, Law.ex_comm, Law.ex_comm _ σ, unit.normSq_eq] at averaged
    exact averaged.trans ((add_le_add (hybrid.trans_eq allowance) le_rfl).trans_eq (by ring))
  -- Fix her best coins.
  obtain ⟨s, drawn, best⟩ := σ.exists_mem_le_ex fun s => (unif (X → Y)).ex (real s)
  choose eve bounded same using fun t =>
    HasQueries.of_length_le fun H => (Nat.le_add_left _ _).trans (admissible.queries s drawn t H)
  refine ⟨eve, bounded, le_trans (le_of_eq ?_) (best.trans total)⟩
  simp only [agreement, success, ← Law.ex_sub, same, Protocol.prob, ← start]
  exact Law.ex_congr _ fun H => (P.steps.mean_const ..).symm

/-- **Theorem 1.1,** for any oracle that is derived from the random table. -/
theorem Protocol.broken (P : Protocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ} {δ : ℝ} (hY : 2 ≤ Fintype.card Y)
    (hn : 1 ≤ n) (few : P.steps.AtMost n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Broken (fun H => P.prob (o.oracle H)) (attackConstant * queryBound n (Fintype.card Y) δ) δ := fun party => by
  obtain ⟨a, total, budget⟩ := exists_parameters hn hY hδ hδ1
  obtain ⟨eve, bounded, good⟩ := P.exists_eavesdropper o a few party
  exact ⟨eve, fun t => (bounded t).mono (Nat.le_floor budget), by linarith⟩

/-- **Theorem 1.2,** in the same generality. -/
theorem Protocol.broken_any_range (P : Protocol X' Y' M K) (o : Access X Y X' Y') {n : ℕ} {δ : ℝ} (hn : 1 ≤ n)
    (few : P.steps.AtMost n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Broken (fun H => P.prob (o.oracle H)) (2 * attackConstant * anyRangeBound n δ) δ := fun party => by
  obtain ⟨a, total, budget⟩ := exists_parameters_any_range (range := Fintype.card Y) hn hδ hδ1
  obtain ⟨eve, bounded, good⟩ := P.exists_eavesdropper o a few party
  exact ⟨eve, fun t => (bounded t).mono (Nat.le_floor budget), by linarith⟩

end OneQuantumParty
