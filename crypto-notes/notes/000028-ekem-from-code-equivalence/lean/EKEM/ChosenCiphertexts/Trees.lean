import EKEM.ChosenCiphertexts.Simulation
import EKEM.ChosenCiphertexts.Trees.Attacker
import EKEM.ChosenCiphertexts.Trees.Unfolding
import EKEM.Machine.Probability
import EKEM.Statements

/-! # Programs as attackers

The two tools of Section 13, one-way to hiding and Lemma 13.1, are proved by induction on the tree of an attacker's
measurements and queries. This file lets them be applied to programs. -/

noncomputable section
namespace EKEM
open Shared.Quantum

variable {A : Program Query} {T Q q U : ℕ} (asks : A.CostsAtMost queries Q)

theorem Program.CostsAtMost.haltsWithin {price : Operation → ℕ} (h : A.CostsAtMost price T) (input : ℕ → Bool) :
    A.HaltsWithin price input A.start (fun _ => false) T := by
  obtain ⟨t, le, halts⟩ := h
  exact (halts input).mono (by omega)

/-- The first `T` instructions of a program on the given input. -/
def Program.CostsAtMost.attacker (T : ℕ) (input : List Bool) : Attacker Q where
  Basis := A.Qubit → Bool
  tree := A.unfold (padded input) T A.start fun _ => false
  start := zeros
  normSq_start := normSq_ket _
  asks := (asks.haltsWithin _).asks rfl (fun _ _ => rfl) (fun _ _ => rfl) T

theorem attacker_superposed (h : A.CostsAtMost superposedQueries q) (input : List Bool) :
    (asks.attacker T input).tree.Asks 0 q :=
  (h.haltsWithin _).asks rfl (fun _ _ => rfl) (fun _ _ => rfl) T

theorem probIn_eq_plays (steps : A.CostsAtMost (fun _ => 1) T) {State : Type} (H : Hash) (game : Game Query State)
    (s : State) (input : List Bool) : A.probIn H game s input (· 0 = true) =
      (asks.attacker T input).tree.plays H game s (asks.attacker T input).start := by
  refine A.probIn_eq (t := T) fun u hu => ?_
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hu
  rw [Program.probFrom_eq_plays, (steps.haltsWithin _).unfold_add]
  rfl

theorem Process.plays_mem {ι State : Type} [Fintype ι] [DecidableEq ι] (H : Hash) (game : Game Query State)
    (P : Process ι) (s : State) (ψ : Ket ι) : P.plays H game s ψ ∈ Set.Icc 0 (normSq ψ) := by
  induction P generalizing s ψ with
  | halt b => cases b <;> simp [plays, normSq_nonneg]
  | branch K total next ih =>
    exact ⟨Finset.sum_nonneg fun b _ => (ih ..).1, (Finset.sum_le_sum fun b _ => (ih ..).2).trans_eq (total ψ)⟩
  | ask kind x next ih =>
    cases kind
    · exact ih ..
    refine ⟨Law.ex_nonneg _ _ ?_, Law.ex_le_const _ ?_⟩ <;> rintro (_ | r)
    exacts [le_rfl, (ih ..).1, normSq_nonneg ψ, (ih ..).2]
  | superposed q next ih => exact q.isometry H ψ ▸ ih ..

theorem Simulation.caught_eq (S : Simulation U) (i : Fin U) :
    S.caught A T i = (asks.attacker T S.input).weight S.world S.marks (S.marksFor i) :=
  A.caughtFrom_eq_weight ..

end EKEM
