import Shared.Complexity.WordRAM.Language

/-! # Rules for commands that add up their time -/

namespace RamLinearTime.Replay

open Complexity.WordRAM Finset

variable {N : Type} [DecidableEq N]

/-- Started in `s`, the command `c` stores only numbers up to `B`, makes at most `τ` iterations of loops, and ends in a state with the
property `Q`. -/
def Takes (c : Cmd N) (B : ℕ) (s : State N) (τ : ℕ) (Q : State N → Prop) : Prop :=
  c.Ends B s fun s' => s'.time ≤ s.time + τ ∧ Q s'

variable {B τ τ' : ℕ} {c d : Cmd N} {e : Expr N} {v : N} {s : State N} {Q R : State N → Prop}

/-- A variable that the command visibly does not assign. -/
theorem same_var {s' : State N} (keeps : c.Keeps s s') (v : N) (unassigned : v ∉ c.vars := by exact of_decide_eq_true rfl) :
    s'.var v = s.var v := keeps.var v unassigned

/-- An array that the command visibly does not write. -/
theorem same_array {s' : State N} (keeps : c.Keeps s s') (a : N) (unwritten : a ∉ c.arrays := by exact of_decide_eq_true rfl) :
    s'.arr a = s.arr a := keeps.arr a unwritten

theorem Takes.mono (h : Takes c B s τ Q) (le : τ ≤ τ') (imp : ∀ s', c.Keeps s s' → Q s' → R s') : Takes c B s τ' R :=
  (Cmd.Ends.keeps h).mono fun s' ⟨⟨_, q⟩, keeps⟩ => ⟨by omega, imp s' keeps q⟩

theorem Takes.seq (h : Takes c B s τ Q) (next : ∀ s', c.Keeps s s' → Q s' → Takes d B s' τ' R) : Takes (c ;; d) B s (τ + τ') R :=
  Cmd.ends_seq.2 <| (Cmd.Ends.keeps h).mono fun s' ⟨⟨_, q⟩, keeps⟩ => Cmd.Ends.mono (next s' keeps q) fun _ ⟨_, r⟩ => ⟨by omega, r⟩

theorem Takes.after_set {n : ℕ} (value : e.eval s = n) (le : n ≤ B) (h : Takes c B (s.set v n) τ Q) : Takes (.set v e ;; c) B s τ Q :=
  Cmd.ends_seq.2 (Cmd.ends_set.2 (value ▸ ⟨le, h⟩))

/-- The rule for a loop of `n` iterations. The invariant `I k` holds after `k` of them, and does not mention the counter or the time. -/
theorem Takes.for (I : ℕ → State N → Prop) (cost : ℕ → ℕ) (n : ℕ) (le : n ≤ B)
    (limit : ∀ s', (Cmd.for v e c).Keeps s s' → e.eval s' = n) (start : I 0 s)
    (step : ∀ k < n, ∀ s', (Cmd.for v e c).Keeps s s' → s'.var v = k → I k s' → Takes c B s' (cost k) (I (k + 1)))
    (stop : ∀ s', I n s' → Q s') (total : ∑ k ∈ range n, cost k + n ≤ τ)
    (fresh : v ∉ c.vars := by exact of_decide_eq_true rfl)
    (stable : ∀ k j s', I k s' → I k (s'.set v j) ∧ I k s'.tick := by exact fun _ _ _ h => ⟨h, h⟩) :
    Takes (.for v e c) B s τ Q := by
  have keep {s₁ s₂ : State N} (j : ℕ) (h : (Cmd.for v e c).Keeps s s₁) (h' : c.Keeps s₁ s₂) : (Cmd.for v e c).Keeps s (s₂.set v j) := by
    cases h; cases h'; constructor <;> simp_all [Cmd.for]
  refine Cmd.Ends.for (fun k s' => (Cmd.for v e c).Keeps s s' ∧ s'.time ≤ s.time + (∑ j ∈ range k, cost j + k) ∧ I k s') n le
    ⟨keep 0 (s₁ := s) (by constructor <;> simp) (by constructor <;> simp), le_rfl, (stable 0 0 s start).1⟩ (fun _ s' h => limit s' h.1) ?_
    fun s' ⟨_, _, inv⟩ => ⟨by omega, stop s' inv⟩
  rintro k lt s₁ ⟨keeps, time, inv⟩ counter
  replace keeps : (Cmd.for v e c).Keeps s s₁.tick := { keeps with }
  refine (Cmd.Ends.keeps (step k lt _ keeps counter (stable k 0 s₁ inv).2)).mono ?_
  rintro s₂ ⟨⟨time', inv'⟩, keeps'⟩
  refine ⟨(keeps'.var v fresh).trans counter, keep _ keeps keeps', ?_, (stable _ _ s₂ inv').1⟩
  simp only [State.tick, State.set, sum_range_succ] at time' ⊢
  omega

end RamLinearTime.Replay
