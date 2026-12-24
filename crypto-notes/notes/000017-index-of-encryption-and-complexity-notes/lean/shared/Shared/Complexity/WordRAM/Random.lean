import Shared.Complexity.WordRAM.Basic
import Shared.Complexity.Definitions.WordMachine
import Shared.Probability.Uniform

/-! # A randomized program as a Markov chain

The words may as well be drawn when they are needed. -/

noncomputable section

namespace Complexity.WordRAM

variable {w t t' : ℕ} {p : Program} {x : List ℕ} {c : Config w}

@[simp] def Config.withStream (c : Config w) (r : List ℕ) : Config w := { c with stream := r }

/-- One step with a fresh random word, after which the stream is empty. -/
def Program.randomStep (p : Program) (x : List ℕ) (c : Config w) : Law (Config w) :=
  law fun u : Fin (2 ^ w) => (p.next x (c.withStream [u])).withStream []

/-- The law of the configuration after `t` such steps. -/
def Program.chain (p : Program) (x : List ℕ) : ℕ → Config w → Law (Config w)
  | 0, c => .pure c
  | t + 1, c => (p.randomStep x c).bind (p.chain x t)

theorem Program.chain_succ' : p.chain x (t + 1) c = (p.chain x t c).bind (p.randomStep x) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => exact Law.bind_congr _ fun _ => ih

/-- A step either ignores the stream or takes its first word. -/
theorem Program.next_withStream (p : Program) (x : List ℕ) (c : Config w) :
    (∃ d : Config w, ∀ r, p.next x (c.withStream r) = d.withStream r) ∨
    ∃ d : ℕ → Config w, ∀ u r, p.next x (c.withStream (u :: r)) = (d u).withStream r := by
  simp only [Program.next, Config.withStream]
  rcases p[c.pc]? with _ | i
  · exact .inl ⟨c, fun _ => rfl⟩
  cases h : i
  case draw d => exact .inr ⟨fun u => c.assign d (.ofNat w u), fun _ _ => rfl⟩
  all_goals exact .inl ⟨i.exec x c, fun _ => by rw [h]; rfl⟩

theorem Program.law_iterate {n : ℕ} (le : t ≤ n) (c : Config w) :
    (law fun r : Fin n → Fin (2 ^ w) => ((p.next x)^[t] (c.withStream (List.ofFn fun i => (r i).val))).withStream []) =
      p.chain x t (c.withStream []) := by
  induction t generalizing n c with
  | zero => exact law_const (c.withStream [])
  | succ t ih =>
    change _ = (unif (Fin (2 ^ w))).bind fun u => p.chain x t ((p.next x (c.withStream [u])).withStream [])
    rcases p.next_withStream x c with ⟨d, h⟩ | ⟨d, h⟩
    · simp only [Function.iterate_succ_apply, h]
      exact (ih (by omega) d).trans (Law.bind_const ..).symm
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n by omega)
      rw [law_finCons]
      simp only [Function.iterate_succ_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, h]
      exact Law.bind_congr _ fun u => ih (by omega) (d u)

theorem Program.chain_eq_law {n : ℕ} (le : t ≤ n) : p.chain x t (p.run w x [] 0) =
    law fun r : Fin n → Fin (2 ^ w) => (p.run w x (List.ofFn fun i => (r i).val) t).withStream [] := by
  simp only [Program.run_eq_iterate (t := t)]
  exact (law_iterate le (p.run w x [] 0)).symm

/-- A longer stream gives the same distribution. -/
theorem Program.outputLaw_eq_law {n : ℕ} (le : t ≤ n) :
    p.outputLaw w x t = law fun r : Fin n → Fin (2 ^ w) => (p.run w x (List.ofFn fun i => (r i).val) t).output :=
  congrArg (Law.map · Config.output) ((p.chain_eq_law le_rfl).symm.trans (p.chain_eq_law (w := w) (x := x) le))

theorem Program.outputLaw_eq_chain : p.outputLaw w x t = (p.chain x t (p.run w x [] 0)).map Config.output := by
  rw [chain_eq_law le_rfl]
  rfl

namespace Machine

variable {M : Machine} {μ ν : Law (List ℕ)} {y : List ℕ}

theorem Outputs.mono (h : M.Outputs x y t) (le : t ≤ t') : M.Outputs x y t' := Program.Outputs.mono h le

theorem HaltsWithin.mono (h : M.HaltsWithin x t) (le : t ≤ t') : M.HaltsWithin x t' := fun r => (h r).imp fun _ h => h.mono le

theorem HaltsWithin.outputsLaw (h : M.HaltsWithin x t) : M.OutputsLaw x (M.program.outputLaw (M.wordLength x) x t) t := ⟨h, rfl⟩

theorem OutputsLaw.mono (h : M.OutputsLaw x μ t) (le : t ≤ t') : M.OutputsLaw x μ t' := by
  refine ⟨h.1.mono le, ?_⟩
  rw [← h.2, Program.outputLaw_eq_law le]
  exact congrArg law (funext fun r => congrArg _ (Program.run_of_halted (h.1 _).choose_spec.1 le))

theorem OutputsLaw.unique (h : M.OutputsLaw x μ t) (h' : M.OutputsLaw x ν t') : μ = ν :=
  (h.mono (le_max_left t t')).2.symm.trans (h'.mono (le_max_right t t')).2

end Machine

end Complexity.WordRAM
