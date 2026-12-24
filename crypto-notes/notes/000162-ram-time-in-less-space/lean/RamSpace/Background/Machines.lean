import RamSpace.Background.Compile
import RamSpace.Background.Strings

/-! # From the calculus to Turing machines and `DSPACE` -/

namespace RamSpace

open Complexity

theorem OutputsInSpace.mono {T : TuringMachine} {x y : List Bool} {s s' : ℕ} (h : OutputsInSpace T x y s) (le : s ≤ s') :
    OutputsInSpace T x y s' := ⟨h.1, h.2.mono le⟩

theorem mem_DSPACE_of_le {K : Lang} {S S' : ℕ → ℕ} (h : K ∈ DSPACE S) (k : ℕ) (le : ∀ n, S n ≤ k * (S' n + 1)) :
    K ∈ DSPACE S' :=
  let ⟨T, c, h⟩ := h
  ⟨T, c * k + c, fun x => OutputsInSpace.mono (h x) (by
    have := Nat.mul_le_mul_left c (le x.length)
    nlinarith [Nat.zero_le (c * S' x.length)])⟩

namespace Context

variable {α : Type}

/-- The context of a Turing machine that has just started: it knows nothing but its input. -/
abbrev initial (input : α → List Bool) (s : α → ℕ) : Context α := ⟨input, s, [], by simp⟩

/-- **The calculus is sound.** -/
theorem Computes.exists_machine {x y : α → List Bool} {s : α → ℕ} (h : (initial x s).Computes y) :
    ∃ (T : TuringMachine) (c : ℕ), ∀ a, OutputsInSpace T (x a) (y a) (c * s a + c) := by
  obtain ⟨t, k, ev⟩ := h
  obtain ⟨T, c, run⟩ := t.exists_machine
  exact ⟨T, c * k + c, fun a => OutputsInSpace.mono (run _ _ _ (ev a)) (by dsimp only; nlinarith [Nat.zero_le (c * s a)])⟩

theorem Decides.mem_DSPACE {K : Lang} {S : ℕ → ℕ} (h : (initial (fun x => x) fun x => S x.length).Decides (· ∈ K)) :
    K ∈ DSPACE S := (Computes.cons h (.const [])).exists_machine

end Context

end RamSpace
