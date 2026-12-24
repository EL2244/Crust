import Shared.Complexity.Computability.Search
import Shared.Complexity.Computability.CounterMachines

/-! # Examples of proofs that something is computable -/

noncomputable section

namespace Complexity

/-- A word whose length is exponential in the input. -/
example : TuringComputable fun n : ℕ => List.replicate (2 ^ n - 1) ((0 : Fin 2), true) ++ [(1, false)] := by computable

/-- Substituting fixed words for the letters of a word. Any function on a fixed finite type is a constant table. -/
example {k : ℕ} (σ : Fin k × Bool → List (Fin 2 × Bool)) (u : List (Fin 2 × Bool)) :
    TuringComputable fun w : List (Fin k × Bool) => [u, u ++ ((w.map fun l => (l.1, !l.2)).reverse.flatMap fun l => σ l)] := by
  computable

/-- A list of integer matrices, of which only the first depends on the input. -/
example (S : List (Matrix (Fin 2) (Fin 2) ℤ)) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    TuringComputable fun n : ℕ => A ^ n * Matrix.of (fun i j : Fin 2 => if i = j then (3 : ℤ) ^ 2 ^ n - 1 else 0) :: S := by
  computable

/-- Hypotheses are used, and a bounded quantifier is decidable. -/
example {f : ℕ → ℕ → ℕ} (hf : TuringComputable fun p : ℕ × ℕ => f p.1 p.2) : IsDecidable {n : ℕ | ∀ i < n, f i n ∣ n} := by
  computable

/-- A counter machine can do no more than a Turing machine. -/
theorem CounterMachine.isEnumerable_halts {k : ℕ} (M : CounterMachine k) : IsEnumerable {n | M.Halts n} := by
  have table (q) : ∃ (up : Bool) (i : Fin k) (p z : Option (Fin M.states)), ∀ c, (M.instr q).exec c =
      (if c i = 0 then z else p, fun j => if j = i then bif up then c j + 1 else c j - 1 else c j) := by
    cases M.instr q with
    | inc i p => exact ⟨true, i, p, p, fun c => by simp [Instr.exec]⟩
    | dec i p z => exact ⟨false, i, p, z, fun _ => rfl⟩
  choose up i p z eq using table
  have step : TuringComputable M.step := TuringComputable.congr
    (f := fun c : M.Config => c.1.elim c fun q => (if c.2 (i q) = 0 then z q else p q,
      fun j => if j = i q then bif up q then c.2 j + 1 else c.2 j - 1 else c.2 j)) (by computable) fun
    | (none, _) => rfl
    | (some q, c) => eq q c
  refine isEnumerable_iff.2 ⟨{x | (M.run x.1 x.2).1 = none}, by simp only [run_eq_iterate]; computable, fun n => ?_⟩
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, congrArg Prod.fst h⟩, fun ⟨t, h⟩ => ⟨_, t, Prod.ext h rfl⟩⟩

end Complexity
