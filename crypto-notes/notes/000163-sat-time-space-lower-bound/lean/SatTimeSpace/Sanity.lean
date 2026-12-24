import SatTimeSpace.Main
import SatTimeSpace.Programs.Counting
import SatTimeSpace.Programs.WordSimulation
/-!
# More checks on the definitions

Most are objects that fail a definition. `Programs/Counting.lean` has a Turing machine that uses its
work tapes, and `Programs/WordSimulation.lean` runs the RAM on the word RAM.
-/
namespace SatTimeSpace

/-- A model that is given the answer for free. -/
def oracle (A : Problem) : Model := ⟨Unit, fun _ x b _ _ => A x b⟩

/-- The lower bound fails for it, whatever the exponent. -/
theorem not_lowerBound_oracle (c : ℝ) : ¬ LowerBound (oracle SAT₀) c := fun ⟨ε, _, hard⟩ =>
  hard dimacs SAT₀ (by simp [problems]) ⟨(), 0, fun x _ asked _ =>
    ⟨0, 0, by simpa using Real.rpow_nonneg x.length.cast_nonneg c,
      by simpa using Real.rpow_nonneg x.length.cast_nonneg ε, asked⟩⟩

/-- So no RAM simulates it. -/
theorem not_simulatedByRAM_oracle : ¬ (oracle SAT₀).SimulatedByRAM := fun simulated =>
  not_lowerBound_oracle 0 (simulated.lowerBound (lt_trans (by norm_num) values.2.2.2.1))

/-- Satisfiability does not reduce locally to palindromes. -/
theorem not_reducesLocally_palindromes :
    ¬ ReducesLocally SAT₀ fun x b => b = true ↔ x.reverse = x := fun reduces =>
  let ⟨ε, hε, hard⟩ := other_problems 1.5 (lt_trans (by norm_num) values.2.2.2.1)
  hard dimacs SAT₀ (by simp [problems]) _ reduces (ram_has_random_access 1.5 (by norm_num) ε hε)

/-- The class on the right of the separation is not empty. -/
theorem palindromes_mem_dtisp {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    {x | x.reverse = x} ∈ DTISP (fun n => (n : ℝ) ^ c) (fun n => (n : ℝ) ^ ε) :=
  ram_has_random_access c hc ε hε

deriving instance Countable for RAM.Operand, RAM.Operation, RAM.Instruction, RAM.Nondeterministic

/-- The class on the left is not everything: a language of it is determined by a program. -/
theorem ntime_countable (T : ℕ → ℕ) : (NTIME T).Countable :=
  Set.Countable.mono (s₁ := NTIME T)
    (fun _ ⟨P, _, accepts⟩ => Set.mem_range.2 ⟨P, Set.ext fun x => (accepts x).2.2.symm⟩)
    (Set.countable_range fun P : List RAM.Nondeterministic =>
      ({x | ∃ guesses t, RAM.PathAnswers P x guesses true t} : Language Bool))

open RAM in
/-- Nor is its time free: with fewer steps than input bits, no program checks that all bits are 0. -/
theorem zeros_not_mem_ntime {T : ℕ → ℕ} (few : ∀ κ, ∃ n, κ * T n + κ < n) :
    ({x | true ∉ x} : Language Bool) ∉ NTIME T := by
  rintro ⟨P, κ, h⟩
  obtain ⟨n, hn⟩ := few κ
  obtain ⟨x, zeros, rfl⟩ : ∃ x : List Bool, true ∉ x ∧ x.length = n := ⟨.replicate n false, by simp⟩
  obtain ⟨guesses, _, accepts⟩ := (h x).2.2.1 zeros
  obtain ⟨b, halts⟩ := (h x).1 guesses
  obtain rfl := Programs.answer_unique accepts halts
  generalize κ * T x.length + κ = B at hn halts
  let position (t : ℕ) : ℕ := match P[(path P x guesses t).pc]? with
    | some (.ordinary (.read _ a)) => (path P x guesses t).get a
    | _ => 0
  obtain ⟨i, hi, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.range B).image position) (t := .range x.length)
    (Finset.card_image_le.trans_lt (by simpa))
  have same : ∀ t ≤ B, path P (x.set i true) guesses t = path P x guesses t := fun t ht => by
    induction t with
    | zero => rfl
    | succ t ih =>
      have other : i ≠ position t := fun e => unread (Finset.mem_image.2 ⟨t, by simpa using ht, e.symm⟩)
      simp only [path, ih (by omega)]
      rcases found : P[(path P x guesses t).pc]? with _ | (_ | _ | _ | _ | _ | _) | _ <;>
        simp_all [Instruction.exec, position]
  exact (h (x.set i true)).2.2.2 ⟨guesses, B, by rwa [PathAnswers, same B le_rfl]⟩
    (List.mem_set (by simpa using hi) true)

/-- A format that does not write the signs is ambiguous. -/
theorem ambiguous_format : ∃ F x, SAT F x true ∧ SAT F x false := by
  refine ⟨{ dimacs with sign := fun _ => [] }, _, ⟨[[(0, true)], [(0, true)]], rfl, ?_⟩,
    ⟨[[(0, true)], [(0, false)]], rfl, ?_⟩⟩
  · exact iff_of_true rfl ⟨fun _ => true, by simp [ProofSystems.CNF.Holds, ProofSystems.Clause.Holds]⟩
  · exact iff_of_false nofun <| by
      simp [ProofSystems.CNF.Satisfiable, ProofSystems.CNF.Holds, ProofSystems.Clause.Holds]

/-- A family with one function is not independent. -/
theorem not_independent_constant :
    ¬ HiddenBits.Independent 1 fun (_ : Unit) (_ : Fin 1) => (0 : Fin 2) := fun independent => by
  simpa using independent {0} (fun _ => 1) rfl

end SatTimeSpace
