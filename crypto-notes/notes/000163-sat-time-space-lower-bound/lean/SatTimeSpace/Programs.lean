import SatTimeSpace.Programs.Verifier
import SatTimeSpace.Programs.Search
import SatTimeSpace.Programs.RAMExamples
import SatTimeSpace.Programs.OtherExamples
/-!
# What the machines can do

The lower bound says that some programs do not exist. Here are programs that do. One of them puts
3-SAT in NTIME(n), which turns the lower bound into a separation of classes. The others are the checks
on the definitions.

Both programs for satisfiability call one scanner (`Programs/Dimacs.lean`), whose `verdict` is the
value of a formula at an assignment. The verifier guesses the assignment, and the search tries them
all. The four small examples are in `Programs/RAMExamples.lean` and `Programs/OtherExamples.lean`.
-/
namespace SatTimeSpace
open Programs

/-- A formula is satisfiable exactly if the scanner accepts for some member of a family of
assignments that has every pattern on the variables of the formula. -/
theorem Programs.BeginsWith.satisfiable_iff {x : List Bool} {φ : ProofSystems.CNF ℕ} {cap : ℕ}
    (text : BeginsWith x φ) (positive : cap ≠ 0) (below : ∀ C ∈ φ, ∀ l ∈ C, l.1 < cap)
    {ι : Type} (v : ι → ℕ → Bool)
    (complete : ∀ assignment : ℕ → Bool, ∃ k, ∀ i < cap, v k (i + 1) = assignment i) :
    φ.Satisfiable ↔ ∃ k, verdict (v k) cap x := by
  simp only [text.verdict_iff positive below]
  refine ⟨fun ⟨assignment, holds⟩ => (complete assignment).imp fun k agrees C hC => ?_,
    fun ⟨_, holds⟩ => ⟨_, holds⟩⟩
  obtain ⟨l, hl, value⟩ := holds C hC
  exact ⟨l, hl, (agrees _ (below C hC l hl)).trans value⟩

/-- **3-SAT is in NTIME(n):** some language of that class agrees with it on all its instances. -/
theorem sat_in_ntime : ∃ L ∈ NTIME (fun n => n), ∀ x b, ThreeSAT dimacs x b → (b = true ↔ x ∈ L) := by
  refine ⟨verified, verified_mem_ntime, ?_⟩
  rintro _ b ⟨φ, ⟨-, few⟩, rfl, answer⟩
  have short := length_lt_length_write φ
  exact answer.trans <| BeginsWith.satisfiable_iff (.inl rfl) (by omega)
    (fun C hC l hl => (lt_numVariables hC hl).trans (few.trans_lt short)) _ (exists_guesses · _)

/-- **Exhaustive search solves the three problems.** -/
theorem solvable_at_all : SolvableAtAll := by
  obtain ⟨T, s, answers⟩ := search_answers
  suffices solves : ∀ A : Problem, (∀ x b, A x b → ∃ φ, BeginsWith x φ ∧ (b = true ↔ φ.Satisfiable)) →
      RAM.Solves A (T ·) (s ·) from
    ⟨_, _, solves _ fun _ _ ⟨φ, text, answer⟩ => ⟨φ, .inl text, answer⟩,
      solves _ fun _ _ ⟨φ, _, text, answer⟩ => ⟨φ, .inl text, answer⟩,
      solves _ fun _ _ ⟨φ, ψ, _, _, text, answer, _⟩ =>
        ⟨φ, .inr ⟨ψ, text.trans (congrArg (· ++ _) (List.append_nil _))⟩, answer⟩⟩
  refine fun A asks =>
    ⟨search.deterministic, 0, fun x b asked _ => ⟨_, _, le_rfl, le_rfl, answers x b ?_⟩⟩
  obtain ⟨φ, text, answer⟩ := asks x b asked
  have part : (dimacs.write φ).length ≤ x.length := by obtain rfl | ⟨_, rfl⟩ := text <;> simp
  rw [answer, text.satisfiable_iff (cap := 2 ^ x.length) (by positivity)
    (fun C hC l hl => (lt_two_pow_length_write hC hl).trans_le (Nat.pow_le_pow_right (by decide) part))
    (fun a : Fin (2 ^ (2 ^ x.length + 1)) => a.val.testBit)
    fun assignment => ⟨⟨_, Nat.ofBits_lt_two_pow fun j => assignment (j.val - 1)⟩,
      fun i hi => Nat.testBit_ofBits_lt _ _ (Nat.succ_lt_succ hi)⟩]
  exact ⟨fun ⟨a, yes⟩ => ⟨a, a.isLt, yes⟩, fun ⟨a, small, yes⟩ => ⟨⟨a, small⟩, yes⟩⟩

theorem dimacs_example : DimacsExample := by unfold DimacsExample; decide +kernel

end SatTimeSpace
