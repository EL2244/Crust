import MerklePuzzles.Cost.Noticeable
import MerklePuzzles.Definitions.Security
import MerklePuzzles.Models.Circuits
import MerklePuzzles.Models.Programs
import MerklePuzzles.Models.Solvable

/-!
# What holds in every model holds for circuits and for programs

This file takes the place of the paper's remark, after Definition 8.1, that a statement about procedures is a statement
about both models.

The honest parties have to be the same in both models, so they are built in the intersection of the two
(`Realized.explicit`). A reduction runs in the model of the attacker, which contains this intersection
(`secureUnder_of_reduction`).
-/

noncomputable section
namespace MerklePuzzles
open Filter

variable [Scale] {X Y : ℕ → Type} {a b : ℝ}

/-! ## Passing to a stronger model -/

/-- Every routine of the first model is a routine of the second, at the same cost. -/
instance : LE Model := ⟨fun A B => ∀ a F, A.Runs a F → B.Runs a F⟩

section
variable {A B : Model}

theorem KnownLength.weaken {m : ℕ → ℕ} (h : @KnownLength _ A m a) (le : A ≤ B) : @KnownLength _ B m a := by
  obtain ⟨runs, grows⟩ := h
  exact ⟨le _ _ runs, grows⟩

theorem Realized.weaken [∀ N, Written (X N)] [∀ N, Written (Y N)] {f : ∀ N, X N → Law (Y N)}
    (h : @Realized _ A a _ _ _ _ f) (le : A ≤ B) : @Realized _ B a _ _ _ _ f := by
  obtain ⟨r, F, coins, runs, same⟩ := h
  exact ⟨r, F, coins.weaken le, le _ _ runs, same⟩

theorem Sized.weaken [∀ N, Stored (X N)] (h : @Sized _ A X _ a) (le : A ≤ B) : @Sized _ B X _ a := by
  obtain ⟨m, ⟨runs, grows⟩, zero⟩ := h
  exact ⟨m, ⟨le _ _ runs, grows⟩, zero⟩

theorem Fast.weaken [∀ N, Stored (X N)] [∀ N, Stored (Y N)] {f : ∀ N, X N → Y N} (h : @Fast _ A _ _ _ _ a f)
    (le : A ≤ B) : @Fast _ B _ _ _ _ a f := by
  obtain ⟨input, output, F, runs, spec⟩ := h
  exact ⟨input.weaken le, output.weaken le, F, le _ _ runs, spec⟩

end

/-! ## The honest parties -/

/-- The routines that are cheap both as circuits and as programs. -/
abbrev circuitsAndPrograms : Model := circuits.both programs

theorem le_circuits : circuitsAndPrograms ≤ circuits := fun _ _ h => h.1

theorem le_programs : circuitsAndPrograms ≤ programs := fun _ _ h => h.2

variable [∀ N, Written (X N)] [∀ N, Written (Y N)]

attribute [local instance] circuitsAndPrograms in
/-- What has the cost `n ^ (a + o(1))` in both models is explicit, with any larger exponent. -/
theorem Realized.explicit {f : ∀ N, X N → Law (Y N)} (h : Realized a f)
    (input : KnownLength (fun N => Written.length (X N)) a) (output : KnownLength (fun N => Written.length (Y N)) a)
    (lt : a < b) : Explicit scale f fun N => (scale N : ℝ) ^ b := by
  obtain ⟨time, -⟩ := programs_measures
  obtain ⟨size, -⟩ := circuits_measures
  exact ⟨time (input.weaken le_programs) (output.weaken le_programs) (h.weaken le_programs) lt,
    size (input.weaken le_circuits) (output.weaken le_circuits) (h.weaken le_circuits) lt⟩

/-! ## Reductions -/

variable {P : ℕ → Problem} {success : ∀ N, (X N → Law (Y N)) → ℝ} {ε : ℕ → ℝ} {e e' t τ : ℝ}

/-- In the model at hand, an attacker of cost `n ^ (e + o(1))` gives an algorithm of cost `n ^ (t + o(1))`, which solves
the problem at the lengths where the attacker's success is at least `ε`. -/
structure Reduction [Model] (P : ℕ → Problem) (t : ℝ) (success : ∀ N, (X N → Law (Y N)) → ℝ) (e : ℝ) (ε : ℕ → ℝ) :
    Prop where
  input : KnownLength (fun N => Written.length (X N)) e
  output : KnownLength (fun N => Written.length (Y N)) e
  solvable : ∀ attacker, Realized e attacker → ∀ good ≤ atTop, (∀ᶠ N in good, ε N ≤ success N (attacker N)) →
    Solvable good t P

/-- The same reduction in terms of the cost that the model measures. The factors `n ^ o(1)` are absorbed by a slightly
weaker attacker and a slightly slower solver. -/
theorem Reduction.solver [Model] (h : Reduction P t success e' ε) {HasCost : NotionOfCost} (measures : Measures HasCost)
    (nonneg : 0 ≤ e) (weaker : e < e') (faster : t < τ) {attacker : ∀ N, X N → Law (Y N)}
    (cheap : HasCost attacker fun N => (scale N : ℝ) ^ e) :
    ∃ A : ∀ N, (P N).Input → Law (P N).Output, (HasCost A fun N => (scale N : ℝ) ^ τ) ∧
      ∀ᶠ N in atTop, ε N ≤ success N (attacker N) → (P N).SolvedBy (A N) := by
  obtain ⟨clock, param, grows, enough⟩ := exists_param_between nonneg weaker
  have callable : Realized e' attacker :=
    measures.realized h.input h.output cheap ⟨param.runs, grows⟩ (.of_forall fun N => (enough N).2)
  -- The good lengths are the large ones at which the attacker succeeds.
  obtain ⟨input, output, A, realized, solves⟩ := h.solvable attacker callable
    (atTop ⊓ 𝓟 {N | ε N ≤ success N (attacker N)}) inf_le_left (eventually_inf_principal.2 (.of_forall fun _ h => h))
  exact ⟨A, measures.cost input output realized faster,
    eventually_inf_principal.1 (solves.filter_mono (le_inf le_rfl inf_le_left))⟩

omit [Scale] in
/-- One family of circuits of size `S` succeeds at every length at which any such circuit does. -/
theorem exists_best_circuits [∀ N, Nonempty (Y N)] (succeeds : ∀ N, (X N → Law (Y N)) → Prop) (S : ℕ → ℝ) :
    ∃ best : ∀ N, X N → Law (Y N), ∀ N,
      InSize (best N) (S N) ∧ ∀ attacker, InSize attacker (S N) → succeeds N attacker → succeeds N (best N) := by
  refine Classical.skolem (p := fun N best =>
    InSize best (S N) ∧ ∀ attacker, InSize attacker (S N) → succeeds N attacker → succeeds N best) |>.1 fun N => ?_
  by_cases h : ∃ attacker, InSize attacker (S N) ∧ succeeds N attacker
  · exact h.imp fun _ h => ⟨h.1, fun _ _ _ => h.2⟩
  · exact ⟨_, inSize_const (Classical.arbitrary _) _, fun attacker small good => absurd ⟨attacker, small, good⟩ h⟩

/-- **A reduction that works in every model proves both parts of Definition 8.3.** -/
theorem secureUnder_of_reduction [∀ N, Nonempty (Y N)] (nonneg : 0 ≤ e) (weaker : e < e') (faster : t < τ)
    (h : ∀ model : Model, circuitsAndPrograms ≤ model → Reduction P t success e' ε) :
    SecureUnder scale P (fun N => (scale N : ℝ) ^ τ) success (fun N => (scale N : ℝ) ^ e) ε where
  programs attacker cheap :=
    let _ := programs
    (h _ le_programs).solver programs_measures nonneg weaker faster cheap
  circuits := by
    let _ := circuits
    obtain ⟨best, spec⟩ := exists_best_circuits (fun N attacker => ε N ≤ success N attacker) fun N => (scale N : ℝ) ^ e
    obtain ⟨A, cheap, solves⟩ := (h _ le_circuits).solver circuits_measures nonneg weaker faster (attacker := best)
      (.of_forall fun N => (spec N).1)
    filter_upwards [cheap, solves] with N cheap solves hard attacker small
    exact not_le.1 fun good => hard ⟨A N, cheap, solves ((spec N).2 attacker small good)⟩

end MerklePuzzles
